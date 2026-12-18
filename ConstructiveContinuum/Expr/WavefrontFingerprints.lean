/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Expr.LaurentOrbit
public import ConstructiveContinuum.Valuation.HarmonicCocycle
public import ConstructiveContinuum.Horizon.TelescopingKernel
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wavefront Step Expressions, Diagonal Orbital Fingerprints, and Cohomological Independence

File path: `ConstructiveContinuum/Expr/WavefrontFingerprints.lean`

Fourth layer of the computable expression-algebra engine (`ConstructiveContinuum/Expr/`):

1. **Wavefront Step Rational Functions**:
   * `trapHStepRF` representing `ΔH̃_B = 1/(2B) + 1/(2(B + 1))`;
   * `cocycleStepRF m` / `cocyclePrimeStepRF p` representing `Δ_B γ(B, p)`;
   * `zetaStepRF k` representing `Δζ_B(k) = 1 / (B + 1)^k`.
   Exact pointwise evaluation alignment with `Valuation.trapH`, `Valuation.harmonicCocycle`, and
   `Horizon.harmonicZeta` is proved for all budgets `B ≥ 1`.
2. **3 × 3 Diagonal Orbital Fingerprint Matrix**:
   * `Orb_{ℤ, 1}`: `+1` on `ΔH̃_B`, `(p - 1)/p` on `Δγ(B, p)`, `0` on `Δζ_B(k)` (`k ≥ 2`);
   * `Orb_{-1/q + ℤ, 1}`: `0` on `ΔH̃_B`, `-1/p` iff `p = q` on `Δγ(B, p)`, `0` on `Δζ_B(k)`;
   * `Orb_{ℤ, k}` (`k ≥ 2`): `0` on `ΔH̃_B` and `Δγ(B, p)`, `1` iff `k = m` on `Δζ_B(m)`.
3. **Exact Coordinate Readout & Cohomological Linear Independence Modulo `Δℚ(B)`**:
   Proves that `{ΔH̃_B} ∪ {Δ_B γ(B, p)}_{p ∈ ps} ∪ {Δζ_B(k)}_{k ∈ ks}` has trivial intersection
   with `QRatFunc.delta` (`wavefrontLinearComb_eq_delta_imp_zero` and `wavefrontBasis_cohom_indep`).
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Expr

open ConstructiveContinuum.Valuation
open ConstructiveContinuum.Horizon

/-! ### 0. Self-Contained List Indexing & Finite Range Helpers -/

/-- Version-proof total list lookup (avoids `List.get?` / `List.getD` API churn). -/
def listAt (default : α) : List α → ℕ → α
  | [], _ => default
  | x :: _, 0 => x
  | _ :: xs, i + 1 => listAt default xs i

theorem listAt_mem {d : α} {xs : List α} {i : ℕ} (hi : i < xs.length) :
    listAt d xs i ∈ xs := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero => simp [listAt]
    | succ j =>
      exact List.mem_cons_of_mem x (ih (by simp at hi; omega))

theorem listAt_inj_of_nodup {d : α} {xs : List α} (hnd : xs.Nodup) {i j : ℕ}
    (hi : i < xs.length) (hj : j < xs.length)
    (heq : listAt d xs i = listAt d xs j) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hx_not, hrest⟩
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        dsimp [listAt] at heq
        subst heq
        exact absurd (listAt_mem (by simp at hj; omega)) hx_not
    | succ i' =>
      cases j with
      | zero =>
        dsimp [listAt] at heq
        subst heq
        exact absurd (listAt_mem (by simp at hi; omega)) hx_not
      | succ j' =>
        congr 1
        exact ih hrest (by simp at hi; omega) (by simp at hj; omega) heq

theorem listAt_append_left {d : α} {xs ys : List α} {i : ℕ} (hi : i < xs.length) :
    listAt d (xs ++ ys) i = listAt d xs i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons _ rest ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih (by simp at hi; omega)

theorem listAt_append_right {d : α} {xs ys : List α} {i : ℕ} (hi : xs.length ≤ i) :
    listAt d (xs ++ ys) i = listAt d ys (i - xs.length) := by
  induction xs generalizing i with
  | nil => simp
  | cons _ rest ih =>
    cases i with
    | zero => simp at hi
    | succ j =>
      change listAt d (rest ++ ys) j = listAt d ys (j + 1 - (rest.length + 1))
      have hsub : j + 1 - (rest.length + 1) = j - rest.length := by omega
      rw [hsub]
      exact ih (by simp at hi; omega)

theorem listAt_map (f : α → β) (d : α) (d' : β) (xs : List α) {i : ℕ} (hi : i < xs.length) :
    listAt d' (xs.map f) i = f (listAt d xs i) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons _ rest ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih (by simp at hi; omega)

private theorem sum_range_single (f : ℕ → ℚ) {n i₀ : ℕ} (hi₀ : i₀ < n)
    (hzero : ∀ i < n, i ≠ i₀ → f i = 0) :
    (Finset.range n).sum f = f i₀ := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    by_cases heq : i₀ = m
    · subst heq
      have hpre : (Finset.range i₀).sum f = 0 :=
        Finset.sum_eq_zero fun i hi =>
          hzero i (by have := Finset.mem_range.mp hi; omega)
            (by have := Finset.mem_range.mp hi; omega)
      rw [hpre, _root_.zero_add]
    · have hlast : f m = 0 := hzero m (Nat.lt_succ_self m) (Ne.symm heq)
      rw [hlast, _root_.add_zero]
      exact ih (by omega) fun i hi hne => hzero i (by omega) hne

theorem ratFuncRangeSum_append (g : ℕ → QRatFunc) (a b : ℕ) :
    ratFuncRangeSum g (a + b) =
      ratFuncRangeSum g a + ratFuncRangeSum (fun j => g (a + j)) b := by
  induction b with
  | zero => simp [ratFuncRangeSum]
  | succ m ih =>
    rw [Nat.add_succ, ratFuncRangeSum, ih, ratFuncRangeSum, _root_.add_assoc]

/-- Default prime `2 : Primes` for total list indexing. -/
def defaultPrime : Primes := ⟨2, Nat.prime_two⟩

/-! ### 1. Wavefront Step Expressions & Pointwise Evaluation Alignment -/

theorem den_eval_linPow_ne_zero {r x : ℚ} (m : ℕ) (hx : x ≠ r) :
    (QRatFunc.linPow r m).den.eval x ≠ 0 := by
  change ((QPoly.X - QPoly.const r) ^ m).eval x ≠ 0
  have hpow : ((QPoly.X - QPoly.const r) ^ m).eval x = (x - r) ^ m := by
    change (QPoly.pow (QPoly.X - QPoly.const r) m).eval x = (x - r) ^ m
    rw [QPoly.eval_pow, QPoly.eval_sub_ring, QPoly.eval_X, QPoly.eval_const]
  rw [hpow]
  exact pow_ne_zero m (sub_ne_zero.mpr hx)

theorem den_eval_smul_ne_zero (c : ℚ) {f : QRatFunc} {x : ℚ} (hf : f.den.eval x ≠ 0) :
    (QRatFunc.smul c f).den.eval x ≠ 0 := by
  have hc : (QRatFunc.const c).den.eval x ≠ 0 := by
    change (1 : QPoly).eval x ≠ 0
    simp
  exact (QRatFunc.eval_mul_of_den_ne hc hf).1

/-- Rational step expression `ΔH̃_B = (1/2) * (1/B + 1/(B + 1))`. -/
def trapHStepRF : QRatFunc :=
  QRatFunc.smul (1 / 2) (QRatFunc.linPow 0 1 + QRatFunc.linPow (-1) 1)

/-- Rational step expression `Δ_B γ(B, m)` at resolution `m ≥ 1`. -/
def cocycleStepRF (m : ℕ) : QRatFunc :=
  QRatFunc.smul (((m : ℚ) - 1) / (2 * (m : ℚ)))
      (QRatFunc.linPow 0 1 + QRatFunc.linPow (-1) 1) -
    QRatFunc.smul (1 / (m : ℚ))
      (ratFuncRangeSum
        (fun j => QRatFunc.linPow (-(((1 + j : ℕ) : ℚ) / (m : ℚ))) 1) (m - 1))

/-- Prime-resolution step expression `Δ_B γ(B, p)` for `p : Primes`. -/
def cocyclePrimeStepRF (p : Primes) : QRatFunc :=
  cocycleStepRF p.val

/-- Truncated Zeta step expression `Δζ_B(k) = 1 / (B + 1)^k`. -/
def zetaStepRF (k : ℕ) : QRatFunc :=
  QRatFunc.linPow (-1) k

/-- **Pointwise Alignment of `trapHStepRF`**:
For all `B ≥ 1`, `trapHStepRF` is regular at `B` and evaluates to `trapH (B + 1) - trapH B`. -/
theorem eval_trapHStepRF {B : ℕ} (hB : 1 ≤ B) :
    trapHStepRF.den.eval (B : ℚ) ≠ 0 ∧
      trapHStepRF.eval (B : ℚ) = trapH (B + 1) - trapH B := by
  have hB_pos : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr hB
  have h0 : (QRatFunc.linPow 0 1).den.eval (B : ℚ) ≠ 0 :=
    den_eval_linPow_ne_zero 1 (ne_of_gt hB_pos)
  have hm1 : (QRatFunc.linPow (-1) 1).den.eval (B : ℚ) ≠ 0 :=
    den_eval_linPow_ne_zero 1 (by linarith)
  obtain ⟨hden_sum, hev_sum⟩ := QRatFunc.eval_add_of_den_ne h0 hm1
  unfold trapHStepRF
  refine ⟨den_eval_smul_ne_zero (1 / 2) hden_sum, ?_⟩
  rw [QRatFunc.eval_smul, hev_sum, QRatFunc.eval_linPow, QRatFunc.eval_linPow,
      trapH_succ (by omega : 0 < B)]
  unfold trapStep
  have hc1 : ((B + 1 : ℕ) : ℚ) = (B : ℚ) + 1 := by push_cast; ring
  rw [hc1]
  have hsub1 : ((B : ℚ) - 0) ^ 1 = (B : ℚ) := by ring
  have hsub2 : ((B : ℚ) - -1) ^ 1 = (B : ℚ) + 1 := by ring
  rw [hsub1, hsub2]
  ring

/-- **Pointwise Alignment of `cocycleStepRF m`**:
For all `m ≥ 1` and `B ≥ 1`, `cocycleStepRF m` is regular at `B` and evaluates identically to
`harmonicCocycle (B + 1) m - harmonicCocycle B m`. -/
theorem eval_cocycleStepRF {m B : ℕ} (hm : 1 ≤ m) (hB : 1 ≤ B) :
    (cocycleStepRF m).den.eval (B : ℚ) ≠ 0 ∧
      (cocycleStepRF m).eval (B : ℚ) = harmonicCocycle (B + 1) m - harmonicCocycle B m := by
  have hB_pos : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr hB
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  have h0 : (QRatFunc.linPow 0 1).den.eval (B : ℚ) ≠ 0 :=
    den_eval_linPow_ne_zero 1 (ne_of_gt hB_pos)
  have hm1 : (QRatFunc.linPow (-1) 1).den.eval (B : ℚ) ≠ 0 :=
    den_eval_linPow_ne_zero 1 (by linarith)
  obtain ⟨hden_bd, hev_bd⟩ := QRatFunc.eval_add_of_den_ne h0 hm1
  have hden_left := den_eval_smul_ne_zero (((m : ℚ) - 1) / (2 * (m : ℚ))) hden_bd
  let g : ℕ → QRatFunc := fun j => QRatFunc.linPow (-(((1 + j : ℕ) : ℚ) / (m : ℚ))) 1
  have hg_den : ∀ j < m - 1, (g j).den.eval (B : ℚ) ≠ 0 := fun j _ => by
    dsimp [g]
    have hfrac_pos : (0 : ℚ) < ((1 + j : ℕ) : ℚ) / (m : ℚ) := by positivity
    exact den_eval_linPow_ne_zero 1 (by linarith)
  obtain ⟨hden_int, hev_int⟩ := eval_ratFuncRangeSum (f := g) (x := (B : ℚ)) (m - 1) hg_den
  have hden_right := den_eval_smul_ne_zero (1 / (m : ℚ)) hden_int
  obtain ⟨hden_tot, hev_tot⟩ := QRatFunc.eval_sub_of_den_ne hden_left hden_right
  unfold cocycleStepRF
  refine ⟨hden_tot, ?_⟩
  rw [hev_tot, QRatFunc.eval_smul, QRatFunc.eval_smul, hev_bd, hev_int,
      QRatFunc.eval_linPow, QRatFunc.eval_linPow,
      harmonicCocycle_succ_left_partialFrac hm hB]
  have hc1 : ((B + 1 : ℕ) : ℚ) = (B : ℚ) + 1 := by push_cast; ring
  have hsub1 : ((B : ℚ) - 0) ^ 1 = (B : ℚ) := by ring
  have hsub2 : ((B : ℚ) - -1) ^ 1 = (B : ℚ) + 1 := by ring
  rw [hc1, hsub1, hsub2]
  have hsum_eq :
      (Finset.range (m - 1)).sum (fun j => (g j).eval (B : ℚ)) =
        intervalSum (fun r => 1 / ((B : ℚ) + (r : ℚ) / (m : ℚ))) 1 m := by
    unfold intervalSum
    apply Finset.sum_congr rfl
    intro j _
    dsimp [g]
    rw [QRatFunc.eval_linPow]
    congr 1
    ring
  rw [hsum_eq]

theorem eval_cocyclePrimeStepRF (p : Primes) {B : ℕ} (hB : 1 ≤ B) :
    (cocyclePrimeStepRF p).den.eval (B : ℚ) ≠ 0 ∧
      (cocyclePrimeStepRF p).eval (B : ℚ) =
        harmonicCocycle (B + 1) p.val - harmonicCocycle B p.val :=
  eval_cocycleStepRF (Nat.le_of_lt p.prop.one_lt) hB

/-- **Pointwise Alignment of `zetaStepRF k`**:
For all `k : ℕ` and `B : ℕ`, `zetaStepRF k` is regular at `B` and evaluates to
`harmonicZeta k (B + 1) - harmonicZeta k B`. -/
theorem eval_zetaStepRF (k B : ℕ) :
    (zetaStepRF k).den.eval (B : ℚ) ≠ 0 ∧
      (zetaStepRF k).eval (B : ℚ) = harmonicZeta k (B + 1) - harmonicZeta k B := by
  have hB_nn : (0 : ℚ) ≤ (B : ℚ) := Nat.cast_nonneg B
  unfold zetaStepRF
  refine ⟨den_eval_linPow_ne_zero k (by linarith), ?_⟩
  rw [QRatFunc.eval_linPow, harmonicZeta_succ]
  have hB1_ne : (B : ℚ) + 1 ≠ 0 := by linarith
  have hsub : (B : ℚ) - -1 = (B : ℚ) + 1 := by ring
  rw [hsub]
  push_cast
  field_simp [hB1_ne]
  ring

/-! ### 2. Coset Arithmetic Separation Lemmas -/

/-- Proper fractions `-r / m` (`1 ≤ r < m`) never lie in the integer coset `0 + ℤ`. -/
private theorem neg_proper_frac_not_mem_int {r m : ℕ} (hr : 1 ≤ r) (hrm : r < m) :
    ∀ z : ℤ, -((r : ℚ) / (m : ℚ)) ≠ 0 + (z : ℚ) := by
  intro z heq
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : -((r : ℚ)) = (z : ℚ) * (m : ℚ) := by
    calc
      -((r : ℚ)) = (-((r : ℚ) / (m : ℚ))) * (m : ℚ) := by field_simp [hm0]
      _ = (0 + (z : ℚ)) * (m : ℚ) := by rw [heq]
      _ = (z : ℚ) * (m : ℚ) := by ring
  have hz_eq : -((r : ℤ)) = z * (m : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    exact hmul
  rcases le_or_gt 0 z with hnn | hneg
  · have hge0 : (0 : ℤ) ≤ z * (m : ℤ) := mul_nonneg hnn (by omega)
    omega
  · have hle : z * (m : ℤ) ≤ (-1 : ℤ) * (m : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega : z ≤ -1) (by omega : (0 : ℤ) ≤ (m : ℤ))
    omega

/-- Integers `a ∈ ℤ` never lie in a non-trivial fractional coset `-1/m + ℤ` (`m ≥ 2`). -/
private theorem int_not_mem_neg_inv_coset (a : ℤ) {m : ℕ} (hm : 2 ≤ m) :
    ∀ z : ℤ, (a : ℚ) ≠ -(1 / (m : ℚ)) + (z : ℚ) := by
  intro z heq
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : ((z - a : ℤ) : ℚ) * (m : ℚ) = 1 := by
    push_cast
    calc
      ((z : ℚ) - (a : ℚ)) * (m : ℚ)
        = ((z : ℚ) - (-(1 / (m : ℚ)) + (z : ℚ))) * (m : ℚ) := by rw [heq]
      _ = (1 / (m : ℚ)) * (m : ℚ) := by ring
      _ = 1 := one_div_mul_cancel hm0
  have hz_eq : (z - a) * (m : ℤ) = 1 := by
    apply Int.cast_injective (α := ℚ)
    simpa using hmul
  rcases le_or_gt (z - a) 0 with hle0 | hpos
  · have hnp : (z - a) * (m : ℤ) ≤ 0 * (m : ℤ) :=
      mul_le_mul_of_nonneg_right hle0 (by omega)
    omega
  · have hge2 : 1 * (m : ℤ) ≤ (z - a) * (m : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega : 1 ≤ z - a) (by omega)
    omega

/-- **Prime-Coset Orthogonality**:
For primes `p ≠ q` and any `1 ≤ r < p`, `-r/p ∉ -1/q + ℤ`. -/
private theorem prime_frac_not_mem_other_prime_coset {p q : Primes} (hpq : p ≠ q)
    {r : ℕ} (_hr : 1 ≤ r) (_hrp : r < p.val) :
    ∀ z : ℤ, -((r : ℚ) / (p.val : ℚ)) ≠ -(1 / (q.val : ℚ)) + (z : ℚ) := by
  intro z heq
  have hp0 : (p.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt p.prop.pos)
  have hq0 : (q.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt q.prop.pos)
  have h1 : -((r : ℚ) * (q.val : ℚ)) =
      -(p.val : ℚ) + (z : ℚ) * (p.val : ℚ) * (q.val : ℚ) := by
    calc
      -((r : ℚ) * (q.val : ℚ))
        = (-((r : ℚ) / (p.val : ℚ))) * ((p.val : ℚ) * (q.val : ℚ)) := by
            field_simp [hp0]
      _ = (-(1 / (q.val : ℚ)) + (z : ℚ)) * ((p.val : ℚ) * (q.val : ℚ)) := by rw [heq]
      _ = -(p.val : ℚ) + (z : ℚ) * (p.val : ℚ) * (q.val : ℚ) := by
            field_simp [hq0]
  have hclear_z : (p.val : ℤ) = (q.val : ℤ) * ((r : ℤ) + z * (p.val : ℤ)) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    linarith [h1]
  have habs := congrArg Int.natAbs hclear_z
  rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at habs
  have hdvd : q.val ∣ p.val := ⟨((r : ℤ) + z * (p.val : ℤ)).natAbs, habs⟩
  rcases p.prop.eq_one_or_self_of_dvd q.val hdvd with h1_eq | hqp
  · have := q.prop.two_le
    omega
  · exact hpq (Subtype.ext hqp.symm)

/-- **Same-Prime Coset Isolation**:
For prime `p` and `2 ≤ r < p`, `-r/p ∉ -1/p + ℤ` (only `r = 1` hits `-1/p + ℤ`). -/
private theorem prime_frac_not_mem_self_coset_of_two_le (p : Primes)
    {r : ℕ} (hr : 2 ≤ r) (hrp : r < p.val) :
    ∀ z : ℤ, -((r : ℚ) / (p.val : ℚ)) ≠ -(1 / (p.val : ℚ)) + (z : ℚ) := by
  intro z heq
  have hp0 : (p.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt p.prop.pos)
  have h1 : -(r : ℚ) = -1 + (z : ℚ) * (p.val : ℚ) := by
    calc
      -(r : ℚ) = (-((r : ℚ) / (p.val : ℚ))) * (p.val : ℚ) := by field_simp [hp0]
      _ = (-(1 / (p.val : ℚ)) + (z : ℚ)) * (p.val : ℚ) := by rw [heq]
      _ = -1 + (z : ℚ) * (p.val : ℚ) := by field_simp [hp0]
  have hz_eq : z * (p.val : ℤ) = 1 - (r : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    linarith [h1]
  rcases le_or_gt 0 z with hnn | hneg
  · have hge0 : (0 : ℤ) ≤ z * (p.val : ℤ) := mul_nonneg hnn (by omega)
    omega
  · have hle : z * (p.val : ℤ) ≤ (-1 : ℤ) * (p.val : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega : z ≤ -1) (by omega : (0 : ℤ) ≤ (p.val : ℤ))
    omega

/-- Any simple pole `1 / (B - r)` has vanishing higher-order orbital residue (`k ≥ 2`). -/
theorem orbitalResidue_linPow_one_of_two_le {k : ℕ} (hk : 2 ≤ k) (c r : ℚ) :
    orbitalResidue c k (QRatFunc.linPow r 1) = 0 := by
  unfold orbitalResidue
  apply intRangeSum_eq_zero_of_zero
  intro n _ _
  rw [laurentCoeff_linPow _ r (by omega : 1 ≤ k) (le_refl 1)]
  have hne : k ≠ 1 := by omega
  simp [hne]

/-! ### 3. Exact 3 × 3 Orbital Laurent Fingerprint Table -/

/-- **[Row 1, Col 1]** `Orb_{ℤ, 1}(ΔH̃_B) = 1`. -/
theorem orbital_trapH_int_one :
    orbitalResidue 0 1 trapHStepRF = 1 := by
  unfold trapHStepRF
  rw [orbitalResidue_smul, orbitalResidue_add,
      orbitalResidue_linPow_of_mem_coset (le_refl 1) (le_refl 1) (z := 0) (by norm_num),
      orbitalResidue_linPow_of_mem_coset (le_refl 1) (le_refl 1) (z := -1) (by norm_num)]
  norm_num

/-- **[Row 1, Col 2]** `Orb_{-1/q + ℤ, 1}(ΔH̃_B) = 0` for every prime `q`. -/
theorem orbital_trapH_prime_one (q : Primes) :
    orbitalResidue (-(1 / (q.val : ℚ))) 1 trapHStepRF = 0 := by
  unfold trapHStepRF
  have h0 : ∀ z : ℤ, (0 : ℚ) ≠ -(1 / (q.val : ℚ)) + (z : ℚ) := by
    simpa using int_not_mem_neg_inv_coset 0 q.prop.two_le
  have hm1 : ∀ z : ℤ, (-1 : ℚ) ≠ -(1 / (q.val : ℚ)) + (z : ℚ) := by
    simpa using int_not_mem_neg_inv_coset (-1) q.prop.two_le
  rw [orbitalResidue_smul, orbitalResidue_add,
      orbitalResidue_linPow_of_not_mem_coset (le_refl 1) (le_refl 1) h0,
      orbitalResidue_linPow_of_not_mem_coset (le_refl 1) (le_refl 1) hm1]
  ring

/-- **[Row 1, Col 3]** `Orb_{c + ℤ, k}(ΔH̃_B) = 0` for all `k ≥ 2` and all `c : ℚ`. -/
theorem orbital_trapH_higher {k : ℕ} (hk : 2 ≤ k) (c : ℚ) :
    orbitalResidue c k trapHStepRF = 0 := by
  unfold trapHStepRF
  rw [orbitalResidue_smul, orbitalResidue_add,
      orbitalResidue_linPow_one_of_two_le hk, orbitalResidue_linPow_one_of_two_le hk]
  ring

/-- **[Row 2, Col 1]** `Orb_{ℤ, 1}(Δ_B γ(B, m)) = (m - 1) / m` for `m ≥ 1`. -/
theorem orbital_cocycleStep_int_one {m : ℕ} (hm : 1 ≤ m) :
    orbitalResidue 0 1 (cocycleStepRF m) = ((m : ℚ) - 1) / (m : ℚ) := by
  unfold cocycleStepRF
  rw [orbitalResidue_sub, orbitalResidue_smul, orbitalResidue_add,
      orbitalResidue_linPow_of_mem_coset (le_refl 1) (le_refl 1) (z := 0) (by norm_num),
      orbitalResidue_linPow_of_mem_coset (le_refl 1) (le_refl 1) (z := -1) (by norm_num),
      orbitalResidue_smul, orbitalResidue_ratFuncRangeSum]
  have hsum0 :
      (Finset.range (m - 1)).sum
        (fun j => orbitalResidue 0 1 (QRatFunc.linPow (-(((1 + j : ℕ) : ℚ) / (m : ℚ))) 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj_lt : j < m - 1 := Finset.mem_range.mp hj
    exact orbitalResidue_linPow_of_not_mem_coset (le_refl 1) (le_refl 1)
      (neg_proper_frac_not_mem_int (by omega : 1 ≤ 1 + j) (by omega : 1 + j < m))
  rw [hsum0]
  simp only [↓reduceIte]
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm0]
  ring

theorem orbital_cocyclePrime_int_one (p : Primes) :
    orbitalResidue 0 1 (cocyclePrimeStepRF p) = ((p.val : ℚ) - 1) / (p.val : ℚ) :=
  orbital_cocycleStep_int_one (Nat.le_of_lt p.prop.one_lt)

/-- **[Row 2, Col 2]** Diagonal prime-coset fingerprint:
`Orb_{-1/q + ℤ, 1}(Δ_B γ(B, p)) = -1/p` if `p = q`, and `0` otherwise. -/
theorem orbital_cocyclePrime_prime_one (p q : Primes) :
    orbitalResidue (-(1 / (q.val : ℚ))) 1 (cocyclePrimeStepRF p) =
      if p = q then -(1 / (p.val : ℚ)) else 0 := by
  unfold cocyclePrimeStepRF cocycleStepRF
  have h0 : ∀ z : ℤ, (0 : ℚ) ≠ -(1 / (q.val : ℚ)) + (z : ℚ) := by
    simpa using int_not_mem_neg_inv_coset 0 q.prop.two_le
  have hm1 : ∀ z : ℤ, (-1 : ℚ) ≠ -(1 / (q.val : ℚ)) + (z : ℚ) := by
    simpa using int_not_mem_neg_inv_coset (-1) q.prop.two_le
  rw [orbitalResidue_sub, orbitalResidue_smul, orbitalResidue_add,
      orbitalResidue_linPow_of_not_mem_coset (le_refl 1) (le_refl 1) h0,
      orbitalResidue_linPow_of_not_mem_coset (le_refl 1) (le_refl 1) hm1,
      orbitalResidue_smul, orbitalResidue_ratFuncRangeSum]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    have hp2 : 2 ≤ p.val := p.prop.two_le
    have hsingle :
        (Finset.range (p.val - 1)).sum
          (fun j => orbitalResidue (-(1 / (p.val : ℚ))) 1
            (QRatFunc.linPow (-(((1 + j : ℕ) : ℚ) / (p.val : ℚ))) 1)) = 1 := by
      rw [sum_range_single _ (i₀ := 0) (by omega)]
      · have hz0 : -(((1 + 0 : ℕ) : ℚ) / (p.val : ℚ)) =
            -(1 / (p.val : ℚ)) + ((0 : ℤ) : ℚ) := by
          push_cast; ring
        rw [orbitalResidue_linPow_of_mem_coset (le_refl 1) (le_refl 1) hz0]
        simp
      · intro j hj hj0
        exact orbitalResidue_linPow_of_not_mem_coset (le_refl 1) (le_refl 1)
          (prime_frac_not_mem_self_coset_of_two_le p (by omega : 2 ≤ 1 + j) (by omega))
    rw [hsingle]
    ring
  · simp only [hpq, ↓reduceIte]
    have hsum0 :
        (Finset.range (p.val - 1)).sum
          (fun j => orbitalResidue (-(1 / (q.val : ℚ))) 1
            (QRatFunc.linPow (-(((1 + j : ℕ) : ℚ) / (p.val : ℚ))) 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj_lt : j < p.val - 1 := Finset.mem_range.mp hj
      exact orbitalResidue_linPow_of_not_mem_coset (le_refl 1) (le_refl 1)
        (prime_frac_not_mem_other_prime_coset hpq (by omega : 1 ≤ 1 + j) (by omega))
    rw [hsum0]
    ring

/-- **[Row 2, Col 3]** `Orb_{c + ℤ, k}(Δ_B γ(B, m)) = 0` for all `k ≥ 2` and all `c : ℚ`. -/
theorem orbital_cocycleStep_higher (m : ℕ) {k : ℕ} (hk : 2 ≤ k) (c : ℚ) :
    orbitalResidue c k (cocycleStepRF m) = 0 := by
  unfold cocycleStepRF
  rw [orbitalResidue_sub, orbitalResidue_smul, orbitalResidue_add,
      orbitalResidue_linPow_one_of_two_le hk, orbitalResidue_linPow_one_of_two_le hk,
      orbitalResidue_smul, orbitalResidue_ratFuncRangeSum]
  have hsum0 :
      (Finset.range (m - 1)).sum
        (fun j => orbitalResidue c k (QRatFunc.linPow (-(((1 + j : ℕ) : ℚ) / (m : ℚ))) 1)) = 0 :=
    Finset.sum_eq_zero fun _ _ => orbitalResidue_linPow_one_of_two_le hk _ _
  rw [hsum0]
  ring

theorem orbital_cocyclePrime_higher (p : Primes) {k : ℕ} (hk : 2 ≤ k) (c : ℚ) :
    orbitalResidue c k (cocyclePrimeStepRF p) = 0 :=
  orbital_cocycleStep_higher p.val hk c

/-- **[Row 3, Col 1]** `Orb_{ℤ, 1}(Δζ_B(m)) = 0` for all `m ≥ 2`. -/
theorem orbital_zeta_int_one {m : ℕ} (hm : 2 ≤ m) :
    orbitalResidue 0 1 (zetaStepRF m) = 0 := by
  unfold zetaStepRF
  rw [orbitalResidue_linPow_of_mem_coset (le_refl 1) (by omega : 1 ≤ m) (z := -1) (by norm_num)]
  have hne : 1 ≠ m := by omega
  simp [hne]

/-- **[Row 3, Col 2]** `Orb_{-1/q + ℤ, 1}(Δζ_B(m)) = 0` for all `m ≥ 2` and primes `q`. -/
theorem orbital_zeta_prime_one {m : ℕ} (hm : 2 ≤ m) (q : Primes) :
    orbitalResidue (-(1 / (q.val : ℚ))) 1 (zetaStepRF m) = 0 := by
  unfold zetaStepRF
  have hm1 : ∀ z : ℤ, (-1 : ℚ) ≠ -(1 / (q.val : ℚ)) + (z : ℚ) := by
    simpa using int_not_mem_neg_inv_coset (-1) q.prop.two_le
  exact orbitalResidue_linPow_of_not_mem_coset (le_refl 1) (by omega : 1 ≤ m) hm1

/-- **[Row 3, Col 3]** Diagonal higher-order fingerprint:
`Orb_{ℤ, k}(Δζ_B(m)) = 1` if `k = m`, and `0` otherwise (`k ≥ 1, m ≥ 1`). -/
theorem orbital_zeta_int_order {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    orbitalResidue 0 k (zetaStepRF m) = if k = m then 1 else 0 := by
  unfold zetaStepRF
  exact orbitalResidue_linPow_of_mem_coset hk hm (z := -1) (by norm_num)

/-! ### 4. Coordinate Readout & Cohomological Linear Independence Modulo `Δℚ(B)` -/

/-- Structured linear combination over `[ΔH̃_B]`, primes `ps`, and Zeta weights `ks`. -/
def wavefrontLinearComb (ps : List Primes) (ks : List ℕ)
    (cH : ℚ) (cP : ℕ → ℚ) (cZ : ℕ → ℚ) : QRatFunc :=
  QRatFunc.smul cH trapHStepRF +
    ratFuncRangeSum
      (fun i => QRatFunc.smul (cP i) (cocyclePrimeStepRF (listAt defaultPrime ps i))) ps.length +
    ratFuncRangeSum
      (fun j => QRatFunc.smul (cZ j) (zetaStepRF (listAt 2 ks j))) ks.length

/-- **Exact Zeta-Weight Coordinate Readout**:
For `ks.Nodup` (`∀ m ∈ ks, 2 ≤ m`) and `j₀ < ks.length`, `Orb_{ℤ, ks[j₀]}` extracts `cZ j₀`. -/
theorem orbital_readout_zeta {ps : List Primes} {ks : List ℕ}
    (hks_nd : ks.Nodup) (hks_ge2 : ∀ m ∈ ks, 2 ≤ m)
    (cH : ℚ) (cP cZ : ℕ → ℚ) {j₀ : ℕ} (hj₀ : j₀ < ks.length) :
    orbitalResidue 0 (listAt 2 ks j₀) (wavefrontLinearComb ps ks cH cP cZ) = cZ j₀ := by
  let k₀ := listAt 2 ks j₀
  have hk₀_ge2 : 2 ≤ k₀ := hks_ge2 k₀ (listAt_mem hj₀)
  unfold wavefrontLinearComb
  rw [orbitalResidue_add, orbitalResidue_add, orbitalResidue_smul,
      orbital_trapH_higher hk₀_ge2 0,
      orbitalResidue_ratFuncRangeSum, orbitalResidue_ratFuncRangeSum]
  have hp0 :
      (Finset.range ps.length).sum
        (fun i => orbitalResidue 0 k₀
          (QRatFunc.smul (cP i) (cocyclePrimeStepRF (listAt defaultPrime ps i)))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [orbitalResidue_smul, orbital_cocyclePrime_higher _ hk₀_ge2 0]
    ring
  rw [hp0, sum_range_single _ hj₀]
  · rw [orbitalResidue_smul,
        orbital_zeta_int_order (by omega : 1 ≤ k₀) (by omega : 1 ≤ k₀)]
    simp only [↓reduceIte]
    ring
  · intro j hj hj_ne
    have hkj_ge2 : 2 ≤ listAt 2 ks j := hks_ge2 _ (listAt_mem hj)
    have hne_val : k₀ ≠ listAt 2 ks j := fun heq =>
      hj_ne (listAt_inj_of_nodup hks_nd hj hj₀ heq.symm)
    rw [orbitalResidue_smul,
        orbital_zeta_int_order (by omega : 1 ≤ listAt 2 ks j) (by omega : 1 ≤ k₀)]
    simp only [hne_val, ↓reduceIte]
    ring

/-- **Exact Prime-Cocycle Coordinate Readout**:
For `ps.Nodup`, `∀ m ∈ ks, 2 ≤ m`, and `i₀ < ps.length` (`q = ps[i₀]`),
`Orb_{-1/q + ℤ, 1}` extracts `-(1 / q) * cP i₀`. -/
theorem orbital_readout_prime {ps : List Primes} {ks : List ℕ}
    (hps_nd : ps.Nodup) (hks_ge2 : ∀ m ∈ ks, 2 ≤ m)
    (cH : ℚ) (cP cZ : ℕ → ℚ) {i₀ : ℕ} (hi₀ : i₀ < ps.length) :
    orbitalResidue (-(1 / ((listAt defaultPrime ps i₀).val : ℚ))) 1
        (wavefrontLinearComb ps ks cH cP cZ) =
      -(1 / ((listAt defaultPrime ps i₀).val : ℚ)) * cP i₀ := by
  let q := listAt defaultPrime ps i₀
  unfold wavefrontLinearComb
  rw [orbitalResidue_add, orbitalResidue_add, orbitalResidue_smul,
      orbital_trapH_prime_one q,
      orbitalResidue_ratFuncRangeSum, orbitalResidue_ratFuncRangeSum]
  have hz0 :
      (Finset.range ks.length).sum
        (fun j => orbitalResidue (-(1 / (q.val : ℚ))) 1
          (QRatFunc.smul (cZ j) (zetaStepRF (listAt 2 ks j)))) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hmj : 2 ≤ listAt 2 ks j := hks_ge2 _ (listAt_mem (Finset.mem_range.mp hj))
    rw [orbitalResidue_smul, orbital_zeta_prime_one hmj q]
    ring
  rw [hz0, sum_range_single _ hi₀]
  · rw [orbitalResidue_smul, orbital_cocyclePrime_prime_one q q]
    simp only [↓reduceIte]
    ring
  · intro i hi hi_ne
    have hne_p : listAt defaultPrime ps i ≠ q := fun heq =>
      hi_ne (listAt_inj_of_nodup hps_nd hi hi₀ heq)
    rw [orbitalResidue_smul, orbital_cocyclePrime_prime_one _ q]
    simp only [hne_p, ↓reduceIte]
    ring

/-- **Exact Harmonic-Stem Readout**:
When `∀ m ∈ ks, 2 ≤ m`, `Orb_{ℤ, 1}` extracts `cH + ∑_i cP(i) * (p_i - 1) / p_i`. -/
theorem orbital_readout_stem {ps : List Primes} {ks : List ℕ}
    (hks_ge2 : ∀ m ∈ ks, 2 ≤ m) (cH : ℚ) (cP cZ : ℕ → ℚ) :
    orbitalResidue 0 1 (wavefrontLinearComb ps ks cH cP cZ) =
      cH + (Finset.range ps.length).sum
        (fun i => cP i *
          ((((listAt defaultPrime ps i).val : ℚ) - 1) /
            ((listAt defaultPrime ps i).val : ℚ))) := by
  unfold wavefrontLinearComb
  rw [orbitalResidue_add, orbitalResidue_add, orbitalResidue_smul,
      orbital_trapH_int_one,
      orbitalResidue_ratFuncRangeSum, orbitalResidue_ratFuncRangeSum]
  have hz0 :
      (Finset.range ks.length).sum
        (fun j => orbitalResidue 0 1
          (QRatFunc.smul (cZ j) (zetaStepRF (listAt 2 ks j)))) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hmj : 2 ≤ listAt 2 ks j := hks_ge2 _ (listAt_mem (Finset.mem_range.mp hj))
    rw [orbitalResidue_smul, orbital_zeta_int_one hmj]
    ring
  have hps_sum :
      (Finset.range ps.length).sum
        (fun i => orbitalResidue 0 1
          (QRatFunc.smul (cP i) (cocyclePrimeStepRF (listAt defaultPrime ps i)))) =
      (Finset.range ps.length).sum
        (fun i => cP i *
          ((((listAt defaultPrime ps i).val : ℚ) - 1) /
            ((listAt defaultPrime ps i).val : ℚ))) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [orbitalResidue_smul, orbital_cocyclePrime_int_one]
  rw [hz0, hps_sum]
  ring

/-- **Structured Cohomological Linear Independence Theorem**:
If `wavefrontLinearComb ps ks cH cP cZ = R.delta` in `QRatFunc`, then `cH = 0`, all `cP i = 0`,
and all `cZ j = 0`. -/
theorem wavefrontLinearComb_eq_delta_imp_zero {ps : List Primes} {ks : List ℕ}
    (hps_nd : ps.Nodup) (hks_nd : ks.Nodup) (hks_ge2 : ∀ m ∈ ks, 2 ≤ m)
    {cH : ℚ} {cP cZ : ℕ → ℚ} {R : QRatFunc}
    (hrel : wavefrontLinearComb ps ks cH cP cZ = R.delta) :
    cH = 0 ∧ (∀ i < ps.length, cP i = 0) ∧ (∀ j < ks.length, cZ j = 0) := by
  have hcZ : ∀ j < ks.length, cZ j = 0 := fun j hj => by
    have h1 := orbital_readout_zeta (ps := ps) hks_nd hks_ge2 cH cP cZ hj
    rw [hrel, orbitalResidue_delta_eq_zero] at h1
    exact h1.symm
  have hcP : ∀ i < ps.length, cP i = 0 := fun i hi => by
    have h1 := orbital_readout_prime hps_nd hks_ge2 cH cP cZ hi
    rw [hrel, orbitalResidue_delta_eq_zero] at h1
    have hq_ne : -((1 : ℚ) / ((listAt defaultPrime ps i).val : ℚ)) ≠ 0 := by
      have hp_pos : (0 : ℚ) < ((listAt defaultPrime ps i).val : ℚ) :=
        Nat.cast_pos.mpr (listAt defaultPrime ps i).prop.pos
      have hdiv_pos : (0 : ℚ) < 1 / ((listAt defaultPrime ps i).val : ℚ) :=
        div_pos zero_lt_one hp_pos
      linarith
    exact (mul_eq_zero.mp h1.symm).resolve_left hq_ne
  have hcH : cH = 0 := by
    have h1 := orbital_readout_stem (ps := ps) hks_ge2 cH cP cZ
    rw [hrel, orbitalResidue_delta_eq_zero] at h1
    have hp_sum0 :
        (Finset.range ps.length).sum
          (fun i => cP i *
            ((((listAt defaultPrime ps i).val : ℚ) - 1) /
              ((listAt defaultPrime ps i).val : ℚ))) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hcP i (Finset.mem_range.mp hi)]
      ring
    linarith [h1, hp_sum0]
  exact ⟨hcH, hcP, hcZ⟩

/-! ### 5. Flat Indexed Basis Interface (for Multivariate Difference Elimination) -/

/-- Combined list of step generators `[ΔH̃_B] ++ ps.map Δγ_p ++ ks.map Δζ_k`. -/
def wavefrontBasisSteps (ps : List Primes) (ks : List ℕ) : List QRatFunc :=
  [trapHStepRF] ++ (ps.map cocyclePrimeStepRF ++ ks.map zetaStepRF)

/-- Matching sequence family `ℕ → (ℕ → ℚ)`
for `[H̃_B] ++ [γ(B, p)]_{p ∈ ps} ++ [ζ_B(k)]_{k ∈ ks}`. -/
def wavefrontBasisSeqs (ps : List Primes) (ks : List ℕ) (idx : ℕ) : ℕ → ℚ :=
  if idx = 0 then
    trapH
  else if idx - 1 < ps.length then
    fun B => harmonicCocycle B (listAt defaultPrime ps (idx - 1)).val
  else
    fun B => harmonicZeta (listAt 2 ks (idx - 1 - ps.length)) B

theorem wavefrontBasisSteps_length (ps : List Primes) (ks : List ℕ) :
    (wavefrontBasisSteps ps ks).length = 1 + ps.length + ks.length := by
  unfold wavefrontBasisSteps
  simp
  omega

theorem listAt_wavefrontBasisSteps_zero (ps : List Primes) (ks : List ℕ) :
    listAt 0 (wavefrontBasisSteps ps ks) 0 = trapHStepRF := rfl

theorem listAt_wavefrontBasisSteps_prime (ps : List Primes) (ks : List ℕ)
    {i : ℕ} (hi : i < ps.length) :
    listAt 0 (wavefrontBasisSteps ps ks) (1 + i) =
      cocyclePrimeStepRF (listAt defaultPrime ps i) := by
  unfold wavefrontBasisSteps
  rw [Nat.add_comm 1 i]
  change listAt 0 (ps.map cocyclePrimeStepRF ++ ks.map zetaStepRF) i = _
  rw [listAt_append_left (by simp [hi])]
  exact listAt_map cocyclePrimeStepRF defaultPrime 0 ps hi

theorem listAt_wavefrontBasisSteps_zeta (ps : List Primes) (ks : List ℕ)
    {j : ℕ} (hj : j < ks.length) :
    listAt 0 (wavefrontBasisSteps ps ks) (1 + ps.length + j) =
      zetaStepRF (listAt 2 ks j) := by
  unfold wavefrontBasisSteps
  have hidx : 1 + ps.length + j = (ps.length + j) + 1 := by omega
  rw [hidx]
  change listAt 0 (ps.map cocyclePrimeStepRF ++ ks.map zetaStepRF) (ps.length + j) = _
  rw [listAt_append_right (by simp)]
  have hsub : ps.length + j - (ps.map cocyclePrimeStepRF).length = j := by simp
  rw [hsub]
  exact listAt_map zetaStepRF 2 0 ks hj

/-- **Uniform Pointwise Step Law for `wavefrontBasisSeqs`**:
For every `idx < (wavefrontBasisSteps ps ks).length` and `B ≥ 1`,
`seq idx (B + 1) - seq idx B = (step idx).eval B` with non-vanishing denominator at `B`. -/
theorem wavefrontBasisSeqs_step_eval (ps : List Primes) (ks : List ℕ)
    {idx B : ℕ} (hidx : idx < 1 + ps.length + ks.length) (hB : 1 ≤ B) :
    (listAt 0 (wavefrontBasisSteps ps ks) idx).den.eval (B : ℚ) ≠ 0 ∧
      wavefrontBasisSeqs ps ks idx (B + 1) - wavefrontBasisSeqs ps ks idx B =
        (listAt 0 (wavefrontBasisSteps ps ks) idx).eval (B : ℚ) := by
  by_cases h0 : idx = 0
  · subst h0
    rw [listAt_wavefrontBasisSteps_zero]
    unfold wavefrontBasisSeqs
    simp only [↓reduceIte]
    obtain ⟨hd, hev⟩ := eval_trapHStepRF hB
    exact ⟨hd, hev.symm⟩
  · by_cases hp : idx - 1 < ps.length
    · have h1 : idx = 1 + (idx - 1) := by omega
      have hden_eq : listAt 0 (wavefrontBasisSteps ps ks) idx =
          cocyclePrimeStepRF (listAt defaultPrime ps (idx - 1)) := by
        conv_lhs => rw [h1]
        exact listAt_wavefrontBasisSteps_prime ps ks hp
      rw [hden_eq]
      unfold wavefrontBasisSeqs
      simp only [h0, hp, ↓reduceIte]
      obtain ⟨hd, hev⟩ := eval_cocyclePrimeStepRF (listAt defaultPrime ps (idx - 1)) hB
      exact ⟨hd, hev.symm⟩
    · have hj : idx - 1 - ps.length < ks.length := by omega
      have h2 : idx = 1 + ps.length + (idx - 1 - ps.length) := by omega
      have hstep_eq : listAt 0 (wavefrontBasisSteps ps ks) idx =
          zetaStepRF (listAt 2 ks (idx - 1 - ps.length)) := by
        conv_lhs => rw [h2]
        exact listAt_wavefrontBasisSteps_zeta ps ks hj
      rw [hstep_eq]
      unfold wavefrontBasisSeqs
      simp only [h0, hp, ↓reduceIte]
      obtain ⟨hd, hev⟩ := eval_zetaStepRF (listAt 2 ks (idx - 1 - ps.length)) B
      exact ⟨hd, hev.symm⟩

/-- **Flat Indexed Cohomological Independence Theorem** (Direct Input to `DiffElimination`):
If `∑_{idx < N} u(idx) • step(idx) = R.delta`, then `u(idx) = 0` for all `idx < N`. -/
theorem wavefrontBasis_cohom_indep {ps : List Primes} {ks : List ℕ}
    (hps_nd : ps.Nodup) (hks_nd : ks.Nodup) (hks_ge2 : ∀ m ∈ ks, 2 ≤ m)
    {u : ℕ → ℚ} {R : QRatFunc}
    (hrel :
      ratFuncRangeSum
        (fun idx => QRatFunc.smul (u idx) (listAt 0 (wavefrontBasisSteps ps ks) idx))
        (1 + ps.length + ks.length) = R.delta) :
    ∀ idx < 1 + ps.length + ks.length, u idx = 0 := by
  let g : ℕ → QRatFunc := fun idx =>
    QRatFunc.smul (u idx) (listAt 0 (wavefrontBasisSteps ps ks) idx)
  have hsplit :
      ratFuncRangeSum g (1 + ps.length + ks.length) =
        wavefrontLinearComb ps ks (u 0)
          (fun i => u (1 + i)) (fun j => u (1 + ps.length + j)) := by
    rw [ratFuncRangeSum_append g (1 + ps.length) ks.length,
        ratFuncRangeSum_append g 1 ps.length]
    have hhead : ratFuncRangeSum g 1 = QRatFunc.smul (u 0) trapHStepRF := by
      change (0 : QRatFunc) + g 0 = QRatFunc.smul (u 0) trapHStepRF
      rw [_root_.zero_add]
      dsimp [g]
      rw [listAt_wavefrontBasisSteps_zero]
    have hmid : ratFuncRangeSum (fun i => g (1 + i)) ps.length =
        ratFuncRangeSum (fun i => QRatFunc.smul (u (1 + i))
          (cocyclePrimeStepRF (listAt defaultPrime ps i))) ps.length := by
      clear hrel
      generalize hlen : ps.length = m
      have hm_le : m ≤ ps.length := by omega
      clear hlen
      induction m with
      | zero => rfl
      | succ r ih =>
        unfold ratFuncRangeSum
        rw [ih (by omega)]
        congr 1
        dsimp [g]
        rw [listAt_wavefrontBasisSteps_prime ps ks (by omega)]
    have htail : ratFuncRangeSum (fun j => g (1 + ps.length + j)) ks.length =
        ratFuncRangeSum (fun j => QRatFunc.smul (u (1 + ps.length + j))
          (zetaStepRF (listAt 2 ks j))) ks.length := by
      clear hrel
      generalize hlen : ks.length = m
      have hm_le : m ≤ ks.length := by omega
      clear hlen
      induction m with
      | zero => rfl
      | succ r ih =>
        unfold ratFuncRangeSum
        rw [ih (by omega)]
        congr 1
        dsimp [g]
        rw [listAt_wavefrontBasisSteps_zeta ps ks (by omega)]
    rw [hhead, hmid, htail]
    rfl
  rw [hsplit] at hrel
  obtain ⟨hu0, huP, huZ⟩ :=
    wavefrontLinearComb_eq_delta_imp_zero hps_nd hks_nd hks_ge2 hrel
  intro idx hidx
  by_cases h0 : idx = 0
  · subst h0; exact hu0
  · by_cases hp : idx - 1 < ps.length
    · have heq : idx = 1 + (idx - 1) := by omega
      rw [heq]
      exact huP (idx - 1) hp
    · have hj : idx - 1 - ps.length < ks.length := by omega
      have heq : idx = 1 + ps.length + (idx - 1 - ps.length) := by omega
      rw [heq]
      exact huZ (idx - 1 - ps.length) hj

end Expr

end ConstructiveContinuum
