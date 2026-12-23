/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Core.SternBrocot
public import ConstructiveContinuum.Valuation.TwinConstants
public import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive Factorization and Unnormalized Harmonic-Shoelace Logarithm (`HarmonicLog`)

File path: `ConstructiveContinuum/Valuation/HarmonicLog.lean`

This file establishes the arithmetic and geometric base of Section 5.1 of the manuscript:
1. **Constructive Interval Sums (`intervalSum`)**: Choice-free finite summation and splitting.
2. **Multiplicative Evaluation (`PrimeVec.toRat`) & Factorization (`ofPosNat`)**: Re-exported
   from `Core/SternBrocot.lean`, extended here with `dEVec` (`(dEVec B).toRat = dE B`).
3. **Hyperbolic Shoelace Logarithm (`wtLog`)**: Equivalence between hyperbolic Shoelace area
   and the trapezoidal harmonic sum (Equation 10), extended `ℤ`-linearly to `PrimeVec`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Valuation

/-! ### 1. Constructive Interval Sums and Rational Inequalities -/

/-- Constructive sum of `f k` over `k ∈ [a, b)` (`k = a, a + 1, ..., b - 1`). -/
def intervalSum (f : ℕ → ℚ) (a b : ℕ) : ℚ :=
  (Finset.range (b - a)).sum fun j => f (a + j)

@[simp]
theorem intervalSum_self (f : ℕ → ℚ) (a : ℕ) : intervalSum f a a = 0 := by
  simp [intervalSum]

theorem intervalSum_eq_zero_of_le {a b : ℕ} (h : b ≤ a) (f : ℕ → ℚ) :
    intervalSum f a b = 0 := by
  unfold intervalSum
  rw [Nat.sub_eq_zero_of_le h, Finset.sum_range_zero]

theorem intervalSum_add_adjacent {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℚ) :
    intervalSum f a b + intervalSum f b c = intervalSum f a c := by
  have hsub : c - a = (b - a) + (c - b) := by omega
  unfold intervalSum
  rw [hsub, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  omega

theorem intervalSum_succ_right {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℚ) :
    intervalSum f a (b + 1) = intervalSum f a b + f b := by
  have hsub : b + 1 - a = (b - a) + 1 := by omega
  unfold intervalSum
  rw [hsub, Finset.sum_range_succ]
  have hidx : a + (b - a) = b := by omega
  rw [hidx]

theorem intervalSum_succ_left {a b : ℕ} (hab : a < b) (f : ℕ → ℚ) :
    intervalSum f a b = f a + intervalSum f (a + 1) b := by
  rw [← intervalSum_add_adjacent (Nat.le_succ a) hab f,
      intervalSum_succ_right (Nat.le_refl a), intervalSum_self, zero_add]

theorem intervalSum_shift_one (f : ℕ → ℚ) (a b : ℕ) :
    intervalSum (fun k => f (k + 1)) a b = intervalSum f (a + 1) (b + 1) := by
  unfold intervalSum
  have hsub : (b + 1) - (a + 1) = b - a := by omega
  rw [hsub]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [Nat.add_right_comm]

theorem intervalSum_add_distrib (a b : ℕ) (f g : ℕ → ℚ) :
    intervalSum (fun k => f k + g k) a b = intervalSum f a b + intervalSum g a b := by
  unfold intervalSum
  exact Finset.sum_add_distrib

theorem intervalSum_sub_eq (a b : ℕ) (f g : ℕ → ℚ) :
    intervalSum (fun k => f k - g k) a b = intervalSum f a b - intervalSum g a b := by
  unfold intervalSum
  exact Finset.sum_sub_distrib _ _

theorem intervalSum_mul_const (a b : ℕ) (c : ℚ) (f : ℕ → ℚ) :
    intervalSum (fun k => c * f k) a b = c * intervalSum f a b := by
  unfold intervalSum
  rw [Finset.mul_sum]

theorem intervalSum_sub_telescope {a b : ℕ} (hab : a ≤ b) (g : ℕ → ℚ) :
    intervalSum (fun k => g k - g (k + 1)) a b = g a - g b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    rw [Nat.add_zero, intervalSum_self, sub_self]
  | succ m ih =>
    rw [← Nat.add_assoc, intervalSum_succ_right (by omega), ih (by omega)]
    ring

theorem intervalSum_le_intervalSum {a b : ℕ} {f g : ℕ → ℚ}
    (h : ∀ k, a ≤ k → k < b → f k ≤ g k) :
    intervalSum f a b ≤ intervalSum g a b := by
  by_cases hab : a ≤ b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero =>
      simp [intervalSum_self]
    | succ m ih =>
      rw [← Nat.add_assoc, intervalSum_succ_right (by omega),
          intervalSum_succ_right (by omega)]
      have hhead : intervalSum f a (a + m) ≤ intervalSum g a (a + m) :=
        ih fun k hk1 hk2 => h k hk1 (by omega)
      have hlast : f (a + m) ≤ g (a + m) := h (a + m) (by omega) (by omega)
      exact add_le_add hhead hlast
  · have hba : b ≤ a := by omega
    rw [intervalSum_eq_zero_of_le hba, intervalSum_eq_zero_of_le hba]

theorem intervalSum_lt_intervalSum {a b : ℕ} (hab : a < b) {f g : ℕ → ℚ}
    (h : ∀ k, a ≤ k → k < b → f k < g k) :
    intervalSum f a b < intervalSum g a b := by
  rw [intervalSum_succ_left hab, intervalSum_succ_left hab]
  have hhead : f a < g a := h a (Nat.le_refl a) hab
  have htail : intervalSum f (a + 1) b ≤ intervalSum g (a + 1) b :=
    intervalSum_le_intervalSum fun k hk1 hk2 => le_of_lt (h k (by omega) hk2)
  linarith

theorem intervalSum_nonneg {a b : ℕ} {f : ℕ → ℚ}
    (hf : ∀ k, a ≤ k → k < b → 0 ≤ f k) : 0 ≤ intervalSum f a b := by
  have h0 : intervalSum (fun _ => 0) a b = 0 := by
    unfold intervalSum
    simp
  rw [← h0]
  exact intervalSum_le_intervalSum hf

theorem intervalSum_const {a b : ℕ} (hab : a ≤ b) (c : ℚ) :
    intervalSum (fun _ => c) a b = ((b - a : ℕ) : ℚ) * c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hsub : a + d - a = d := by omega
  rw [hsub]
  clear hab hsub
  induction d with
  | zero =>
    simp [intervalSum_self]
  | succ m ih =>
    rw [← Nat.add_assoc, intervalSum_succ_right (by omega), ih]
    push_cast
    ring

theorem intervalSum_mul_block {a c : ℕ} (hac : a ≤ c) (p : ℕ) (f : ℕ → ℚ) :
    intervalSum f (p * a) (p * c) =
      intervalSum (fun k => intervalSum f (p * k) (p * (k + 1))) a c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hac
  induction d with
  | zero =>
    simp [intervalSum_self]
  | succ m ih =>
    have h1 : p * a ≤ p * (a + m) := Nat.mul_le_mul_left p (by omega)
    have h2 : p * (a + m) ≤ p * (a + m + 1) := Nat.mul_le_mul_left p (by omega)
    rw [← Nat.add_assoc, ← intervalSum_add_adjacent h1 h2,
        intervalSum_succ_right (by omega), ih (by omega)]

/-! ### 2. Re-exported Factorization Aliases & `dEVec` -/

/-- Transparent alias to `PrimeVec.ofPosNat` in `Core/SternBrocot.lean`. -/
abbrev ofPosNat : ℕ → PrimeVec := PrimeVec.ofPosNat

theorem ofPosNat_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1) : ofPosNat n = 0 :=
  PrimeVec.ofPosNat_eq_zero_of_le_one hn

@[simp]
theorem ofPosNat_one : ofPosNat 1 = 0 := PrimeVec.ofPosNat_one

theorem ofPosNat_step {n : ℕ} (hn : 2 ≤ n) :
    ofPosNat n =
      PrimeVec.single ⟨n.minFac, Nat.minFac_prime (by omega)⟩ 1 +
        ofPosNat (n / n.minFac) :=
  PrimeVec.ofPosNat_step hn

theorem ofPosNat_prime (p : Primes) : ofPosNat p.val = PrimeVec.single p 1 :=
  PrimeVec.ofPosNat_prime p

theorem ofPosNat_nonneg (n : ℕ) (p : Primes) : 0 ≤ ofPosNat n p :=
  PrimeVec.ofPosNat_nonneg n p

theorem wordLen_ofPosNat_step {n : ℕ} (hn : 2 ≤ n) :
    PrimeVec.wordLen (ofPosNat n) = 1 + PrimeVec.wordLen (ofPosNat (n / n.minFac)) :=
  PrimeVec.wordLen_ofPosNat_step hn

theorem wordLen_ofPosNat_lt {n : ℕ} (hn : 0 < n) : PrimeVec.wordLen (ofPosNat n) < n :=
  PrimeVec.wordLen_ofPosNat_lt hn

theorem toRat_ofPosNat {n : ℕ} (hn : 0 < n) : (ofPosNat n).toRat = (n : ℚ) :=
  PrimeVec.toRat_ofPosNat hn

/-- Transparent alias to `PrimeVec.ofPosRatParts` in `Core/SternBrocot.lean`. -/
abbrev ofPosRatParts : ℕ → ℕ → PrimeVec := PrimeVec.ofPosRatParts

theorem toRat_ofPosRatParts {num den : ℕ} (hnum : 0 < num) (hden : 0 < den) :
    (ofPosRatParts num den).toRat = (num : ℚ) / (den : ℚ) :=
  PrimeVec.toRat_ofPosRatParts hnum hden

/-- Exact `PrimeVec` representation of the Rational Euler Base `dE B = ((B + 1) / B) ^ B`. -/
def dEVec (B : ℕ) : PrimeVec :=
  if B = 0 then 0 else B • (ofPosNat (B + 1) - ofPosNat B)

/-- Evaluating `dEVec B` yields `dE B` identically for every `B : ℕ`. -/
@[simp]
theorem toRat_dEVec (B : ℕ) : (dEVec B).toRat = dE B := by
  by_cases hB : B = 0
  · subst hB
    simp [dEVec, dE]
  · have hpos : 0 < B := Nat.pos_of_ne_zero hB
    unfold dEVec
    simp only [hB, ↓reduceIte]
    rw [PrimeVec.toRat_nsmul, PrimeVec.toRat_sub,
        toRat_ofPosNat (by omega), toRat_ofPosNat hpos, dE_of_pos hpos]
    push_cast
    rfl

theorem ofPosNat_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ofPosNat (m * n) = ofPosNat m + ofPosNat n :=
  PrimeVec.ofPosNat_mul hm hn

theorem ofPosNat_pow {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ofPosNat (n ^ k) = k • ofPosNat n :=
  PrimeVec.ofPosNat_pow hn k

theorem ofPosNat_prime_pow (p : Primes) (k : ℕ) :
    ofPosNat (p.val ^ k) = (k : ℤ) • PrimeVec.single p 1 :=
  PrimeVec.ofPosNat_prime_pow p k

theorem ofPosRatParts_mul_left {k a b : ℕ} (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) :
    ofPosRatParts (k * a) (k * b) = ofPosRatParts a b :=
  PrimeVec.ofPosRatParts_mul_left hk ha hb

/-! ### 3. Hyperbolic Shoelace Area and Unnormalized `wtLog` -/

/-- Sampled rational node `(k / B, B / k)` along the algebraic equator `xw = 1`. -/
def hypNode (B k : ℕ) : RatPoint :=
  ((k : ℚ) / (B : ℚ), (B : ℚ) / (k : ℚ))

/-- Elementary trapezoidal harmonic summand `(1 / 2) * (1 / k + 1 / (k + 1))`. -/
def trapStep (k : ℕ) : ℚ :=
  (1 / 2 : ℚ) * (1 / (k : ℚ) + 1 / ((k + 1 : ℕ) : ℚ))

/-- Trapezoidal harmonic sum over `[a, b)`. -/
def trapSum (a b : ℕ) : ℚ :=
  intervalSum trapStep a b

/-- Geometric Shoelace sector area along the hyperbolic equator from `t_{k+1}` to `t_k`
over `k ∈ [B, p * B)` (Equation 10, Line 1). -/
def wtLogPrimeGeom (B : ℕ) (p : Primes) : ℚ :=
  intervalSum (fun k => sectorStep (hypNode B (k + 1)) (hypNode B k)) B (p.val * B)

/-- Unnormalized rational logarithm on a prime `p` defined as `trapSum B (p * B)`. -/
def wtLogPrime (B : ℕ) (p : Primes) : ℚ :=
  trapSum B (p.val * B)

/-- Exact identity: each hyperbolic Shoelace wedge step coincides with `trapStep k`. -/
theorem sectorStep_hypNode_eq_trapStep {B k : ℕ} (hB : 0 < B) (hk : 0 < k) :
    sectorStep (hypNode B (k + 1)) (hypNode B k) = trapStep k := by
  have hb0 : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB)
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hBcancel : ∀ a c : ℚ, (a / (B : ℚ)) * ((B : ℚ) / c) = a / c := fun a c => by
    calc
      (a / (B : ℚ)) * ((B : ℚ) / c) = a * ((B : ℚ)⁻¹ * (B : ℚ)) * c⁻¹ := by
        simp only [div_eq_mul_inv]
        ring
      _ = a * 1 * c⁻¹ := by rw [inv_mul_cancel₀ hb0]
      _ = a / c := by
        simp only [div_eq_mul_inv]
        ring
  have hleft : ((k + 1 : ℕ) : ℚ) / (k : ℚ) = 1 + 1 / (k : ℚ) := by
    calc
      ((k + 1 : ℕ) : ℚ) / (k : ℚ) = ((k : ℚ) + 1) / (k : ℚ) := by push_cast; rfl
      _ = (k : ℚ) / (k : ℚ) + 1 / (k : ℚ) := add_div (k : ℚ) 1 (k : ℚ)
      _ = 1 + 1 / (k : ℚ) := by rw [div_self hk0]
  have hright : (k : ℚ) / ((k + 1 : ℕ) : ℚ) = 1 - 1 / ((k + 1 : ℕ) : ℚ) := by
    calc
      (k : ℚ) / ((k + 1 : ℕ) : ℚ) = (((k + 1 : ℕ) : ℚ) - 1) / ((k + 1 : ℕ) : ℚ) := by
        congr 1
        push_cast
        ring
      _ = ((k + 1 : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ) - 1 / ((k + 1 : ℕ) : ℚ) :=
        sub_div ((k + 1 : ℕ) : ℚ) 1 ((k + 1 : ℕ) : ℚ)
      _ = 1 - 1 / ((k + 1 : ℕ) : ℚ) := by rw [div_self hk1]
  unfold sectorStep wedge hypNode trapStep
  dsimp only
  rw [hBcancel, hBcancel, hleft, hright]
  ring

/-- Geometric hyperbolic Shoelace area equals `wtLogPrime B p` identically for all `B : ℕ`. -/
theorem wtLogPrimeGeom_eq_wtLogPrime (B : ℕ) (p : Primes) :
    wtLogPrimeGeom B p = wtLogPrime B p := by
  by_cases hB : B = 0
  · subst hB
    simp [wtLogPrimeGeom, wtLogPrime, trapSum, intervalSum]
  · have hpos : 0 < B := Nat.pos_of_ne_zero hB
    unfold wtLogPrimeGeom wtLogPrime trapSum intervalSum
    apply Finset.sum_congr rfl
    intro j _
    exact sectorStep_hypNode_eq_trapStep hpos (by omega)

/-- **Equation 10 (Boundary--Interior Harmonic Expansion)**:
For `B > 0`, `wtLogPrime B p = 1/(2B) + ∑_{k=B+1}^{pB-1} (1/k) + 1/(2pB)`. -/
theorem wtLogPrime_eq_harmonic {B : ℕ} (hB : 0 < B) (p : Primes) :
    wtLogPrime B p =
      1 / (2 * (B : ℚ)) +
        intervalSum (fun k => 1 / (k : ℚ)) (B + 1) (p.val * B) +
        1 / (2 * ((p.val * B : ℕ) : ℚ)) := by
  have hp2 : 2 ≤ p.val := p.prop.two_le
  have hlt : B < p.val * B := by
    calc
      B = 1 * B := (Nat.one_mul B).symm
      _ < 2 * B := by omega
      _ ≤ p.val * B := Nat.mul_le_mul_right B hp2
  have hhalf : ∀ x : ℚ, (1 / 2 : ℚ) * (1 / x) = 1 / (2 * x) := fun x => by
    rw [div_mul_div_comm, one_mul]
  unfold wtLogPrime trapSum trapStep
  rw [intervalSum_mul_const, intervalSum_add_distrib,
      intervalSum_shift_one (fun k : ℕ => 1 / (k : ℚ)) B (p.val * B),
      intervalSum_succ_left hlt, intervalSum_succ_right (by omega)]
  rw [← hhalf (B : ℚ), ← hhalf ((p.val * B : ℕ) : ℚ)]
  ring

theorem trapStep_pos {k : ℕ} (hk : 0 < k) : 0 < trapStep k := by
  have hk_q : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  unfold trapStep
  positivity

theorem wtLogPrime_pos {B : ℕ} (hB : 0 < B) (p : Primes) : 0 < wtLogPrime B p := by
  have hp2 : 2 ≤ p.val := p.prop.two_le
  have hlt : B < p.val * B := by
    calc
      B = 1 * B := (Nat.one_mul B).symm
      _ < 2 * B := by omega
      _ ≤ p.val * B := Nat.mul_le_mul_right B hp2
  unfold wtLogPrime trapSum
  rw [intervalSum_succ_left hlt]
  have hhead : 0 < trapStep B := trapStep_pos hB
  have htail : 0 ≤ intervalSum trapStep (B + 1) (p.val * B) :=
    intervalSum_nonneg fun _ hk _ => le_of_lt (trapStep_pos (by omega))
  linarith

/-- Prime-basis `ℤ`-linear extension `wtLog B : PrimeVec → ℚ`. -/
def wtLog (B : ℕ) (v : PrimeVec) : ℚ :=
  v.support.sum fun p => (v p : ℚ) * wtLogPrime B p

theorem wtLog_eq_sum_of_subset (B : ℕ) (v : PrimeVec) (S : Finset Primes) (hS : v.support ⊆ S) :
    wtLog B v = S.sum (fun p => (v p : ℚ) * wtLogPrime B p) := by
  apply PrimeVec.sum_primes_subset hS
  intro p _ hpnot
  rw [PrimeVec.not_mem_support.mp hpnot]
  simp

@[simp]
theorem wtLog_zero (B : ℕ) : wtLog B 0 = 0 := by
  simp [wtLog]

@[simp]
theorem wtLog_single (B : ℕ) (p : Primes) (a : ℤ) :
    wtLog B (PrimeVec.single p a) = (a : ℚ) * wtLogPrime B p := by
  by_cases ha : a = 0
  · have h0 : PrimeVec.single p a = 0 := by ext q; simp [ha]
    rw [h0, wtLog_zero, ha]
    simp
  · unfold wtLog
    rw [PrimeVec.support_single_of_ne_zero ha, Finset.sum_singleton, PrimeVec.single_eq_same]

/-- Exact group homomorphism property: `wtLog B (v + w) = wtLog B v + wtLog B w`. -/
theorem wtLog_add (B : ℕ) (v w : PrimeVec) :
    wtLog B (v + w) = wtLog B v + wtLog B w := by
  let S := v.support ∪ w.support
  have hvS : v.support ⊆ S := Finset.subset_union_left
  have hwS : w.support ⊆ S := Finset.subset_union_right
  have hvwS : (v + w).support ⊆ S := fun p hp => (Finset.mem_filter.mp hp).1
  rw [wtLog_eq_sum_of_subset B (v + w) S hvwS,
      wtLog_eq_sum_of_subset B v S hvS,
      wtLog_eq_sum_of_subset B w S hwS,
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [PrimeVec.add_apply]
  push_cast
  ring

theorem wtLog_neg (B : ℕ) (v : PrimeVec) : wtLog B (-v) = -wtLog B v := by
  have h0 : wtLog B v + wtLog B (-v) = 0 := by
    rw [← wtLog_add, add_neg_cancel, wtLog_zero]
  linarith

theorem wtLog_sub (B : ℕ) (v w : PrimeVec) : wtLog B (v - w) = wtLog B v - wtLog B w := by
  rw [sub_eq_add_neg, wtLog_add, wtLog_neg, sub_eq_add_neg]

theorem wtLog_nsmul (B n : ℕ) (v : PrimeVec) : wtLog B (n • v) = (n : ℚ) * wtLog B v := by
  induction n with
  | zero =>
    rw [zero_nsmul, wtLog_zero]
    simp
  | succ m ih =>
    rw [succ_nsmul, wtLog_add, ih]
    push_cast
    ring

theorem wtLog_zsmul (B : ℕ) (z : ℤ) (v : PrimeVec) : wtLog B (z • v) = (z : ℚ) * wtLog B v := by
  cases z with
  | ofNat n =>
    change wtLog B (n • v) = ((n : ℕ) : ℚ) * wtLog B v
    exact wtLog_nsmul B n v
  | negSucc n =>
    rw [PrimeVec.negSucc_zsmul, wtLog_neg, wtLog_nsmul, Int.negSucc_eq]
    push_cast
    ring

end Valuation

end ConstructiveContinuum
