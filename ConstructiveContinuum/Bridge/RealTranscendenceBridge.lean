/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Horizon.HorizonTrichotomy
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bridge to Classical Irrationality and Transcendence (`RealTranscendenceBridge`)

File path: `ConstructiveContinuum/Bridge/RealTranscendenceBridge.lean`

This isolated bridge module connects the constructive `ℤ`-valued Exterior Flux engine
(`Horizon/ExteriorFlux.lean`) to Mathlib's classical definitions on `ℝ`:
1. **Horizon Compactness (`IsCompactHorizonApprox M α w`)**: Formalizes uniform simultaneous
   approximation `∀ j, |w_{B, j} - w_{B, 0} * α^j| → 0` as `B → ∞` in elementary `ε-N` form.
2. **Degree-`1` Bridge (`irrational_of_persistent_flux_one`)**: A compact degree-`1` wavefront
   with `HasPersistentFlux 1 w` forces classical `Irrational α` (`α ∉ range ((↑) : ℚ → ℝ)`),
   illustrated directly on `√(m² + 1)` via `pellVec1`.
3. **Full Lemma A Bridge (`transcendental_of_persistent_exteriorFlux`)**:
   If for every operator degree `M ≥ 1`, `α : ℝ` admits a compact horizon approximation `w`
   sustaining `HasPersistentFlux M w`, then `α` satisfies Mathlib's official classical
   transcendence predicate **`Transcendental ℚ α`** (`¬ IsAlgebraic ℚ α`, i.e., `α` is not a root
   of any non-zero polynomial in `Polynomial ℚ`)!
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Bridge

open Horizon

/-! ### 1. Structural `Real` Helpers for `finSum` and Horizon Compactness -/

theorem finSum_int_cast_real {n : ℕ} (f : Fin n → ℤ) :
    ((finSum f : ℤ) : ℝ) = finSum (fun i => (f i : ℝ)) := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    unfold finSum
    dsimp only
    rw [Int.cast_add, ih (fun j => f j.succ)]

theorem abs_finSum_le {n : ℕ} (f : Fin n → ℝ) :
    |finSum f| ≤ finSum (fun i => |f i|) := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    unfold finSum
    dsimp only
    have h1 := abs_add_le (f 0) (finSum (fun j => f j.succ))
    have h2 := ih (fun j => f j.succ)
    linarith [h1, h2]

theorem finSum_nonneg_real {n : ℕ} {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    unfold finSum
    exact add_nonneg (hf 0) (ih fun j => hf j.succ)

theorem finSum_le_finSum_real {n : ℕ} {f g : Fin n → ℝ} (hfg : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    unfold finSum
    have h0 := hfg 0
    have htail := ih (fun j => hfg j.succ)
    linarith [h0, htail]

/-- Simultaneous horizon compactness for `(1, α, α², ..., α^M)` in elementary `ε-N` form:
for every `ε > 0`, eventually `|(w B j : ℝ) - (w B 0 : ℝ) * α ^ j| < ε` for all `j`. -/
def IsCompactHorizonApprox (M : ℕ) (α : ℝ) (w : ℕ → HorizonVec M) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ j : Fin (M + 1),
    |(w B j : ℝ) - (w B 0 : ℝ) * α ^ j.val| < ε

/-- Real polynomial evaluation of an integer coefficient vector `c : HorizonVec M` at `α : ℝ`:
`∑_{j=0}^M c_j * α^j`. -/
def evalIntVec (M : ℕ) (c : HorizonVec M) (α : ℝ) : ℝ :=
  finSum fun j : Fin (M + 1) => (c j : ℝ) * α ^ j.val

/-- **Core Annihilation Estimate**:
If `evalIntVec M c α = 0` and `IsCompactHorizonApprox M α w`, then for sufficiently large `B`,
`|(dotInt c (w B) : ℝ)| < 1`, hence `(dotInt c (w B)).natAbs < 1`. -/
theorem eventually_natAbs_dotInt_lt_one {M : ℕ} {α : ℝ} {w : ℕ → HorizonVec M}
    (hcomp : IsCompactHorizonApprox M α w) (c : HorizonVec M)
    (hroot : evalIntVec M c α = 0) :
    ∃ B_c : ℕ, ∀ B ≥ B_c, (dotInt c (w B)).natAbs < 1 := by
  let L : ℝ := finSum (fun j : Fin (M + 1) => |(c j : ℝ)|) + 1
  have hsum_nn : 0 ≤ finSum (fun j : Fin (M + 1) => |(c j : ℝ)|) :=
    finSum_nonneg_real fun j => abs_nonneg _
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  have hε_pos : 0 < (1 : ℝ) / (2 * L) := by positivity
  obtain ⟨B_c, hBc⟩ := hcomp ((1 : ℝ) / (2 * L)) hε_pos
  refine ⟨B_c, fun B hB => ?_⟩
  have hident : ((dotInt c (w B) : ℤ) : ℝ) =
      finSum (fun j : Fin (M + 1) =>
        (c j : ℝ) * ((w B j : ℝ) - (w B 0 : ℝ) * α ^ j.val)) := by
    unfold dotInt
    rw [finSum_int_cast_real]
    have hzero_term : (w B 0 : ℝ) * evalIntVec M c α = 0 := by
      rw [hroot, mul_zero]
    unfold evalIntVec at hzero_term
    rw [← finSum_mul_left] at hzero_term
    calc
      finSum (fun i : Fin (M + 1) => ((c i * w B i : ℤ) : ℝ))
        = finSum (fun i : Fin (M + 1) => (c i : ℝ) * (w B i : ℝ)) -
            finSum (fun j : Fin (M + 1) => (w B 0 : ℝ) * ((c j : ℝ) * α ^ j.val)) := by
            rw [hzero_term, sub_zero]
            apply finSum_congr
            intro i
            push_cast
            rfl
      _ = finSum (fun j : Fin (M + 1) =>
            (c j : ℝ) * ((w B j : ℝ) - (w B 0 : ℝ) * α ^ j.val)) := by
            rw [sub_eq_add_neg, ← finSum_neg, ← finSum_add]
            apply finSum_congr
            intro j
            ring
  have habs_lt_one : |((dotInt c (w B) : ℤ) : ℝ)| < 1 := by
    rw [hident]
    have h1 := abs_finSum_le (fun j : Fin (M + 1) =>
      (c j : ℝ) * ((w B j : ℝ) - (w B 0 : ℝ) * α ^ j.val))
    have h2 : finSum (fun j : Fin (M + 1) =>
          |(c j : ℝ) * ((w B j : ℝ) - (w B 0 : ℝ) * α ^ j.val)|) ≤
        finSum (fun j : Fin (M + 1) => |(c j : ℝ)| * ((1 : ℝ) / (2 * L))) := by
      apply finSum_le_finSum_real
      intro j
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (le_of_lt (hBc B hB j)) (abs_nonneg _)
    rw [finSum_mul_right] at h2
    have hL_ne : L ≠ 0 := ne_of_gt hL_pos
    have h3 : finSum (fun j : Fin (M + 1) => |(c j : ℝ)|) * ((1 : ℝ) / (2 * L)) <
        L * ((1 : ℝ) / (2 * L)) := by
      apply mul_lt_mul_of_pos_right _ hε_pos
      dsimp only [L]
      linarith
    have hhalf : L * ((1 : ℝ) / (2 * L)) = (1 : ℝ) / 2 := by
      field_simp [hL_ne]
    linarith [h1, h2, h3, hhalf]
  set z : ℤ := dotInt c (w B)
  have hnat_cast : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
    rcases le_or_gt 0 z with hz | hz
    · have hz_r : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      have hna : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz
      rw [abs_of_nonneg hz_r, ← Int.cast_natCast, hna]
    · have hz_r : (z : ℝ) < 0 := by exact_mod_cast hz
      have hna : (z.natAbs : ℤ) = -z := by omega
      rw [abs_of_neg hz_r, ← Int.cast_natCast, hna, Int.cast_neg]
  rw [← hnat_cast] at habs_lt_one
  exact_mod_cast habs_lt_one

/-- **No Integer Polynomial Relation at Degree `M`**:
If `w` is a compact horizon approximation to `α` with `HasPersistentFlux M w`, then **no**
non-zero integer vector `c : HorizonVec M` can satisfy `∑_{j=0}^M c_j α^j = 0`. -/
theorem evalIntVec_ne_zero_of_persistentFlux {M : ℕ} {α : ℝ} {w : ℕ → HorizonVec M}
    (hcomp : IsCompactHorizonApprox M α w) (hflux : HasPersistentFlux M w)
    (c : HorizonVec M) (hc : IsNonZeroVec c) :
    evalIntVec M c α ≠ 0 := by
  intro hroot
  obtain ⟨B_c, hsmall⟩ := eventually_natAbs_dotInt_lt_one hcomp c hroot
  obtain ⟨B, hB_ge, hrepel⟩ := persistent_flux_repels_hyperplane hflux c hc B_c
  have hlt := hsmall B hB_ge
  omega

/-! ### 2. Classical Irrationality Bridge (`M = 1`) and Pell `√(m² + 1)` Showcase -/

/-- **Degree-`1` Classical Irrationality Bridge**:
Any `α : ℝ` admitting a compact degree-`1` horizon wavefront with `HasPersistentFlux 1 w`
is classically `Irrational α`! -/
theorem irrational_of_persistent_flux_one {α : ℝ} {w : ℕ → HorizonVec 1}
    (hcomp : IsCompactHorizonApprox 1 α w) (hflux : HasPersistentFlux 1 w) :
    Irrational α := by
  rw [Irrational]
  rintro ⟨q, rfl⟩
  let c : HorizonVec 1 := vec2 (-q.num) (q.den : ℤ)
  have hc : IsNonZeroVec c := by
    refine ⟨1, ?_⟩
    simp only [c, vec2_one, ne_eq, Int.natCast_eq_zero]
    exact q.den_nz
  apply evalIntVec_ne_zero_of_persistentFlux hcomp hflux c hc
  unfold evalIntVec
  rw [finSum_two]
  simp only [c, vec2_zero, vec2_one, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
  have hden0 : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hrat : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    exact_mod_cast (Rat.num_div_den q).symm
  rw [hrat]
  push_cast
  field_simp [hden0]
  ring

/-- Demonstration on `HorizonTrichotomy.pellVec1`: for every `m ≥ 1`, `pellVec1 m` is a
compact horizon approximation to `Real.sqrt (m² + 1)`, immediately proving
`Irrational (Real.sqrt (m² + 1))` (including `Irrational (Real.sqrt 2)` at `m = 1`). -/
theorem pellVec1_isCompactHorizonApprox {m : ℕ} (hm : 1 ≤ m) :
    IsCompactHorizonApprox 1 (Real.sqrt ((m : ℝ) ^ 2 + 1)) (pellVec1 m) := by
  have hq_ge_B : ∀ B : ℕ, (B : ℤ) ≤ pellQ m B := by
    intro B
    induction B with
    | zero => rfl
    | succ k ih =>
      rw [pellQ_succ]
      have hp1 : (1 : ℤ) ≤ pellP m k := (pell_pos hm k).1
      have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      have hqk_nn : (0 : ℤ) ≤ pellQ m k := by omega
      have hmk : pellQ m k ≤ (m : ℤ) * pellQ m k := by nlinarith [hm1, hqk_nn]
      push_cast
      linarith [ih, hp1, hmk]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
  let B₀ : ℕ := max 1 N₀
  refine ⟨B₀, fun B hB j => ?_⟩
  have hBN₀ : N₀ ≤ B := le_trans (le_max_right 1 N₀) hB
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · simp only [Fin.val_zero, pow_zero, mul_one, sub_self, abs_zero]
    exact hε
  · have hj'0 : j' = 0 := Fin.ext (by omega)
    subst hj'0
    change |(pellP m B : ℝ) - (pellQ m B : ℝ) * Real.sqrt ((m : ℝ) ^ 2 + 1) ^ 1| < ε
    rw [pow_one]
    let D : ℝ := (m : ℝ) ^ 2 + 1
    have hD_nn : 0 ≤ D := by dsimp only [D]; positivity
    have hsq_sqrt : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_nn
    have hp_pos : (1 : ℝ) ≤ (pellP m B : ℝ) := by exact_mod_cast (pell_pos hm B).1
    have hq_ge : (B : ℝ) ≤ (pellQ m B : ℝ) := by exact_mod_cast hq_ge_B B
    have hsum_pos : 0 < (pellP m B : ℝ) + (pellQ m B : ℝ) * Real.sqrt D := by
      have hq_nn : (0 : ℝ) ≤ (pellQ m B : ℝ) := by
        have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
        linarith
      have hs_nn : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
      nlinarith [hp_pos, hq_nn, hs_nn]
    have hprod_diff :
        ((pellP m B : ℝ) - (pellQ m B : ℝ) * Real.sqrt D) *
          ((pellP m B : ℝ) + (pellQ m B : ℝ) * Real.sqrt D) = (-1 : ℝ) ^ B := by
      have hnorm_r : (pellP m B : ℝ) ^ 2 - D * (pellQ m B : ℝ) ^ 2 = (-1 : ℝ) ^ B := by
        dsimp only [D]
        exact_mod_cast pell_norm_identity m B
      calc
        ((pellP m B : ℝ) - (pellQ m B : ℝ) * Real.sqrt D) *
            ((pellP m B : ℝ) + (pellQ m B : ℝ) * Real.sqrt D)
          = (pellP m B : ℝ) ^ 2 - Real.sqrt D ^ 2 * (pellQ m B : ℝ) ^ 2 := by ring
        _ = (pellP m B : ℝ) ^ 2 - D * (pellQ m B : ℝ) ^ 2 := by rw [hsq_sqrt]
        _ = (-1 : ℝ) ^ B := hnorm_r
    have habs_prod :
        |(pellP m B : ℝ) - (pellQ m B : ℝ) * Real.sqrt D| *
          ((pellP m B : ℝ) + (pellQ m B : ℝ) * Real.sqrt D) = 1 := by
      have h := congrArg abs hprod_diff
      rw [abs_mul, abs_of_pos hsum_pos, abs_pow, abs_neg, abs_one, one_pow] at h
      exact h
    have hsum_gt_B : (B : ℝ) < (pellP m B : ℝ) + (pellQ m B : ℝ) * Real.sqrt D := by
      have hsqrt_ge1 : 1 ≤ Real.sqrt D := by
        rw [← Real.sqrt_one]
        apply Real.sqrt_le_sqrt
        dsimp only [D]
        linarith [sq_nonneg (m : ℝ)]
      have hq_nn : (0 : ℝ) ≤ (pellQ m B : ℝ) := by
        have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
        linarith [hq_ge, hB_nn]
      have hq_le : (pellQ m B : ℝ) ≤ (pellQ m B : ℝ) * Real.sqrt D := by
        nlinarith [hq_nn, hsqrt_ge1]
      linarith [hp_pos, hq_ge, hq_le]
    have hB_gt_inv : 1 / ε < (B : ℝ) := by
      have hle : (N₀ : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hBN₀
      linarith [hN₀, hle]
    have hinv_gt : 1 < ε * ((pellP m B : ℝ) + (pellQ m B : ℝ) * Real.sqrt D) := by
      have h1_comm : 1 < (B : ℝ) * ε := (div_lt_iff₀ hε).mp hB_gt_inv
      have h1 : 1 < ε * (B : ℝ) := by linarith [h1_comm]
      have h2 : ε * (B : ℝ) <
          ε * ((pellP m B : ℝ) + (pellQ m B : ℝ) * Real.sqrt D) :=
        mul_lt_mul_of_pos_left hsum_gt_B hε
      linarith [h1, h2]
    nlinarith [habs_prod, hinv_gt, hsum_pos]

/-- Showcase corollary: `Real.sqrt (m² + 1)` is classically irrational via Exterior Flux! -/
theorem irrational_sqrt_sq_add_one {m : ℕ} (hm : 1 ≤ m) :
    Irrational (Real.sqrt ((m : ℝ) ^ 2 + 1)) :=
  irrational_of_persistent_flux_one
    (pellVec1_isCompactHorizonApprox hm)
    (pellVec1_hasPersistentFlux m)

/-! ### 3. Full Transcendence Bridge (`Polynomial ℚ` Clearing & `Transcendental ℚ α`) -/

/-- Structural product over `Fin n` for clearing rational polynomial denominators. -/
private def finProdNat : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 1
  | _ + 1, f => f 0 * finProdNat (fun j => f j.succ)

private theorem finProdNat_pos {n : ℕ} {f : Fin n → ℕ} (hf : ∀ i, 0 < f i) :
    0 < finProdNat f := by
  induction n with
  | zero => exact Nat.one_pos
  | succ k ih =>
    unfold finProdNat
    exact Nat.mul_pos (hf 0) (ih fun j => hf j.succ)

private theorem dvd_finProdNat {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    f i ∣ finProdNat f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    unfold finProdNat
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact dvd_mul_right (f 0) _
    · exact dvd_mul_of_dvd_right (ih (fun m => f m.succ) j) (f 0)

private theorem sum_range_head_bridge {R : Type*} [AddCommMonoid R] (g : ℕ → R) (n : ℕ) :
    (Finset.range (n + 1)).sum g = g 0 + (Finset.range n).sum (fun k => g (k + 1)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ac_rfl

private theorem sum_range_succ_eq_finSum {R : Type*} [AddCommMonoid R]
    (M : ℕ) (g : ℕ → R) :
    (Finset.range (M + 1)).sum g = finSum (fun j : Fin (M + 1) => g j.val) := by
  induction M generalizing g with
  | zero =>
    rw [Finset.sum_range_one, finSum_one]
    rfl
  | succ k ih =>
    conv_rhs => unfold finSum
    rw [sum_range_head_bridge g (k + 1), ih (fun m => g (m + 1))]
    rfl

/-- Clear denominators of any non-zero `p : Polynomial ℚ` with `p.natDegree ≤ M` (`M ≥ 1`)
to obtain a non-zero integer vector `c : HorizonVec M` such that
`evalIntVec M c α = D * Polynomial.aeval α p`. -/
theorem exists_intVec_of_rat_polynomial {M : ℕ} (p : Polynomial ℚ) (hp_ne : p ≠ 0)
    (hdeg : p.natDegree ≤ M) (α : ℝ) :
    ∃ c : HorizonVec M, IsNonZeroVec c ∧
      (Polynomial.aeval α p = 0 → evalIntVec M c α = 0) := by
  let D : ℕ := finProdNat (fun j : Fin (M + 1) => (p.coeff j.val).den)
  have hD_pos : 0 < D :=
    finProdNat_pos fun j => Nat.pos_of_ne_zero (p.coeff j.val).den_nz
  let c : HorizonVec M := fun j =>
    (p.coeff j.val).num * ((D / (p.coeff j.val).den : ℕ) : ℤ)
  have hc_eq : ∀ j : Fin (M + 1), (c j : ℚ) = (D : ℚ) * p.coeff j.val := by
    intro j
    have hdvd : (p.coeff j.val).den ∣ D :=
      dvd_finProdNat (fun i : Fin (M + 1) => (p.coeff i.val).den) j
    have hmul_nat : (p.coeff j.val).den * (D / (p.coeff j.val).den) = D :=
      Nat.mul_div_cancel' hdvd
    have hden0 : ((p.coeff j.val).den : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (p.coeff j.val).den_nz
    have hrat := Rat.num_div_den (p.coeff j.val)
    dsimp only [c]
    push_cast
    calc
      ((p.coeff j.val).num : ℚ) * ((D / (p.coeff j.val).den : ℕ) : ℚ)
        = (((p.coeff j.val).num : ℚ) / ((p.coeff j.val).den : ℚ)) *
            (((p.coeff j.val).den : ℚ) * ((D / (p.coeff j.val).den : ℕ) : ℚ)) := by
            field_simp [hden0]
      _ = p.coeff j.val * (D : ℚ) := by
            rw [hrat]
            congr 1
            exact_mod_cast hmul_nat
      _ = (D : ℚ) * p.coeff j.val := mul_comm _ _
  have hc_nz : IsNonZeroVec c := by
    let j₀ : Fin (M + 1) := ⟨p.natDegree, Nat.lt_succ_of_le hdeg⟩
    refine ⟨j₀, ?_⟩
    intro h0
    have hq0 : (c j₀ : ℚ) = 0 := by exact_mod_cast h0
    rw [hc_eq j₀] at hq0
    have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos)
    have hlead0 : p.coeff p.natDegree = 0 := (mul_eq_zero.mp hq0).resolve_left hD0
    exact (Polynomial.leadingCoeff_ne_zero.mpr hp_ne) hlead0
  refine ⟨c, hc_nz, fun haeval => ?_⟩
  have haeval_sum : Polynomial.aeval α p =
      (Finset.range (M + 1)).sum (fun k => (p.coeff k : ℝ) * α ^ k) := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    apply Finset.sum_congr rfl
    intro k _
    rw [Algebra.smul_def]
    rfl
  rw [haeval_sum, sum_range_succ_eq_finSum M] at haeval
  unfold evalIntVec
  have hscale : finSum (fun j : Fin (M + 1) => (c j : ℝ) * α ^ j.val) =
      (D : ℝ) * finSum (fun j : Fin (M + 1) => (p.coeff j.val : ℝ) * α ^ j.val) := by
    rw [← finSum_mul_left]
    apply finSum_congr
    intro j
    have hcj_r : (c j : ℝ) = (D : ℝ) * (p.coeff j.val : ℝ) := by
      exact_mod_cast hc_eq j
    rw [hcj_r, mul_assoc]
  rw [hscale, haeval, mul_zero]

/-- **Main Bridge Theorem (Lemma A — Persistent Exterior Flux Implies Classical Transcendence)**:
Suppose `α : ℝ` admits, for every operator degree `M ≥ 1`, a shared-denominator horizon sequence
`w : ℕ → HorizonVec M` satisfying:
1. `IsCompactHorizonApprox M α w` (`max_j |w_{B,j} - w_{B,0} α^j| → 0`), and
2. `HasPersistentFlux M w` (`Ω_M(w_{B_0}, ..., w_{B_M}) ≠ 0` infinitely often).

Then `α` is **classically transcendental over `ℚ`** (`Transcendental ℚ α` in Mathlib, i.e., `α`
is not a root of any non-zero rational polynomial `p ∈ Polynomial ℚ`)! -/
theorem transcendental_of_persistent_exteriorFlux (α : ℝ)
    (hw : ∀ M : ℕ, 1 ≤ M → ∃ w : ℕ → HorizonVec M,
      IsCompactHorizonApprox M α w ∧ HasPersistentFlux M w) :
    Transcendental ℚ α := by
  unfold Transcendental IsAlgebraic
  rintro ⟨p, hp_ne, haeval⟩
  let M : ℕ := max 1 p.natDegree
  have hM1 : 1 ≤ M := le_max_left 1 p.natDegree
  have hdeg : p.natDegree ≤ M := le_max_right 1 p.natDegree
  obtain ⟨w, hcomp, hflux⟩ := hw M hM1
  obtain ⟨c, hc_nz, hroot_imp⟩ := exists_intVec_of_rat_polynomial p hp_ne hdeg α
  exact evalIntVec_ne_zero_of_persistentFlux hcomp hflux c hc_nz (hroot_imp haeval)

end Bridge

end ConstructiveContinuum
