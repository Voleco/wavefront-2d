/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Horizon.BernoulliFaulhaber
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bernoulli--Cayley Curvature Moment Lock (`BernoulliCayleyLock`)

File path: `ConstructiveContinuum/Horizon/BernoulliCayleyLock.lean`

This module proves the **Pure-Octave Bernoulli--Cayley Moment Lock Theorem** strictly within
computable rational arithmetic (zero `Real`, zero `noncomputable`), completely decoupled from
specific binomial wavepacket formulas:

1. **Master Bernoulli--Cayley Defect Identity (`cayley_bernoulli_master_defect`)**:
   For *any* symmetric kernel `W` on `[lo, hi]` with `totalMass W lo hi = 0` and *every* `r : ℕ`,
   `∑_{k=lo}^{hi-1} ((k + 1)^r - k^r) S_{k+1} - ∑_{x=lo}^{hi} D_x (B_r(x + 1) - x^r)`
   `  = - ∑_{x=lo}^{hi} ∑_{w=lo}^{hi} W(x, w) Φ_r(x, w)`.
2. **General Moment-Lock Theorem (`cayley_bernoulli_moment_lock`)**:
   Whenever `W` annihilates bivariate monomials `x^a w^b` of total degree `a + b ≤ R`, the defect
   vanishes identically for all `0 ≤ r ≤ R` (recovering half-step conservation at `r = 1`).
3. **Antisymmetric Curl `+1` Moment Lift & `2 d₀ + 1` Wavepacket Theorem**:
   Proves that `stepAntisym` (`𝒯₋`) boosts bivariate moment cancellation from degree `D` to `D + 1`,
   and that pairing any two 1D wavepackets `(u, v)` with 1D vanishing moments up to `d₀` yields
   exact Bernoulli--Cayley moment locking across the full doubled range `0 ≤ r ≤ 2 d₀ + 1`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Horizon

open Valuation

/-! ### 1. Master Bernoulli--Cayley Defect Identity & General Moment Lock -/

/-- Bivariate monomial moment predicate: `W` annihilates all `x^a w^b` with `a + b ≤ R`
over `[lo, hi] × [lo, hi]`. -/
def VanishesBivarMoments (W : Kernel2D) (lo hi R : ℕ) : Prop :=
  ∀ a b : ℕ, a + b ≤ R →
    intervalSum
      (fun x => intervalSum (fun w => (W x w : ℚ) * (x : ℚ) ^ a * (w : ℚ) ^ b) lo (hi + 1))
      lo (hi + 1) = 0

/-- 1D polynomial moment predicate: `u` annihilates `x^a` for all `0 ≤ a ≤ d₀` over `[lo, hi]`. -/
def Vanishes1DMoments (u : ℕ → ℤ) (lo hi d₀ : ℕ) : Prop :=
  ∀ a : ℕ, a ≤ d₀ →
    intIntervalSum (fun x => u x * (x : ℤ) ^ a) lo (hi + 1) = 0

/-- Off-diagonal cut-flux power sum:
`∑_{n=lo+1}^{hi} E_cut(n) n^r = `
`∑_{x=lo}^{hi} D_x B_r(x + 1) - ∑_{x,w=lo}^{hi} W(x, w) Φ_r(x, w)`. -/
theorem sum_cutFlux_mul_pow_eq {W : Kernel2D} {lo hi : ℕ}
    (hSym : IsSymmetric W) (hlo : lo ≤ hi) (r : ℕ) :
    intervalSum (fun n => cutFlux W lo hi n * (n : ℚ) ^ r) (lo + 1) (hi + 1) =
      intervalSum
          (fun x => (diagCharge W x : ℚ) * bernoulliPolyEval r ((x : ℚ) + 1)) lo (hi + 1) -
        intervalSum
          (fun x =>
            intervalSum (fun w => (W x w : ℚ) * bernoulliDiffQuot r (x : ℚ) (w : ℚ)) lo (hi + 1))
          lo (hi + 1) := by
  let G : ℕ → ℕ → ℚ := fun x w => (-2 * (W x w : ℚ)) / (((x - w : ℕ) : ℚ))
  have hfub := intervalSum_cut_fubini hlo G (fun n => (n : ℚ) ^ r)
  have hlhs :
      intervalSum
          (fun n =>
            (n : ℚ) ^ r * intervalSum (fun w => intervalSum (fun x => G x w) n (hi + 1)) lo n)
          (lo + 1) (hi + 1) =
        intervalSum (fun n => cutFlux W lo hi n * (n : ℚ) ^ r) (lo + 1) (hi + 1) := by
    apply intervalSum_congr_local
    intro n hn1 hn2
    have hcond : lo < n ∧ n ≤ hi := by omega
    simp only [cutFlux, hcond, and_self, ↓reduceIte, G]
    ring
  let F : ℕ → ℕ → ℚ := fun x w => (W x w : ℚ) * bernoulliDiffQuot r (x : ℚ) (w : ℚ)
  have hrhs :
      intervalSum
          (fun x =>
            intervalSum
              (fun w => G x w * intervalSum (fun n => (n : ℚ) ^ r) (w + 1) (x + 1)) lo x)
          lo (hi + 1) =
        -2 * intervalSum (fun x => intervalSum (fun w => F x w) lo x) lo (hi + 1) := by
    rw [← intervalSum_mul_const]
    apply intervalSum_congr_local
    intro x _ _
    rw [← intervalSum_mul_const]
    apply intervalSum_congr_local
    intro w _ hwx
    rw [intervalSum_pow_cut_eq_mul_bernoulliDiffQuot (le_of_lt hwx) r]
    have hcast_sub : (((x - w : ℕ) : ℚ)) = (x : ℚ) - (w : ℚ) := by
      have hadd : (w : ℚ) + (((x - w : ℕ) : ℚ)) = (x : ℚ) := by
        exact_mod_cast Nat.add_sub_of_le (le_of_lt hwx)
      linarith
    have hsub0 : (x : ℚ) - (w : ℚ) ≠ 0 := by
      rw [← hcast_sub]
      exact Nat.cast_ne_zero.mpr (by omega)
    dsimp [G, F]
    rw [hcast_sub]
    field_simp [hsub0]
  have hFSym : ∀ x w, F x w = F w x := by
    intro x w
    dsimp [F]
    rw [hSym x w, bernoulliDiffQuot_symm r (x : ℚ) (w : ℚ)]
  have hsq := intervalSum_sq_symm (by omega : lo ≤ hi + 1) hFSym
  have hdiag :
      intervalSum (fun x => F x x) lo (hi + 1) =
        intervalSum
          (fun x => (diagCharge W x : ℚ) * bernoulliPolyEval r ((x : ℚ) + 1)) lo (hi + 1) := by
    apply intervalSum_congr_local
    intro x _ _
    dsimp [F, diagCharge]
    rw [bernoulliDiffQuot_diag r (x : ℚ)]
  rw [hlhs, hrhs] at hfub
  linarith [hfub, hsq, hdiag]

/-- **Master Bernoulli--Cayley Defect Identity**:
For every symmetric kernel `W` on `[lo, hi]` (`lo ≤ hi`) with `totalMass W lo hi = 0` and every
exponent `r : ℕ`,
`∑_{k=lo}^{hi-1} ((k + 1)^r - k^r) S_{k+1} - ∑_{x=lo}^{hi} D_x (B_r(x + 1) - x^r)`
`  = - ∑_{x=lo}^{hi} ∑_{w=lo}^{hi} W(x, w) Φ_r(x, w)`. -/
theorem cayley_bernoulli_master_defect {W : Kernel2D} {lo hi : ℕ}
    (hSym : IsSymmetric W) (hlo : lo ≤ hi) (hMass : totalMass W lo hi = 0) (r : ℕ) :
    intervalSum
        (fun k =>
          ((((k + 1 : ℕ) : ℚ) ^ r - (k : ℚ) ^ r) * cayleyShiftS W lo hi (k + 1))) lo hi -
      intervalSum
        (fun x =>
          (diagCharge W x : ℚ) * (bernoulliPolyEval r ((x : ℚ) + 1) - (x : ℚ) ^ r))
        lo (hi + 1) =
      -intervalSum
        (fun x =>
          intervalSum (fun w => (W x w : ℚ) * bernoulliDiffQuot r (x : ℚ) (w : ℚ)) lo (hi + 1))
        lo (hi + 1) := by
  have hab := cayleyShift_summation_by_parts hSym hlo hMass (fun n => (n : ℚ) ^ r)
  have hcut := sum_cutFlux_mul_pow_eq hSym hlo r
  have hlhs_comm :
      intervalSum
          (fun k => cayleyShiftS W lo hi (k + 1) * ((((k + 1 : ℕ) : ℚ) ^ r - (k : ℚ) ^ r)))
          lo hi =
        intervalSum
          (fun k =>
            ((((k + 1 : ℕ) : ℚ) ^ r - (k : ℚ) ^ r) * cayleyShiftS W lo hi (k + 1))) lo hi := by
    apply intervalSum_congr_local
    intro k _ _; ring
  have hdiag_split :
      intervalSum
          (fun x => (diagCharge W x : ℚ) * bernoulliPolyEval r ((x : ℚ) + 1)) lo (hi + 1) -
        intervalSum (fun x => (diagCharge W x : ℚ) * (x : ℚ) ^ r) lo (hi + 1) =
        intervalSum
          (fun x =>
            (diagCharge W x : ℚ) * (bernoulliPolyEval r ((x : ℚ) + 1) - (x : ℚ) ^ r))
          lo (hi + 1) := by
    rw [← intervalSum_sub_eq]
    apply intervalSum_congr_local
    intro x _ _; ring
  rw [hlhs_comm] at hab
  linarith [hab, hcut, hdiag_split]

/-- Zero-mass extraction from zeroth bivariate moment vanishing (`0 + 0 ≤ R`). -/
theorem totalMass_eq_zero_of_vanishesBivarMoments {W : Kernel2D} {lo hi R : ℕ}
    (hMom : VanishesBivarMoments W lo hi R) :
    totalMass W lo hi = 0 := by
  have h00 := hMom 0 0 (Nat.zero_le R)
  have hsimp :
      intervalSum (fun x => intervalSum (fun w => (W x w : ℚ)) lo (hi + 1)) lo (hi + 1) = 0 := by
    rw [← h00]
    apply intervalSum_congr_local
    intro x _ _
    apply intervalSum_congr_local
    intro w _ _
    simp
  have hcast :
      ((totalMass W lo hi : ℤ) : ℚ) =
        intervalSum (fun x => intervalSum (fun w => (W x w : ℚ)) lo (hi + 1)) lo (hi + 1) := by
    unfold totalMass
    rw [cast_intIntervalSum]
    apply intervalSum_congr_local
    intro x _ _
    exact cast_intIntervalSum (fun w => W x w) lo (hi + 1)
  rw [hsimp] at hcast
  exact_mod_cast hcast

/-- **General Bernoulli--Cayley Curvature Moment Lock Theorem**:
If `W` is symmetric on `[lo, hi]` and annihilates bivariate moments of total degree `≤ R`, then
for all `0 ≤ r ≤ R`,
`∑_{k=lo}^{hi-1} ((k + 1)^r - k^r) S_{k+1} = ∑_{x=lo}^{hi} D_x (B_r(x + 1) - x^r)`. -/
theorem cayley_bernoulli_moment_lock {W : Kernel2D} {lo hi R r : ℕ}
    (hSym : IsSymmetric W) (hlo : lo ≤ hi)
    (hMom : VanishesBivarMoments W lo hi R) (hr : r ≤ R) :
    intervalSum
        (fun k =>
          ((((k + 1 : ℕ) : ℚ) ^ r - (k : ℚ) ^ r) * cayleyShiftS W lo hi (k + 1))) lo hi =
      intervalSum
        (fun x =>
          (diagCharge W x : ℚ) * (bernoulliPolyEval r ((x : ℚ) + 1) - (x : ℚ) ^ r))
        lo (hi + 1) := by
  have hMass := totalMass_eq_zero_of_vanishesBivarMoments hMom
  have hdef := cayley_bernoulli_master_defect hSym hlo hMass r
  have hphi0 :
      intervalSum
        (fun x =>
          intervalSum (fun w => (W x w : ℚ) * bernoulliDiffQuot r (x : ℚ) (w : ℚ)) lo (hi + 1))
        lo (hi + 1) = 0 :=
    doubleSum_bernoulliDiffQuot_eq_zero fun a b hab => hMom a b (le_trans hab hr)
  linarith [hdef, hphi0]

/-- `r = 1` specialization of `cayley_bernoulli_moment_lock`, recovering half-step conservation
`∑_{k=lo}^{hi-1} S_{k+1} = (1 / 2) A(W)`. -/
theorem cayley_bernoulli_lock_one_eq_half_charge {W : Kernel2D} {lo hi R : ℕ}
    (hSym : IsSymmetric W) (hlo : lo ≤ hi)
    (hMom : VanishesBivarMoments W lo hi R) (hR : 1 ≤ R) :
    intervalSum (fun k => cayleyShiftS W lo hi (k + 1)) lo hi =
      (1 / 2 : ℚ) * (gammaCharge W lo hi : ℚ) := by
  have hlock := cayley_bernoulli_moment_lock hSym hlo hMom hR
  have hlhs :
      intervalSum
          (fun k =>
            ((((k + 1 : ℕ) : ℚ) ^ 1 - (k : ℚ) ^ 1) * cayleyShiftS W lo hi (k + 1))) lo hi =
        intervalSum (fun k => cayleyShiftS W lo hi (k + 1)) lo hi := by
    apply intervalSum_congr_local
    intro k _ _
    push_cast; ring
  have hrhs :
      intervalSum
          (fun x =>
            (diagCharge W x : ℚ) * (bernoulliPolyEval 1 ((x : ℚ) + 1) - (x : ℚ) ^ 1))
          lo (hi + 1) =
        (1 / 2 : ℚ) * (gammaCharge W lo hi : ℚ) := by
    unfold gammaCharge
    rw [cast_intIntervalSum, ← intervalSum_mul_const]
    apply intervalSum_congr_local
    intro x _ _
    rw [pow_one, bernoulliPolyEval_one_shift_sub (x : ℚ)]
    ring
  linarith [hlock, hlhs, hrhs]

/-! ### 2. Antisymmetric Curl `+1` Moment Lift & `2 d₀ + 1` Wavepacket Specialization -/

private theorem intervalSum_peel_hi_rat {lo hi : ℕ} {f : ℕ → ℚ}
    (hf : ∀ u, (u < lo ∨ hi < u) → f u = 0) :
    intervalSum f lo (hi + 2) = intervalSum f lo (hi + 1) := by
  by_cases h : lo ≤ hi + 1
  · rw [intervalSum_succ_right h, hf (hi + 1) (Or.inr (by omega)), add_zero]
  · rw [intervalSum_eq_zero_of_le (by omega), intervalSum_eq_zero_of_le (by omega)]

private theorem intervalSum_shift_pred_rat {lo hi : ℕ} {f : ℕ → ℚ} (g : ℕ → ℚ)
    (hf : ∀ u, (u < lo ∨ hi < u) → f u = 0) :
    intervalSum (fun x => g x * (if 0 < x then f (x - 1) else 0)) lo (hi + 2) =
      intervalSum (fun u => g (u + 1) * f u) lo (hi + 1) := by
  by_cases h : lo < hi + 2
  · rw [intervalSum_succ_left h]
    have hhead : g lo * (if 0 < lo then f (lo - 1) else 0) = 0 := by
      split
      · next hpos => rw [hf (lo - 1) (Or.inl (by omega)), mul_zero]
      · rw [mul_zero]
    rw [hhead, zero_add, ← intervalSum_shift_one]
    apply intervalSum_congr_local
    intro u _ _
    have hpos : 0 < u + 1 := by omega
    have hsub : u + 1 - 1 = u := by omega
    simp only [hpos, ↓reduceIte, hsub]
  · rw [intervalSum_eq_zero_of_le (by omega), intervalSum_eq_zero_of_le (by omega)]

/-- Master bivariate summation by parts for `stepAntisym K`:
`∑_{x,w=lo}^{hi+1} (𝒯₋ K)(x, w) g(x) h(w) =`
`∑_{u,v=lo}^{hi} K(u, v) ((g(u + 1) - g(u)) h(v) - g(u) (h(v + 1) - h(v)))`. -/
theorem bivariateSum_stepAntisym {K : Kernel2D} {lo hi : ℕ}
    (hSupp : SupportedOn K lo hi) (g h : ℕ → ℚ) :
    intervalSum
        (fun x =>
          intervalSum (fun w => (stepAntisym K x w : ℚ) * g x * h w) lo (hi + 2))
        lo (hi + 2) =
      intervalSum
        (fun u =>
          intervalSum
            (fun v =>
              (K u v : ℚ) * ((g (u + 1) - g u) * h v - g u * (h (v + 1) - h v)))
            lo (hi + 1))
        lo (hi + 1) := by
  let Rh : ℕ → ℚ := fun u => intervalSum (fun v => (K u v : ℚ) * h v) lo (hi + 1)
  let Rg : ℕ → ℚ := fun v => intervalSum (fun u => (K u v : ℚ) * g u) lo (hi + 1)
  have hRh_out : ∀ u, (u < lo ∨ hi < u) → Rh u = 0 := by
    intro u hu
    apply intervalSum_eq_zero
    intro v _ _
    have hK0 : K u v = 0 := by
      rcases hu with hulo | huhi
      · exact hSupp u v (Or.inl hulo)
      · exact hSupp u v (Or.inr (Or.inl huhi))
    simp [hK0]
  have hRg_out : ∀ v, (v < lo ∨ hi < v) → Rg v = 0 := by
    intro v hv
    apply intervalSum_eq_zero
    intro u _ _
    have hK0 : K u v = 0 := by
      rcases hv with hvlo | hvhi
      · exact hSupp u v (Or.inr (Or.inr (Or.inl hvlo)))
      · exact hSupp u v (Or.inr (Or.inr (Or.inr hvhi)))
    simp [hK0]
  have hsplit :
      intervalSum
          (fun x =>
            intervalSum (fun w => (stepAntisym K x w : ℚ) * g x * h w) lo (hi + 2))
          lo (hi + 2) =
        intervalSum
          (fun x =>
            g x * (if 0 < x then Rh (x - 1) else 0))
          lo (hi + 2) -
        intervalSum
          (fun w =>
            h w * (if 0 < w then Rg (w - 1) else 0))
          lo (hi + 2) := by
    have h1 :
        intervalSum
            (fun x =>
              intervalSum (fun w => (stepAntisym K x w : ℚ) * g x * h w) lo (hi + 2))
            lo (hi + 2) =
          intervalSum
            (fun x =>
              intervalSum
                (fun w => ((if 0 < x then K (x - 1) w else 0) : ℤ) * g x * h w) lo (hi + 2))
            lo (hi + 2) -
          intervalSum
            (fun x =>
              intervalSum
                (fun w => ((if 0 < w then K x (w - 1) else 0) : ℤ) * g x * h w) lo (hi + 2))
            lo (hi + 2) := by
      rw [← intervalSum_sub_eq]
      apply intervalSum_congr_local
      intro x _ _
      rw [← intervalSum_sub_eq]
      apply intervalSum_congr_local
      intro w _ _
      unfold stepAntisym
      push_cast
      ring
    have hp1 :
        intervalSum
            (fun x =>
              intervalSum
                (fun w => ((if 0 < x then K (x - 1) w else 0) : ℤ) * g x * h w) lo (hi + 2))
            lo (hi + 2) =
          intervalSum (fun x => g x * (if 0 < x then Rh (x - 1) else 0)) lo (hi + 2) := by
      apply intervalSum_congr_local
      intro x _ _
      by_cases hx : 0 < x
      · simp only [hx, ↓reduceIte]
        have hpull :
            intervalSum (fun w => (K (x - 1) w : ℚ) * g x * h w) lo (hi + 2) =
              g x * intervalSum (fun w => (K (x - 1) w : ℚ) * h w) lo (hi + 2) := by
          rw [← intervalSum_mul_const]
          apply intervalSum_congr_local
          intro w _ _; ring
        rw [hpull, intervalSum_peel_hi_rat]
        intro w hw
        have hK0 : K (x - 1) w = 0 := by
          rcases hw with hwlo | hwhi
          · exact hSupp (x - 1) w (Or.inr (Or.inr (Or.inl hwlo)))
          · exact hSupp (x - 1) w (Or.inr (Or.inr (Or.inr hwhi)))
        simp [hK0]
      · simp only [hx, ↓reduceIte, mul_zero]
        apply intervalSum_eq_zero
        intro _ _ _; simp
    have hp2 :
        intervalSum
            (fun x =>
              intervalSum
                (fun w => ((if 0 < w then K x (w - 1) else 0) : ℤ) * g x * h w) lo (hi + 2))
            lo (hi + 2) =
          intervalSum (fun w => h w * (if 0 < w then Rg (w - 1) else 0)) lo (hi + 2) := by
      rw [intervalSum_comm]
      apply intervalSum_congr_local
      intro w _ _
      by_cases hw : 0 < w
      · simp only [hw, ↓reduceIte]
        have hpull :
            intervalSum (fun x => (K x (w - 1) : ℚ) * g x * h w) lo (hi + 2) =
              h w * intervalSum (fun x => (K x (w - 1) : ℚ) * g x) lo (hi + 2) := by
          rw [← intervalSum_mul_const]
          apply intervalSum_congr_local
          intro x _ _; ring
        rw [hpull, intervalSum_peel_hi_rat]
        intro x hx
        have hK0 : K x (w - 1) = 0 := by
          rcases hx with hxlo | hxhi
          · exact hSupp x (w - 1) (Or.inl hxlo)
          · exact hSupp x (w - 1) (Or.inr (Or.inl hxhi))
        simp [hK0]
      · simp only [hw, ↓reduceIte, mul_zero]
        apply intervalSum_eq_zero
        intro _ _ _; simp
    rw [h1, hp1, hp2]
  rw [hsplit, intervalSum_shift_pred_rat g hRh_out, intervalSum_shift_pred_rat h hRg_out]
  have ht1 :
      intervalSum (fun u => g (u + 1) * Rh u) lo (hi + 1) =
        intervalSum
          (fun u => intervalSum (fun v => (K u v : ℚ) * (g (u + 1) * h v)) lo (hi + 1))
          lo (hi + 1) := by
    apply intervalSum_congr_local
    intro u _ _
    dsimp [Rh]
    rw [← intervalSum_mul_const]
    apply intervalSum_congr_local
    intro v _ _; ring
  have ht2 :
      intervalSum (fun v => h (v + 1) * Rg v) lo (hi + 1) =
        intervalSum
          (fun u => intervalSum (fun v => (K u v : ℚ) * (g u * h (v + 1))) lo (hi + 1))
          lo (hi + 1) := by
    have hpull :
        intervalSum (fun v => h (v + 1) * Rg v) lo (hi + 1) =
          intervalSum
            (fun v => intervalSum (fun u => (K u v : ℚ) * (g u * h (v + 1))) lo (hi + 1))
            lo (hi + 1) := by
      apply intervalSum_congr_local
      intro v _ _
      dsimp [Rg]
      rw [← intervalSum_mul_const]
      apply intervalSum_congr_local
      intro u _ _; ring
    rw [hpull, intervalSum_comm]
  rw [ht1, ht2, ← intervalSum_sub_eq]
  apply intervalSum_congr_local
  intro u _ _
  rw [← intervalSum_sub_eq]
  apply intervalSum_congr_local
  intro v _ _
  ring

/-- **`+1` Bivariate Moment Lift Theorem for `stepAntisym` (`𝒯₋`)**:
If `K` is supported on `[lo, hi]` and annihilates bivariate moments of total degree `≤ D` on
`[lo, hi]`, then `stepAntisym K` annihilates bivariate moments of total degree **`≤ D + 1`**
on `[lo, hi + 1]`. -/
theorem stepAntisym_moment_lift {K : Kernel2D} {lo hi D : ℕ}
    (hSupp : SupportedOn K lo hi)
    (hMom : VanishesBivarMoments K lo hi D) :
    VanishesBivarMoments (stepAntisym K) lo (hi + 1) (D + 1) := by
  intro a b hab
  rw [bivariateSum_stepAntisym hSupp (fun x => (x : ℚ) ^ a) (fun w => (w : ℚ) ^ b)]
  have hsplit :
      intervalSum
          (fun u =>
            intervalSum
              (fun v =>
                (K u v : ℚ) *
                  (((((u + 1 : ℕ) : ℚ) ^ a - (u : ℚ) ^ a) * (v : ℚ) ^ b) -
                    (u : ℚ) ^ a * ((((v + 1 : ℕ) : ℚ) ^ b - (v : ℚ) ^ b))))
              lo (hi + 1))
          lo (hi + 1) =
        intervalSum
          (fun u =>
            intervalSum
              (fun v => (K u v : ℚ) * (((u : ℚ) + 1) ^ a - (u : ℚ) ^ a) * (v : ℚ) ^ b)
              lo (hi + 1))
          lo (hi + 1) -
        intervalSum
          (fun u =>
            intervalSum
              (fun v => (K u v : ℚ) * (u : ℚ) ^ a * (((v : ℚ) + 1) ^ b - (v : ℚ) ^ b))
              lo (hi + 1))
          lo (hi + 1) := by
    rw [← intervalSum_sub_eq]
    apply intervalSum_congr_local
    intro u _ _
    rw [← intervalSum_sub_eq]
    apply intervalSum_congr_local
    intro v _ _
    have hu1 : (((u + 1 : ℕ) : ℚ)) = (u : ℚ) + 1 := by push_cast; ring
    have hv1 : (((v + 1 : ℕ) : ℚ)) = (v : ℚ) + 1 := by push_cast; ring
    rw [hu1, hv1]
    ring
  have hp1 :
      intervalSum
          (fun u =>
            intervalSum
              (fun v => (K u v : ℚ) * (((u : ℚ) + 1) ^ a - (u : ℚ) ^ a) * (v : ℚ) ^ b)
              lo (hi + 1))
          lo (hi + 1) = 0 := by
    have hexp :
        intervalSum
            (fun u =>
              intervalSum
                (fun v => (K u v : ℚ) * (((u : ℚ) + 1) ^ a - (u : ℚ) ^ a) * (v : ℚ) ^ b)
                lo (hi + 1))
            lo (hi + 1) =
          intervalSum
            (fun j =>
              (Nat.choose a j : ℚ) *
                intervalSum
                  (fun u => intervalSum (fun v => (K u v : ℚ) * (u : ℚ) ^ j * (v : ℚ) ^ b)
                    lo (hi + 1))
                  lo (hi + 1))
            0 a := by
      have h1 :
          intervalSum
              (fun u =>
                intervalSum
                  (fun v => (K u v : ℚ) * (((u : ℚ) + 1) ^ a - (u : ℚ) ^ a) * (v : ℚ) ^ b)
                  lo (hi + 1))
              lo (hi + 1) =
            intervalSum
              (fun u =>
                intervalSum
                  (fun j =>
                    intervalSum
                      (fun v =>
                        (Nat.choose a j : ℚ) * ((K u v : ℚ) * (u : ℚ) ^ j * (v : ℚ) ^ b))
                      lo (hi + 1))
                  0 a)
              lo (hi + 1) := by
        apply intervalSum_congr_local
        intro u _ _
        have hw :
            intervalSum
                (fun v => (K u v : ℚ) * (((u : ℚ) + 1) ^ a - (u : ℚ) ^ a) * (v : ℚ) ^ b)
                lo (hi + 1) =
              intervalSum
                (fun v =>
                  intervalSum
                    (fun j =>
                      (Nat.choose a j : ℚ) * ((K u v : ℚ) * (u : ℚ) ^ j * (v : ℚ) ^ b))
                    0 a)
                lo (hi + 1) := by
          apply intervalSum_congr_local
          intro v _ _
          rw [add_one_pow_sub_pow (u : ℚ) a]
          have hr :
              (K u v : ℚ) * intervalSum (fun j => (Nat.choose a j : ℚ) * (u : ℚ) ^ j) 0 a *
                  (v : ℚ) ^ b =
                ((K u v : ℚ) * (v : ℚ) ^ b) *
                  intervalSum (fun j => (Nat.choose a j : ℚ) * (u : ℚ) ^ j) 0 a := by ring
          rw [hr, ← intervalSum_mul_const]
          apply intervalSum_congr_local
          intro j _ _; ring
        rw [hw, intervalSum_comm]
      rw [h1, intervalSum_comm]
      apply intervalSum_congr_local
      intro j _ _
      rw [← intervalSum_mul_const]
      apply intervalSum_congr_local
      intro u _ _
      rw [← intervalSum_mul_const]
    rw [hexp]
    apply intervalSum_eq_zero
    intro j _ hj
    rw [hMom j b (by omega), mul_zero]
  have hp2 :
      intervalSum
          (fun u =>
            intervalSum
              (fun v => (K u v : ℚ) * (u : ℚ) ^ a * (((v : ℚ) + 1) ^ b - (v : ℚ) ^ b))
              lo (hi + 1))
          lo (hi + 1) = 0 := by
    have hexp :
        intervalSum
            (fun u =>
              intervalSum
                (fun v => (K u v : ℚ) * (u : ℚ) ^ a * (((v : ℚ) + 1) ^ b - (v : ℚ) ^ b))
                lo (hi + 1))
            lo (hi + 1) =
          intervalSum
            (fun j =>
              (Nat.choose b j : ℚ) *
                intervalSum
                  (fun u => intervalSum (fun v => (K u v : ℚ) * (u : ℚ) ^ a * (v : ℚ) ^ j)
                    lo (hi + 1))
                  lo (hi + 1))
            0 b := by
      have h1 :
          intervalSum
              (fun u =>
                intervalSum
                  (fun v => (K u v : ℚ) * (u : ℚ) ^ a * (((v : ℚ) + 1) ^ b - (v : ℚ) ^ b))
                  lo (hi + 1))
              lo (hi + 1) =
            intervalSum
              (fun u =>
                intervalSum
                  (fun j =>
                    intervalSum
                      (fun v =>
                        (Nat.choose b j : ℚ) * ((K u v : ℚ) * (u : ℚ) ^ a * (v : ℚ) ^ j))
                      lo (hi + 1))
                  0 b)
              lo (hi + 1) := by
        apply intervalSum_congr_local
        intro u _ _
        have hw :
            intervalSum
                (fun v => (K u v : ℚ) * (u : ℚ) ^ a * (((v : ℚ) + 1) ^ b - (v : ℚ) ^ b))
                lo (hi + 1) =
              intervalSum
                (fun v =>
                  intervalSum
                    (fun j =>
                      (Nat.choose b j : ℚ) * ((K u v : ℚ) * (u : ℚ) ^ a * (v : ℚ) ^ j))
                    0 b)
                lo (hi + 1) := by
          apply intervalSum_congr_local
          intro v _ _
          rw [add_one_pow_sub_pow (v : ℚ) b, ← intervalSum_mul_const]
          apply intervalSum_congr_local
          intro j _ _; ring
        rw [hw, intervalSum_comm]
      rw [h1, intervalSum_comm]
      apply intervalSum_congr_local
      intro j _ _
      rw [← intervalSum_mul_const]
      apply intervalSum_congr_local
      intro u _ _
      rw [← intervalSum_mul_const]
    rw [hexp]
    apply intervalSum_eq_zero
    intro j _ hj
    rw [hMom a j (by omega), mul_zero]
  rw [hsplit, hp1, hp2, sub_zero]

/-- Support confinement of `anticommKernel u v` from 1D supports of `u` and `v`. -/
theorem supportedOn_anticommKernel {u v : ℕ → ℤ} {lo hi : ℕ}
    (hSuppU : ∀ x, (x < lo ∨ hi < x) → u x = 0)
    (hSuppV : ∀ w, (w < lo ∨ hi < w) → v w = 0) :
    SupportedOn (anticommKernel u v) lo hi := by
  intro x w hout
  unfold anticommKernel
  rcases hout with hxlo | hxhi | hwlo | hwhi
  · rw [hSuppU x (Or.inl hxlo), hSuppV x (Or.inl hxlo)]; ring
  · rw [hSuppU x (Or.inr hxhi), hSuppV x (Or.inr hxhi)]; ring
  · rw [hSuppU w (Or.inl hwlo), hSuppV w (Or.inl hwlo)]; ring
  · rw [hSuppU w (Or.inr hwhi), hSuppV w (Or.inr hwhi)]; ring

/-- **Pigeonhole Degree Doubling for Bivectors**:
If 1D wavepackets `u` and `v` each annihilate 1D moments up to degree `d₀` on `[lo, hi]`, then
their bivector `anticommKernel u v` annihilates all bivariate moments up to degree **`2 d₀`**
(since `a + b ≤ 2 d₀` forces `a ≤ d₀` or `b ≤ d₀`). -/
theorem vanishesBivarMoments_anticommKernel {u v : ℕ → ℤ} {lo hi d₀ : ℕ}
    (hu : Vanishes1DMoments u lo hi d₀) (hv : Vanishes1DMoments v lo hi d₀) :
    VanishesBivarMoments (anticommKernel u v) lo hi (2 * d₀) := by
  have hu_q : ∀ c : ℕ, c ≤ d₀ →
      intervalSum (fun x => (u x : ℚ) * (x : ℚ) ^ c) lo (hi + 1) = 0 := by
    intro c hc
    have hcast := cast_intIntervalSum (fun x => u x * (x : ℤ) ^ c) lo (hi + 1)
    rw [hu c hc, Int.cast_zero] at hcast
    rw [hcast]
    apply intervalSum_congr_local
    intro x _ _
    push_cast; rfl
  have hv_q : ∀ c : ℕ, c ≤ d₀ →
      intervalSum (fun x => (v x : ℚ) * (x : ℚ) ^ c) lo (hi + 1) = 0 := by
    intro c hc
    have hcast := cast_intIntervalSum (fun x => v x * (x : ℤ) ^ c) lo (hi + 1)
    rw [hv c hc, Int.cast_zero] at hcast
    rw [hcast]
    apply intervalSum_congr_local
    intro x _ _
    push_cast; rfl
  have hfact : ∀ (f g : ℕ → ℤ) (a b : ℕ),
      intervalSum
          (fun x => intervalSum (fun w => ((f x * g w : ℤ) : ℚ) * (x : ℚ) ^ a * (w : ℚ) ^ b)
            lo (hi + 1))
          lo (hi + 1) =
        intervalSum (fun x => (f x : ℚ) * (x : ℚ) ^ a) lo (hi + 1) *
          intervalSum (fun w => (g w : ℚ) * (w : ℚ) ^ b) lo (hi + 1) := by
    intro f g a b
    have h1 :
        intervalSum
            (fun x => intervalSum (fun w => ((f x * g w : ℤ) : ℚ) * (x : ℚ) ^ a * (w : ℚ) ^ b)
              lo (hi + 1))
            lo (hi + 1) =
          intervalSum
            (fun x =>
              ((f x : ℚ) * (x : ℚ) ^ a) *
                intervalSum (fun w => (g w : ℚ) * (w : ℚ) ^ b) lo (hi + 1))
            lo (hi + 1) := by
      apply intervalSum_congr_local
      intro x _ _
      rw [← intervalSum_mul_const]
      apply intervalSum_congr_local
      intro w _ _
      push_cast; ring
    rw [h1, mul_comm, ← intervalSum_mul_const]
    apply intervalSum_congr_local
    intro x _ _; ring
  intro a b hab
  have hdiff :
      intervalSum
          (fun x =>
            intervalSum (fun w => (anticommKernel u v x w : ℚ) * (x : ℚ) ^ a * (w : ℚ) ^ b)
              lo (hi + 1))
          lo (hi + 1) =
        intervalSum (fun x => (u x : ℚ) * (x : ℚ) ^ a) lo (hi + 1) *
            intervalSum (fun w => (v w : ℚ) * (w : ℚ) ^ b) lo (hi + 1) -
          intervalSum (fun x => (u x : ℚ) * (x : ℚ) ^ b) lo (hi + 1) *
            intervalSum (fun w => (v w : ℚ) * (w : ℚ) ^ a) lo (hi + 1) := by
    rw [← hfact u v a b, ← hfact u v b a]
    have hswap :
        intervalSum
            (fun x => intervalSum (fun w => ((u x * v w : ℤ) : ℚ) * (x : ℚ) ^ b * (w : ℚ) ^ a)
              lo (hi + 1))
            lo (hi + 1) =
          intervalSum
            (fun x => intervalSum (fun w => ((u w * v x : ℤ) : ℚ) * (x : ℚ) ^ a * (w : ℚ) ^ b)
              lo (hi + 1))
            lo (hi + 1) := by
      rw [intervalSum_comm]
      apply intervalSum_congr_local
      intro x _ _
      apply intervalSum_congr_local
      intro w _ _
      push_cast; ring
    rw [hswap, ← intervalSum_sub_eq]
    apply intervalSum_congr_local
    intro x _ _
    rw [← intervalSum_sub_eq]
    apply intervalSum_congr_local
    intro w _ _
    unfold anticommKernel
    push_cast; ring
  rw [hdiff]
  by_cases ha : a ≤ d₀
  · rw [hu_q a ha, hv_q a ha]
    ring
  · have hb : b ≤ d₀ := by omega
    rw [hv_q b hb, hu_q b hb]
    ring

/-- **`2 d₀ + 1` Bernoulli--Cayley Moment Lock for Single-Step Antisymmetric Wavepackets**:
For any 1D wavepackets `u, v` supported on `[lo, hi]` with vanishing 1D moments up to degree `d₀`,
the evolved state `W = stepAntisym (anticommKernel u v)` on `[lo, hi + 1]` satisfies exact
Bernoulli--Cayley moment locking for **all `0 ≤ r ≤ 2 d₀ + 1`**. -/
theorem cayley_bernoulli_moment_lock_anticomm {u v : ℕ → ℤ} {lo hi d₀ r : ℕ}
    (hlo : lo ≤ hi + 1)
    (hSuppU : ∀ x, (x < lo ∨ hi < x) → u x = 0)
    (hSuppV : ∀ w, (w < lo ∨ hi < w) → v w = 0)
    (hu : Vanishes1DMoments u lo hi d₀) (hv : Vanishes1DMoments v lo hi d₀)
    (hr : r ≤ 2 * d₀ + 1) :
    let W := stepAntisym (anticommKernel u v)
    intervalSum
        (fun k =>
          ((((k + 1 : ℕ) : ℚ) ^ r - (k : ℚ) ^ r) * cayleyShiftS W lo (hi + 1) (k + 1)))
        lo (hi + 1) =
      intervalSum
        (fun x =>
          (diagCharge W x : ℚ) * (bernoulliPolyEval r ((x : ℚ) + 1) - (x : ℚ) ^ r))
        lo (hi + 2) := by
  have hSym := isSymmetric_stepAntisym (isSkewSymmetric_anticommKernel u v)
  have hSuppK := supportedOn_anticommKernel hSuppU hSuppV
  have hMomK := vanishesBivarMoments_anticommKernel hu hv
  have hMomW := stepAntisym_moment_lift hSuppK hMomK
  exact cayley_bernoulli_moment_lock hSym hlo hMomW hr

end Horizon

end ConstructiveContinuum
