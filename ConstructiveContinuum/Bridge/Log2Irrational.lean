/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Horizon.Log2Wavefront
public import ConstructiveContinuum.Bridge.RealTranscendenceBridge
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.BigOperators.Field

/-!
# Exterior-Flux Proof of `Irrational (Real.log 2)` (`Log2Irrational`)

File path: `ConstructiveContinuum/Bridge/Log2Irrational.lean`

This file completes our first live irrationality/transcendence exercise by feeding
`Horizon.log2Wavefront` into `Bridge.irrational_of_persistent_flux_one`:
1. **Universal Non-Zero Decay Flux Pump (`hasPersistentFlux_one_of_nonzero_decay`)**:
   Any degree-`1` integer wavefront `w_B = (q_B, p_B)` with `q_B ≥ 1`, `p_B - q_B α ≠ 0`
   for `B ≥ 1`, and `|p_B - q_B α| → 0` automatically sustains `HasPersistentFlux 1 w`!
2. **Measure-Free Rodrigues Antiderivative & MVT Bound**: Using exact polynomial derivatives
   and the Mean Value Theorem (`exists_hasDerivAt_eq_slope`) without touching `MeasureTheory`,
   we prove `0 < A_B * Real.log 2 - B_B < (1 / 5)^B` for every `B ≥ 1`.
3. **Sub-Exponential Denominator Victory**: Combining `lcmUpTo B ≤ 4^B * B^(√B)` with `(1 / 5)^B`
   establishes `IsCompactHorizonApprox 1 (Real.log 2) log2Wavefront` and concludes
   **`irrational_log_two : Irrational (Real.log 2)`**!
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Bridge

open Horizon Valuation Polynomial

/-! ### 0. Module-Safe `HasDerivAt` Helpers via Polynomials -/

/-- Exact derivative of `x ↦ 1 + x` via `Polynomial.hasDerivAt`, avoiding `NormedSpace`
vs `Semiring.toModule` instance mismatches on opaque `Real` instances. -/
private theorem hasDerivAt_one_add (t : ℝ) :
    HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
  let P : ℝ[X] := 1 + X
  have hf : (fun x : ℝ => 1 + x) = fun x => P.eval x := by
    funext x
    simp [P]
  have hd : (Polynomial.derivative P).eval t = 1 := by
    dsimp only [P]
    rw [derivative_add, derivative_one, derivative_X, zero_add, eval_one]
  rw [hf, ← hd]
  exact P.hasDerivAt t

/-- Exact derivative of `x ↦ (1 + x) ^ m` via `Polynomial.hasDerivAt`. -/
private theorem hasDerivAt_one_add_pow (m : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (1 + x) ^ m) ((m : ℝ) * (1 + t) ^ (m - 1)) t := by
  let P : ℝ[X] := (1 + X) ^ m
  have hf : (fun x : ℝ => (1 + x) ^ m) = fun x => P.eval x := by
    funext x
    simp [P]
  have hd : (Polynomial.derivative P).eval t = (m : ℝ) * (1 + t) ^ (m - 1) := by
    dsimp only [P]
    rw [Polynomial.derivative_pow, derivative_add, derivative_one, derivative_X,
        zero_add, mul_one, eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X]
  rw [hf, ← hd]
  exact P.hasDerivAt t

/-- Pointwise `HasDerivAt` for `Finset.range` sums, avoiding `Pi` sum function mismatch. -/
private theorem hasDerivAt_sum_range (n : ℕ) (F : ℕ → ℝ → ℝ) (F' : ℕ → ℝ) (t : ℝ)
    (hF : ∀ k < n, HasDerivAt (F k) (F' k) t) :
    HasDerivAt (fun x => (Finset.range n).sum (fun k => F k x))
      ((Finset.range n).sum F') t := by
  induction n with
  | zero =>
    have hf : (fun x : ℝ => (Finset.range 0).sum (fun k => F k x)) =
        fun x => (0 : ℝ[X]).eval x := by
      funext x
      simp
    have hd : (Polynomial.derivative (0 : ℝ[X])).eval t = (Finset.range 0).sum F' := by
      simp
    rw [hf, ← hd]
    exact (0 : ℝ[X]).hasDerivAt t
  | succ m ih =>
    have hf : (fun x : ℝ => (Finset.range (m + 1)).sum (fun k => F k x)) =
        fun x => (Finset.range m).sum (fun k => F k x) + F m x := by
      funext x
      exact Finset.sum_range_succ (fun k => F k x) m
    rw [hf, Finset.sum_range_succ]
    exact (ih fun k hk => hF k (by omega)).add (hF m (by omega))

/-- Polynomial evaluation distributes over `Finset.range` sums. -/
private theorem eval_sum_range (n : ℕ) (f : ℕ → ℝ[X]) (t : ℝ) :
    ((Finset.range n).sum f).eval t = (Finset.range n).sum (fun k => (f k).eval t) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Polynomial.eval_add, ih, Finset.sum_range_succ]

/-! ### 1. Universal Flux Pump: Non-Zero Shrinking Remainder Forces `Ω_1 ≠ 0` -/

/-- **Universal Degree-`1` Flux Pump** (directly reusable for Euler's constant `γ`):
If `w : ℕ → HorizonVec 1` has positive denominators `1 ≤ w B 0`, shrinking remainders
`|w B 1 - w B 0 * α| → 0`, and non-vanishing remainders `w B 1 - w B 0 * α ≠ 0` for `B ≥ 1`,
then `HasPersistentFlux 1 w` holds automatically! -/
theorem hasPersistentFlux_one_of_nonzero_decay {α : ℝ} {w : ℕ → HorizonVec 1}
    (hq_pos : ∀ B : ℕ, 1 ≤ w B 0)
    (hnz : ∀ B : ℕ, 1 ≤ B → (w B 1 : ℝ) - (w B 0 : ℝ) * α ≠ 0)
    (hcomp : IsCompactHorizonApprox 1 α w) :
    HasPersistentFlux 1 w := by
  intro B_min
  let B₀ : ℕ := max 1 B_min
  have hB₀_ge1 : 1 ≤ B₀ := le_max_left 1 B_min
  have hB₀_min : B_min ≤ B₀ := le_max_right 1 B_min
  let δ₀ : ℝ := |(w B₀ 1 : ℝ) - (w B₀ 0 : ℝ) * α|
  have hδ₀_pos : 0 < δ₀ := abs_pos.mpr (hnz B₀ hB₀_ge1)
  have hq₀_pos : (0 : ℝ) < (w B₀ 0 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (w B₀ 0 : ℝ) := by exact_mod_cast hq_pos B₀
    linarith
  have hε_pos : 0 < δ₀ / (2 * (w B₀ 0 : ℝ)) := by positivity
  obtain ⟨K, hK⟩ := hcomp (δ₀ / (2 * (w B₀ 0 : ℝ))) hε_pos
  let B₁ : ℕ := max (B₀ + 1) K
  have hB₁_gt : B₀ < B₁ := lt_of_lt_of_le (Nat.lt_succ_self B₀) (le_max_left _ _)
  have hB₁_K : K ≤ B₁ := le_max_right _ _
  refine ⟨vec2 B₀ B₁, ⟨hB₀_min, ?_⟩, ?_⟩
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    change i < j at hij
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst hi0; subst hj1
    exact hB₁_gt
  · intro hdet0
    rw [exteriorFlux_one] at hdet0
    simp only [sampleHorizons, vec2_zero, vec2_one] at hdet0
    have hdet_r : ((w B₀ 0 * w B₁ 1 - w B₀ 1 * w B₁ 0 : ℤ) : ℝ) = 0 := by
      rw [hdet0, Int.cast_zero]
    push_cast at hdet_r
    have halg : (w B₀ 0 : ℝ) * ((w B₁ 1 : ℝ) - (w B₁ 0 : ℝ) * α) =
        (w B₁ 0 : ℝ) * ((w B₀ 1 : ℝ) - (w B₀ 0 : ℝ) * α) := by
      linarith [hdet_r]
    have habs_eq : |(w B₀ 0 : ℝ) * ((w B₁ 1 : ℝ) - (w B₁ 0 : ℝ) * α)| =
        |(w B₁ 0 : ℝ) * ((w B₀ 1 : ℝ) - (w B₀ 0 : ℝ) * α)| :=
      congrArg abs halg
    rw [abs_mul, abs_mul, abs_of_pos hq₀_pos] at habs_eq
    have hq₁_ge1 : (1 : ℝ) ≤ |(w B₁ 0 : ℝ)| := by
      have h1 : (1 : ℝ) ≤ (w B₁ 0 : ℝ) := by exact_mod_cast hq_pos B₁
      rw [abs_of_pos (by linarith)]
      exact h1
    have hrhs_ge : δ₀ ≤ |(w B₁ 0 : ℝ)| * δ₀ := by
      dsimp only [δ₀]
      nlinarith [hq₁_ge1, hδ₀_pos]
    have h1_lt := hK B₁ hB₁_K ⟨1, by omega⟩
    change |(w B₁ 1 : ℝ) - (w B₁ 0 : ℝ) * α ^ 1| < δ₀ / (2 * (w B₀ 0 : ℝ)) at h1_lt
    rw [pow_one] at h1_lt
    have hlhs_lt : (w B₀ 0 : ℝ) * |(w B₁ 1 : ℝ) - (w B₁ 0 : ℝ) * α| < δ₀ / 2 := by
      have hm := mul_lt_mul_of_pos_left h1_lt hq₀_pos
      have hcancel : (w B₀ 0 : ℝ) * (δ₀ / (2 * (w B₀ 0 : ℝ))) = δ₀ / 2 := by
        have hne : (w B₀ 0 : ℝ) ≠ 0 := ne_of_gt hq₀_pos
        field_simp [hne]
      linarith [hm, hcancel]
    dsimp only [δ₀] at hrhs_ge hlhs_lt
    linarith [habs_eq, hrhs_ge, hlhs_lt, hδ₀_pos]

/-! ### 2. Rodrigues Polynomial Identity & Measure-Free Antiderivative Telescoping -/

/-- Shifted Rodrigues polynomial `R_B(X) = X^B * (1 - X)^B ∈ ℝ[X]`. -/
noncomputable def rodriguesPoly (B : ℕ) : ℝ[X] :=
  X ^ B * (1 - X) ^ B

/-- Iterated polynomial derivative `D^j (rodriguesPoly B)`. -/
noncomputable def rodriguesDeriv (B : ℕ) : ℕ → ℝ[X]
  | 0 => rodriguesPoly B
  | j + 1 => Polynomial.derivative (rodriguesDeriv B j)

/-- Shifted Legendre polynomial `L_B(X) = ∑_{k=0}^B legendreCoeff B k * X^k ∈ ℝ[X]`. -/
noncomputable def shiftedLegendrePoly (B : ℕ) : ℝ[X] :=
  (Finset.range (B + 1)).sum fun k => C (legendreCoeff B k : ℝ) * X ^ k

/-- **Rodrigues Polynomial Identity**:
`D^B (X^B (1 - X)^B) = B! * shiftedLegendrePoly B` identically in `ℝ[X]`. -/
theorem rodriguesDeriv_self_eq (B : ℕ) :
    rodriguesDeriv B B = C (Nat.factorial B : ℝ) * shiftedLegendrePoly B := by
  have hnegX : ∀ k : ℕ, (-X : ℝ[X]) ^ k = C ((-1 : ℝ) ^ k) * X ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ (-X) m, ihm, pow_succ (-1 : ℝ) m, pow_succ X m,
          map_mul, map_neg, map_one]
      ring
  have hexp : rodriguesPoly B =
      (Finset.range (B + 1)).sum (fun k =>
        C (((-1 : ℝ) ^ k) * (Nat.choose B k : ℝ)) * X ^ (B + k)) := by
    unfold rodriguesPoly
    have h1 : (1 - X : ℝ[X]) ^ B = ((-X) + 1 : ℝ[X]) ^ B := by ring
    rw [h1, Commute.add_pow (Commute.all (-X) 1) B, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hnegX k, one_pow, mul_one, ← C_eq_natCast]
    calc
      X ^ B * (C ((-1 : ℝ) ^ k) * X ^ k * C (Nat.choose B k : ℝ))
        = (C ((-1 : ℝ) ^ k) * C (Nat.choose B k : ℝ)) * (X ^ B * X ^ k) := by ring
      _ = C (((-1 : ℝ) ^ k) * (Nat.choose B k : ℝ)) * X ^ (B + k) := by
        rw [← map_mul, pow_add]
  have hderiv_iter_sum : ∀ n : ℕ, ∀ (f : ℕ → ℝ[X]),
      (Polynomial.derivative^[n]) ((Finset.range (B + 1)).sum f) =
        (Finset.range (B + 1)).sum (fun k => (Polynomial.derivative^[n]) (f k)) := by
    intro n f
    induction n with
    | zero => simp
    | succ m ihm =>
      rw [Function.iterate_succ_apply', ihm, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Function.iterate_succ_apply']
  have hrodr_eq_iter : ∀ n : ℕ, rodriguesDeriv B n =
      (Polynomial.derivative^[n]) (rodriguesPoly B) := by
    intro n
    induction n with
    | zero => rfl
    | succ m ihm =>
      change Polynomial.derivative (rodriguesDeriv B m) = _
      rw [ihm, Function.iterate_succ_apply']
  have hderiv_C_mul : ∀ (n : ℕ) (c : ℝ) (P : ℝ[X]),
      (Polynomial.derivative^[n]) (C c * P) = C c * (Polynomial.derivative^[n]) P := by
    intro n c P
    induction n with
    | zero => simp
    | succ s ihs =>
      rw [Function.iterate_succ_apply', ihs, Polynomial.derivative_C_mul,
          Function.iterate_succ_apply']
  have hderiv_X_pow : ∀ (n m : ℕ), n ≤ m →
      (Polynomial.derivative^[n]) (X ^ m : ℝ[X]) =
        C ((Nat.factorial m : ℝ) / (Nat.factorial (m - n) : ℝ)) * X ^ (m - n) := by
    intro n
    induction n with
    | zero =>
      intro m _
      have hf0 : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      simp [div_self hf0]
    | succ r ihr =>
      intro m hrm
      rw [Function.iterate_succ_apply', ihr m (by omega)]
      have hpos : 1 ≤ m - r := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hpos
      have hsub_next : m - (r + 1) = d := by omega
      have hsub_curr : m - r = d + 1 := by omega
      rw [hsub_curr, hsub_next, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
          show d + 1 - 1 = d by omega, ← mul_assoc, ← map_mul]
      congr 1
      congr 1
      rw [Nat.factorial_succ d]
      push_cast
      have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
      calc
        (Nat.factorial m : ℝ) / (((d : ℝ) + 1) * (Nat.factorial d : ℝ)) * ((d : ℝ) + 1)
          = (((d : ℝ) + 1) * (Nat.factorial m : ℝ)) /
              (((d : ℝ) + 1) * (Nat.factorial d : ℝ)) := by ring
        _ = (Nat.factorial m : ℝ) / (Nat.factorial d : ℝ) :=
          mul_div_mul_left _ _ hd1
  rw [hrodr_eq_iter B, hexp, hderiv_iter_sum B]
  unfold shiftedLegendrePoly
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [hderiv_C_mul, hderiv_X_pow B (B + k) (by omega)]
  have hsub : B + k - B = k := by omega
  rw [hsub, ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul]
  congr 2
  unfold legendreCoeff legendreBinom
  have hch : (Nat.choose (B + k) k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial B : ℝ) =
      (Nat.factorial (B + k) : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k B)
    have hsubB : B + k - k = B := by omega
    rw [hsubB] at hnat
    exact_mod_cast hnat
  have hfk0 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast
  calc
    ((-1 : ℝ) ^ k * (Nat.choose B k : ℝ)) * ((Nat.factorial (B + k) : ℝ) / (Nat.factorial k : ℝ))
      = ((-1 : ℝ) ^ k * (Nat.choose B k : ℝ)) *
          (((Nat.choose (B + k) k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial B : ℝ)) /
            (Nat.factorial k : ℝ)) := by rw [hch]
    _ = ((-1 : ℝ) ^ k * (Nat.choose B k : ℝ)) *
          (((Nat.factorial k : ℝ) * ((Nat.choose (B + k) k : ℝ) * (Nat.factorial B : ℝ))) /
            (Nat.factorial k : ℝ)) := by ring_nf
    _ = ((-1 : ℝ) ^ k * (Nat.choose B k : ℝ)) *
          ((Nat.choose (B + k) k : ℝ) * (Nat.factorial B : ℝ)) := by
          rw [mul_div_cancel_left₀ _ hfk0]
    _ = (Nat.factorial B : ℝ) *
          ((-1 : ℝ) ^ k * ((Nat.choose B k : ℝ) * (Nat.choose (B + k) k : ℝ))) := by ring

/-- Vanishing of lower derivatives `rodriguesDeriv B j` (`j < B`) at `t = 0` and `t = 1`. -/
theorem rodriguesDeriv_eval_endpoints {B j : ℕ} (hj : j < B) :
    (rodriguesDeriv B j).eval 0 = 0 ∧ (rodriguesDeriv B j).eval 1 = 0 := by
  suffices hdvd : ∀ m ≤ B, ∃ Q₁ Q₂ : ℝ[X],
      rodriguesDeriv B m = X ^ (B - m) * Q₁ ∧
      rodriguesDeriv B m = (1 - X) ^ (B - m) * Q₂ by
    obtain ⟨Q₁, Q₂, hQ₁, hQ₂⟩ := hdvd j (Nat.le_of_lt hj)
    have hpos : 1 ≤ B - j := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hpos
    constructor
    · rw [hQ₁, hd, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
          zero_pow (by omega), zero_mul]
    · rw [hQ₂, hd, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_one, Polynomial.eval_X, sub_self, zero_pow (by omega), zero_mul]
  intro m hm
  induction m with
  | zero =>
    rw [Nat.sub_zero]
    exact ⟨(1 - X) ^ B, X ^ B, rfl, by unfold rodriguesDeriv rodriguesPoly; ring⟩
  | succ k ih =>
    obtain ⟨Q₁, Q₂, hQ₁, hQ₂⟩ := ih (by omega)
    have hpos : 1 ≤ B - k := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hpos
    have hsub_next : B - (k + 1) = d := by omega
    have hsub_curr : B - k = 1 + d := hd
    refine ⟨C ((1 + d : ℕ) : ℝ) * Q₁ + X * Polynomial.derivative Q₁,
            C (-((1 + d : ℕ) : ℝ)) * Q₂ + (1 - X) * Polynomial.derivative Q₂, ?_, ?_⟩
    · change Polynomial.derivative (rodriguesDeriv B k) = _
      rw [hQ₁, hsub_curr, hsub_next, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
          show 1 + d - 1 = d by omega, pow_add X 1 d, pow_one]
      ring
    · change Polynomial.derivative (rodriguesDeriv B k) = _
      rw [hQ₂, hsub_curr, hsub_next, Polynomial.derivative_mul]
      have hderiv_1X : Polynomial.derivative ((1 - X : ℝ[X]) ^ (1 + d)) =
          C (-((1 + d : ℕ) : ℝ)) * (1 - X) ^ d := by
        have hchain := Polynomial.derivative_pow (1 - X : ℝ[X]) (1 + d)
        have hd1 : Polynomial.derivative (1 - X : ℝ[X]) = C (-1 : ℝ) := by
          rw [derivative_sub, derivative_one, derivative_X, zero_sub, map_neg, map_one]
        rw [hchain, hd1, show 1 + d - 1 = d by omega]
        calc
          C ((1 + d : ℕ) : ℝ) * (1 - X) ^ d * C (-1 : ℝ)
            = (C ((1 + d : ℕ) : ℝ) * C (-1 : ℝ)) * (1 - X) ^ d := by ring
          _ = C (-((1 + d : ℕ) : ℝ)) * (1 - X) ^ d := by
            rw [← map_mul]
            congr 2
            ring
      rw [hderiv_1X, pow_add (1 - X) 1 d, pow_one]
      ring

/-- Explicit antiderivative `primTerm k t` of `t^k / (1 + t)` on `(-1, ∞)`. -/
noncomputable def primTerm (k : ℕ) (t : ℝ) : ℝ :=
  ((-1 : ℝ) ^ k) * Real.log (1 + t) +
    (Finset.range k).sum (fun i => ((-1 : ℝ) ^ (k - (i + 1))) * (t ^ (i + 1)) / ((i + 1 : ℕ) : ℝ))

theorem primTerm_zero_eval (k : ℕ) : primTerm k 0 = 0 := by
  unfold primTerm
  rw [add_zero, Real.log_one, mul_zero, zero_add]
  apply Finset.sum_eq_zero
  intro i _
  rw [zero_pow (by omega), mul_zero, zero_div]

theorem primTerm_one_eval (k : ℕ) :
    primTerm k 1 = ((-1 : ℝ) ^ k) * Real.log 2 + (polyQuotientIntegral k : ℝ) := by
  unfold primTerm polyQuotientIntegral intervalSum
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  have hsub : k + 1 - 1 = k := by omega
  rw [h11, hsub]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [one_pow, mul_one, Nat.add_comm 1 i]
  ring

theorem hasDerivAt_primTerm (k : ℕ) {t : ℝ} (ht : 0 < 1 + t) :
    HasDerivAt (primTerm k) (t ^ k / (1 + t)) t := by
  induction k with
  | zero =>
    have hf_eq : primTerm 0 = fun x => Real.log (1 + x) := by
      funext x
      unfold primTerm
      simp
    rw [hf_eq, pow_zero]
    simpa using (hasDerivAt_one_add t).log (ne_of_gt ht)
  | succ m ihm =>
    have hf_rel : primTerm (m + 1) =
        fun x => -(primTerm m x) + (x ^ (m + 1)) / ((m + 1 : ℕ) : ℝ) := by
      funext x
      unfold primTerm
      rw [Finset.sum_range_succ, pow_succ (-1 : ℝ) m, show m + 1 - (m + 1) = 0 by omega, pow_zero]
      have hsum_neg : (Finset.range m).sum
            (fun i => ((-1 : ℝ) ^ (m + 1 - (i + 1))) * (x ^ (i + 1)) / ((i + 1 : ℕ) : ℝ)) =
          -(Finset.range m).sum
            (fun i => ((-1 : ℝ) ^ (m - (i + 1))) * (x ^ (i + 1)) / ((i + 1 : ℕ) : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        have hi_lt : i < m := Finset.mem_range.mp hi
        have hexp : m + 1 - (i + 1) = (m - (i + 1)) + 1 := by omega
        rw [hexp, pow_succ (-1 : ℝ)]
        ring
      rw [hsum_neg]
      ring
    rw [hf_rel]
    have hd_pow : HasDerivAt (fun x : ℝ => (x ^ (m + 1)) / ((m + 1 : ℕ) : ℝ)) (t ^ m) t := by
      have hp := (hasDerivAt_pow (m + 1) t).div_const ((m + 1 : ℕ) : ℝ)
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hsimp : (((m + 1 : ℕ) : ℝ) * t ^ (m + 1 - 1)) / ((m + 1 : ℕ) : ℝ) = t ^ m := by
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub, mul_div_cancel_left₀ _ hm1_ne]
      rwa [hsimp] at hp
    have hd_comb := (ihm.neg).add hd_pow
    have halg : -(t ^ m / (1 + t)) + t ^ m = t ^ (m + 1) / (1 + t) := by
      have hne : 1 + t ≠ 0 := ne_of_gt ht
      field_simp [hne]
      rw [pow_succ t m]
      ring
    rwa [halg] at hd_comb

/-- Exact integration-by-parts boundary tail `ibpTail B t`:
`ibpTail B t = - ∑_{j=0}^{B-1} ((B - 1 - j)! / B!) * D^j R_B(t) / (1 + t)^(B - j)`. -/
noncomputable def ibpTail (B : ℕ) (t : ℝ) : ℝ :=
  -(Finset.range B).sum fun j =>
    (Nat.factorial (B - 1 - j) : ℝ) / (Nat.factorial B : ℝ) *
      ((rodriguesDeriv B j).eval t) / ((1 + t) ^ (B - j))

theorem ibpTail_endpoints (B : ℕ) : ibpTail B 0 = 0 ∧ ibpTail B 1 = 0 := by
  unfold ibpTail
  constructor
  · rw [neg_eq_zero]
    apply Finset.sum_eq_zero
    intro j hj
    rw [(rodriguesDeriv_eval_endpoints (Finset.mem_range.mp hj)).1, mul_zero, zero_div]
  · rw [neg_eq_zero]
    apply Finset.sum_eq_zero
    intro j hj
    rw [(rodriguesDeriv_eval_endpoints (Finset.mem_range.mp hj)).2, mul_zero, zero_div]

theorem hasDerivAt_ibpTail (B : ℕ) {t : ℝ} (ht : 0 < 1 + t) :
    HasDerivAt (ibpTail B)
      (((rodriguesPoly B).eval t) / ((1 + t) ^ (B + 1)) -
        ((shiftedLegendrePoly B).eval t) / (1 + t)) t := by
  let g (j : ℕ) (x : ℝ) : ℝ :=
    (Nat.factorial (B - j) : ℝ) / (Nat.factorial B : ℝ) *
      ((rodriguesDeriv B j).eval x) / ((1 + x) ^ (B - j + 1))
  have hg0 : g 0 t = ((rodriguesPoly B).eval t) / ((1 + t) ^ (B + 1)) := by
    dsimp only [g]
    have hf0 : (Nat.factorial B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero B)
    rw [Nat.sub_zero, div_self hf0, one_mul]
    rfl
  have hgB : g B t = ((shiftedLegendrePoly B).eval t) / (1 + t) := by
    dsimp only [g]
    have hf0 : (Nat.factorial B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero B)
    rw [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
        rodriguesDeriv_self_eq, Polynomial.eval_mul, Polynomial.eval_C]
    congr 1
    field_simp [hf0]
  have hstep : ∀ j < B,
      HasDerivAt
        (fun x => -((Nat.factorial (B - 1 - j) : ℝ) / (Nat.factorial B : ℝ) *
          ((rodriguesDeriv B j).eval x) / ((1 + x) ^ (B - j))))
        (g j t - g (j + 1) t) t := by
    intro j hj_lt
    let m : ℕ := B - j
    have hm1 : 1 ≤ m := by dsimp only [m]; omega
    have hm_sub : B - 1 - j = m - 1 := by dsimp only [m]; omega
    have hm_next : B - (j + 1) = m - 1 := by dsimp only [m]; omega
    let c : ℝ := (Nat.factorial (B - 1 - j) : ℝ) / (Nat.factorial B : ℝ)
    let P : ℝ[X] := rodriguesDeriv B j
    have hd_num : HasDerivAt (fun x => c * P.eval x)
        (c * (rodriguesDeriv B (j + 1)).eval t) t :=
      (P.hasDerivAt t).const_mul c
    have hd_den : HasDerivAt (fun x : ℝ => (1 + x) ^ m)
        ((m : ℝ) * (1 + t) ^ (m - 1)) t :=
      hasDerivAt_one_add_pow m t
    have hden0 : (1 + t) ^ m ≠ 0 := pow_ne_zero m (ne_of_gt ht)
    have hd_quot := (hd_num.div hd_den hden0).neg
    have hc_mul_m : c * (m : ℝ) = (Nat.factorial (B - j) : ℝ) / (Nat.factorial B : ℝ) := by
      dsimp only [c, m]
      rw [hm_sub]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm1
      have h1 : B - j - 1 = d := by dsimp only [m] at hd; omega
      have h2 : B - j = d + 1 := by dsimp only [m] at hd; omega
      rw [h1, h2, Nat.factorial_succ d]
      have hfB : (Nat.factorial B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero B)
      push_cast
      field_simp [hfB]
    have htarget :
        -((c * (rodriguesDeriv B (j + 1)).eval t * (1 + t) ^ m -
            c * P.eval t * ((m : ℝ) * (1 + t) ^ (m - 1))) / ((1 + t) ^ m) ^ 2) =
          g j t - g (j + 1) t := by
      dsimp only [g, P]
      rw [hm_next]
      change -((c * (rodriguesDeriv B (j + 1)).eval t * (1 + t) ^ m -
            c * (rodriguesDeriv B j).eval t * ((m : ℝ) * (1 + t) ^ (m - 1))) /
            ((1 + t) ^ m) ^ 2) =
          (Nat.factorial (B - j) : ℝ) / (Nat.factorial B : ℝ) *
            (rodriguesDeriv B j).eval t / (1 + t) ^ (m + 1) -
          (Nat.factorial (m - 1) : ℝ) / (Nat.factorial B : ℝ) *
            (rodriguesDeriv B (j + 1)).eval t / (1 + t) ^ (m - 1 + 1)
      have hm1_add : m - 1 + 1 = m := by omega
      have hc_eq : (Nat.factorial (m - 1) : ℝ) / (Nat.factorial B : ℝ) = c := by
        dsimp only [c]
        rw [hm_sub]
      rw [hm1_add, hc_eq, ← hc_mul_m]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm1
      have hm1_d : m - 1 = d := by omega
      have hm_d : m = d + 1 := by omega
      rw [hm1_d, hm_d]
      have ht0 : 1 + t ≠ 0 := ne_of_gt ht
      field_simp [ht0]
      ring
    rwa [htarget] at hd_quot
  have hf_eq : ibpTail B = fun x =>
      (Finset.range B).sum (fun j =>
        -((Nat.factorial (B - 1 - j) : ℝ) / (Nat.factorial B : ℝ) *
          ((rodriguesDeriv B j).eval x) / ((1 + x) ^ (B - j)))) := by
    funext x
    unfold ibpTail
    rw [Finset.sum_neg_distrib]
  rw [hf_eq]
  have hd_sum := hasDerivAt_sum_range B _ _ t hstep
  have htele : ∀ n : ℕ, (Finset.range n).sum (fun j => g j t - g (j + 1) t) = g 0 t - g n t := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rwa [htele B, hg0, hgB] at hd_sum

/-- Complete antiderivative `fullPrim B t` on `(-1, ∞)` whose derivative is
`t^B (1 - t)^B / (1 + t)^(B + 1)`! -/
noncomputable def fullPrim (B : ℕ) (t : ℝ) : ℝ :=
  ((Finset.range (B + 1)).sum fun k => (legendreCoeff B k : ℝ) * primTerm k t) + ibpTail B t

theorem fullPrim_zero (B : ℕ) : fullPrim B 0 = 0 := by
  unfold fullPrim
  rw [(ibpTail_endpoints B).1, add_zero]
  apply Finset.sum_eq_zero
  intro k _
  rw [primTerm_zero_eval, mul_zero]

theorem fullPrim_one (B : ℕ) :
    fullPrim B 1 = (log2WeightA B : ℝ) * Real.log 2 - (log2RatB B : ℝ) := by
  unfold fullPrim log2WeightA log2RatB
  rw [(ibpTail_endpoints B).2, add_zero]
  push_cast
  rw [sub_neg_eq_add, Finset.sum_mul]
  have hsplit :
      (Finset.range (B + 1)).sum (fun k => (legendreCoeff B k : ℝ) * primTerm k 1) =
        (Finset.range (B + 1)).sum
            (fun k => (legendreCoeff B k : ℝ) * (((-1 : ℝ) ^ k) * Real.log 2)) +
          (Finset.range (B + 1)).sum
            (fun k => (legendreCoeff B k : ℝ) * (polyQuotientIntegral k : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [primTerm_one_eval]
    ring
  rw [hsplit]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  unfold legendreCoeff
  push_cast
  have h1 : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    ((-1 : ℝ) ^ k * (legendreBinom B k : ℝ)) * ((-1 : ℝ) ^ k * Real.log 2)
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (legendreBinom B k : ℝ) * Real.log 2 := by ring
    _ = (legendreBinom B k : ℝ) * Real.log 2 := by rw [h1, one_mul]

theorem hasDerivAt_fullPrim (B : ℕ) {t : ℝ} (ht : 0 < 1 + t) :
    HasDerivAt (fullPrim B) ((t ^ B * (1 - t) ^ B) / ((1 + t) ^ (B + 1))) t := by
  unfold fullPrim
  have hd_leg : HasDerivAt
      (fun x => (Finset.range (B + 1)).sum fun k => (legendreCoeff B k : ℝ) * primTerm k x)
      (((shiftedLegendrePoly B).eval t) / (1 + t)) t := by
    have hs := hasDerivAt_sum_range (B + 1)
      (fun k x => (legendreCoeff B k : ℝ) * primTerm k x)
      (fun k => (legendreCoeff B k : ℝ) * (t ^ k / (1 + t))) t
      (fun k _ => (hasDerivAt_primTerm k ht).const_mul (legendreCoeff B k : ℝ))
    have heval : (Finset.range (B + 1)).sum
          (fun k => (legendreCoeff B k : ℝ) * (t ^ k / (1 + t))) =
        ((shiftedLegendrePoly B).eval t) / (1 + t) := by
      unfold shiftedLegendrePoly
      rw [eval_sum_range, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          mul_div_assoc]
    rwa [heval] at hs
  have hd_tot := hd_leg.add (hasDerivAt_ibpTail B ht)
  have hrodr : (rodriguesPoly B).eval t = t ^ B * (1 - t) ^ B := by
    unfold rodriguesPoly
    simp
  rw [hrodr] at hd_tot
  have hcancel : ((shiftedLegendrePoly B).eval t) / (1 + t) +
      ((t ^ B * (1 - t) ^ B) / ((1 + t) ^ (B + 1)) -
        ((shiftedLegendrePoly B).eval t) / (1 + t)) =
      (t ^ B * (1 - t) ^ B) / ((1 + t) ^ (B + 1)) := by ring
  rwa [hcancel] at hd_tot

/-- **Key Measure-Free MVT Estimate**:
For every `B ≥ 1`, `0 < A_B * Real.log 2 - B_B < (1 / 5)^B`! -/
theorem log2_rodrigues_error_bounds {B : ℕ} (hB : 1 ≤ B) :
    0 < (log2WeightA B : ℝ) * Real.log 2 - (log2RatB B : ℝ) ∧
      (log2WeightA B : ℝ) * Real.log 2 - (log2RatB B : ℝ) < (1 / 5 : ℝ) ^ B := by
  have hcont : ContinuousOn (fullPrim B) (Set.Icc 0 1) := by
    intro t ht
    exact (hasDerivAt_fullPrim B (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fullPrim B) ((t ^ B * (1 - t) ^ B) / ((1 + t) ^ (B + 1))) t :=
    fun t ht => hasDerivAt_fullPrim B (by linarith [ht.1])
  obtain ⟨c, ⟨hc0, hc1⟩, hc_eq⟩ :=
    exists_hasDerivAt_eq_slope (fullPrim B) _ (by norm_num : (0 : ℝ) < 1) hcont hdiff
  rw [fullPrim_one B, fullPrim_zero B, sub_zero, sub_zero, div_one] at hc_eq
  rw [← hc_eq]
  have h1mc : 0 < 1 - c := by linarith
  have h1pc : 1 < 1 + c := by linarith
  constructor
  · positivity
  · have hquad : c * (1 - c) < (1 / 5 : ℝ) * (1 + c) := by
      have hsq : 0 ≤ (c - 2 / 5 : ℝ) ^ 2 := sq_nonneg _
      linarith [hsq]
    have hratio : (c * (1 - c)) / (1 + c) < (1 / 5 : ℝ) := by
      rw [div_lt_iff₀ (by linarith)]
      linarith [hquad]
    have hratio_nn : 0 ≤ (c * (1 - c)) / (1 + c) := by positivity
    have hpow_lt : ((c * (1 - c)) / (1 + c)) ^ B < (1 / 5 : ℝ) ^ B :=
      pow_lt_pow_left₀ hratio hratio_nn (by omega)
    have hrewrite : (c ^ B * (1 - c) ^ B) / ((1 + c) ^ (B + 1)) =
        (1 / (1 + c)) * (((c * (1 - c)) / (1 + c)) ^ B) := by
      rw [div_pow, mul_pow, pow_succ (1 + c) B]
      have hne : 1 + c ≠ 0 := by linarith
      field_simp [hne]
    rw [hrewrite]
    have hinv_lt1 : 1 / (1 + c) < 1 := by
      rw [div_lt_one (by linarith)]
      exact h1pc
    have hp_pos : 0 < ((c * (1 - c)) / (1 + c)) ^ B := by positivity
    calc
      (1 / (1 + c)) * (((c * (1 - c)) / (1 + c)) ^ B)
        < 1 * (((c * (1 - c)) / (1 + c)) ^ B) :=
          mul_lt_mul_of_pos_right hinv_lt1 hp_pos
      _ = ((c * (1 - c)) / (1 + c)) ^ B := one_mul _
      _ < (1 / 5 : ℝ) ^ B := hpow_lt

/-! ### 3. Sub-Exponential Victory `(4^B * B^(√B)) / 5^B → 0` and `Irrational (Real.log 2)` -/

/-- For `B ≥ 6400` (`s = √B ≥ 80`), `B^(Nat.sqrt B) ≤ (9 / 8 : ℝ)^B`, whence
`lcmUpTo B * (1 / 5)^B ≤ (9 / 10)^B`! -/
theorem subexp_lcm_decay_bound {B : ℕ} (hB : 6400 ≤ B) :
    ((lcmUpTo B : ℝ) * ((1 / 5 : ℝ) ^ B)) ≤ (9 / 10 : ℝ) ^ B := by
  let s : ℕ := Nat.sqrt B
  have hs_sq_le : s * s ≤ B := Nat.sqrt_le B
  have hB_lt_succ : B < (s + 1) * (s + 1) := Nat.lt_succ_sqrt B
  have hs_ge80 : 80 ≤ s := by
    by_contra hlt
    have hs79 : s + 1 ≤ 80 := by omega
    have hmul : (s + 1) * (s + 1) ≤ 80 * 80 := Nat.mul_le_mul hs79 hs79
    omega
  have hpoly_le_exp : ∀ m : ℕ, 80 ≤ m → (((m + 1 : ℕ) : ℝ) ^ 2) ≤ (9 / 8 : ℝ) ^ m := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction d with
    | zero =>
      simp only [Nat.add_zero]
      norm_num
    | succ k ih =>
      let n : ℕ := 80 + k
      change (((n + 1 + 1 : ℕ) : ℝ) ^ 2) ≤ (9 / 8 : ℝ) ^ (n + 1)
      change (((n + 1 : ℕ) : ℝ) ^ 2) ≤ (9 / 8 : ℝ) ^ n at ih
      have hn80 : (80 : ℝ) ≤ (n : ℝ) := by
        dsimp only [n]
        exact_mod_cast (Nat.le_add_right 80 k)
      have hstep_quad :
          (((n + 1 + 1 : ℕ) : ℝ) ^ 2) ≤ (9 / 8 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2) := by
        push_cast
        nlinarith [hn80]
      rw [pow_succ]
      calc
        (((n + 1 + 1 : ℕ) : ℝ) ^ 2)
          ≤ (9 / 8 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2) := hstep_quad
        _ ≤ (9 / 8 : ℝ) * ((9 / 8 : ℝ) ^ n) := by linarith [ih]
        _ = (9 / 8 : ℝ) ^ n * (9 / 8 : ℝ) := mul_comm _ _
  have hB_le_s1 : (B : ℝ) ≤ (((s + 1 : ℕ) : ℝ) ^ 2) := by
    have hnat : B ≤ (s + 1) * (s + 1) := Nat.le_of_lt hB_lt_succ
    have hcast : (B : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith [hcast, sq ((s + 1 : ℕ) : ℝ)]
  have hB_pow_s : (B : ℝ) ^ s ≤ (9 / 8 : ℝ) ^ (s * s) := by
    have hbase : (B : ℝ) ≤ (9 / 8 : ℝ) ^ s := le_trans hB_le_s1 (hpoly_le_exp s hs_ge80)
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg B) hbase s
    rwa [← pow_mul] at hpow
  have h98_mono : (9 / 8 : ℝ) ^ (s * s) ≤ (9 / 8 : ℝ) ^ B :=
    pow_le_pow_right₀ (by norm_num) hs_sq_le
  have hlcm_nat := lcmUpTo_le_four_pow_mul_sqrt (by omega : 1 ≤ B)
  have hlcm_real : (lcmUpTo B : ℝ) ≤ (4 : ℝ) ^ B * (B : ℝ) ^ s := by
    dsimp only [s]
    exact_mod_cast hlcm_nat
  calc
    (lcmUpTo B : ℝ) * ((1 / 5 : ℝ) ^ B)
      ≤ ((4 : ℝ) ^ B * (B : ℝ) ^ s) * ((1 / 5 : ℝ) ^ B) :=
        mul_le_mul_of_nonneg_right hlcm_real (by positivity)
    _ ≤ ((4 : ℝ) ^ B * (9 / 8 : ℝ) ^ B) * ((1 / 5 : ℝ) ^ B) := by
        have hBs : (B : ℝ) ^ s ≤ (9 / 8 : ℝ) ^ B := le_trans hB_pow_s h98_mono
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hBs (by positivity)) (by positivity)
    _ = ((4 : ℝ) * (9 / 8 : ℝ) * (1 / 5 : ℝ)) ^ B := by
        rw [← mul_pow, ← mul_pow]
    _ = (9 / 10 : ℝ) ^ B := by norm_num

/-- Remainder expression for `log2Wavefront B` at `Real.log 2`:
`(w B 1 : ℝ) - (w B 0 : ℝ) * Real.log 2 = -(lcmUpTo B) * (A_B * Real.log 2 - B_B)`. -/
theorem log2Wavefront_remainder_eq (B : ℕ) :
    (log2Wavefront B 1 : ℝ) - (log2Wavefront B 0 : ℝ) * Real.log 2 =
      -(lcmUpTo B : ℝ) * ((log2WeightA B : ℝ) * Real.log 2 - (log2RatB B : ℝ)) := by
  change (log2NumInt B : ℝ) - (log2DenInt B : ℝ) * Real.log 2 = _
  have hnum_r : (log2NumInt B : ℝ) = (lcmUpTo B : ℝ) * (log2RatB B : ℝ) := by
    exact_mod_cast log2NumInt_cast_eq B
  have hden_r : (log2DenInt B : ℝ) = (lcmUpTo B : ℝ) * (log2WeightA B : ℝ) := by
    unfold log2DenInt
    push_cast
    rfl
  rw [hnum_r, hden_r]
  ring

/-- **Horizon Compactness of `log2Wavefront` at `Real.log 2`**:
`|w_{B, 1} - w_{B, 0} * Real.log 2| < (9 / 10)^B → 0` as `B → ∞`! -/
theorem log2Wavefront_isCompactHorizonApprox :
    IsCompactHorizonApprox 1 (Real.log 2) log2Wavefront := by
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) / 9 ≤ (10 / 9 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast
      nlinarith [ih, hk_nn]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (9 / ε)
  let B₀ : ℕ := max 6400 N₀
  refine ⟨B₀, fun B hB j => ?_⟩
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · simp only [Fin.val_zero, pow_zero, mul_one, sub_self, abs_zero]
    exact hε
  · have hj'0 : j' = 0 := Fin.ext (by omega)
    subst hj'0
    have hj_eq : (0 : Fin 1).succ = (1 : Fin 2) := rfl
    have hval_one : ((1 : Fin 2).val) = 1 := rfl
    rw [hj_eq, hval_one, pow_one]
    have hB6400 : 6400 ≤ B := le_trans (le_max_left 6400 N₀) hB
    have hBN₀ : N₀ ≤ B := le_trans (le_max_right 6400 N₀) hB
    obtain ⟨herr_pos, herr_lt⟩ := log2_rodrigues_error_bounds (by omega : 1 ≤ B)
    have hlcm_pos : (0 : ℝ) < (lcmUpTo B : ℝ) := Nat.cast_pos.mpr (lcmUpTo_pos B)
    rw [log2Wavefront_remainder_eq B, neg_mul, abs_neg, abs_mul,
        abs_of_pos hlcm_pos, abs_of_pos herr_pos]
    have hprod_lt : (lcmUpTo B : ℝ) * ((log2WeightA B : ℝ) * Real.log 2 - (log2RatB B : ℝ)) <
        (lcmUpTo B : ℝ) * ((1 / 5 : ℝ) ^ B) :=
      mul_lt_mul_of_pos_left herr_lt hlcm_pos
    have h910_le := subexp_lcm_decay_bound hB6400
    have h109_gt : 1 / ε < (10 / 9 : ℝ) ^ B := by
      have hB_gt : 9 / ε < (B : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hBN₀)
      have hdiv9 : 1 / ε < (B : ℝ) / 9 := by
        have h9 : 9 / ε = 9 * (1 / ε) := by ring
        linarith [hB_gt, h9]
      linarith [hbern B, hdiv9]
    have hpow_pos : (0 : ℝ) < (10 / 9 : ℝ) ^ B := by positivity
    have h910_eq : (9 / 10 : ℝ) ^ B = 1 / ((10 / 9 : ℝ) ^ B) := by
      rw [one_div, ← inv_pow]
      norm_num
    have h910_lt_ε : (9 / 10 : ℝ) ^ B < ε := by
      rw [h910_eq, div_lt_iff₀ hpow_pos, mul_comm]
      exact (div_lt_iff₀ hε).mp h109_gt
    linarith [hprod_lt, h910_le, h910_lt_ε]

/-- **Persistent Exterior Flux of `log2Wavefront`**:
Follows immediately from `hasPersistentFlux_one_of_nonzero_decay` and strict positivity of
the Rodrigues remainder! -/
theorem log2Wavefront_hasPersistentFlux :
    HasPersistentFlux 1 log2Wavefront := by
  apply hasPersistentFlux_one_of_nonzero_decay
  · intro B
    change 1 ≤ log2DenInt B
    have hpos := log2DenInt_pos B
    omega
  · intro B hB
    rw [log2Wavefront_remainder_eq B]
    have hlcm_ne : -(lcmUpTo B : ℝ) ≠ 0 :=
      neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lcmUpTo_pos B)))
    have herr_ne : (log2WeightA B : ℝ) * Real.log 2 - (log2RatB B : ℝ) ≠ 0 :=
      ne_of_gt (log2_rodrigues_error_bounds hB).1
    exact mul_ne_zero hlcm_ne herr_ne
  · exact log2Wavefront_isCompactHorizonApprox

/-- **Main Exercise Theorem**:
`Real.log 2` (`= dLog_∞ (single p2 1)`) is classically irrational (`Irrational (Real.log 2)`),
proved via Padé-compressed wavefronts and persistent exterior flux! -/
theorem irrational_log_two : Irrational (Real.log 2) :=
  irrational_of_persistent_flux_one
    log2Wavefront_isCompactHorizonApprox
    log2Wavefront_hasPersistentFlux

end Bridge

end ConstructiveContinuum
