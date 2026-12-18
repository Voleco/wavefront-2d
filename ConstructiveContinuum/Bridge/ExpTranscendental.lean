/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Horizon.ExpWavefront
public import ConstructiveContinuum.Bridge.RealTranscendenceBridge
public import ConstructiveContinuum.Bridge.RealLogBridge
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Transcendence of `Real.exp 1` via Persistent Exterior Flux (`ExpTranscendental`)

File path: `ConstructiveContinuum/Bridge/ExpTranscendental.lean`

**Architectural Isolation Notice**: This bridge file connects the purely constructive, division-free
Hermite wavefront `Horizon/ExpWavefront.lean` to Mathlib's `Real.exp` and `Transcendental ℚ`:

1. **Telescoping Derivative Identity (`hasDerivAt_hermiteRealG`)**:
   Using `evalZPoly_hasseDeriv_one_hasseDeriv` (`𝒟^{(1)} 𝒟^{(m)} P = (m + 1) 𝒟^{(m + 1)} P`),
   we prove `G'(x) = G(x) - P(x)` and `(e^{-x} G(x))' = -e^{-x} P(x)` with zero integral machinery.
2. **Lagrange Mean Value Remainder (`hermiteEntry_approx_bound`)**:
   Applying the Mean Value Theorem on `[0, j]` bounds simultaneous approximation error by
   `|hermiteEntry M n k j - hermiteEntry M n k 0 * e^j| ≤ M * exp(M) * (M^{M+1})^n / (n - 1)!`.
3. **Full Horizon Trichotomy Pole III (`transcendental_exp_one`)**:
   Combining `expWavefront_isCompactHorizonApprox` with `expWavefront_hasPersistentFlux` in the
   universal criterion `transcendental_of_persistent_exteriorFlux` proves unconditionally:
   * `Irrational (Real.exp 1)` (directly from `M = 1` flux),
   * **`Transcendental ℚ (Real.exp 1)`** (all degrees `M ≥ 1`), and
   * Transcendence of the constructive Euler limit `lim_{B → ∞} dE B = Real.exp 1`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Bridge

open Filter Topology
open Horizon

/-! ### 1. Real Calculus of `ZPoly` and Telescoping Derivative of `hermiteRealG` -/

private theorem sum_range_head_real (g : ℕ → ℝ) (n : ℕ) :
    (Finset.range (n + 1)).sum g = g 0 + (Finset.range n).sum (fun k => g (k + 1)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ac_rfl

private theorem hasDerivAt_sum_range (m : ℕ) (f : ℕ → ℝ → ℝ) (f' : ℕ → ℝ) (x : ℝ)
    (hf : ∀ k < m, HasDerivAt (f k) (f' k) x) :
    HasDerivAt (fun t : ℝ => (Finset.range m).sum (fun k => f k t))
      ((Finset.range m).sum f') x := by
  induction m with
  | zero =>
    have hfun0 : (fun t : ℝ => (Finset.range 0).sum (fun k => f k t)) = fun _ : ℝ => (0 : ℝ) := by
      funext t; simp
    rw [hfun0, Finset.sum_range_zero]
    exact hasDerivAt_const x (0 : ℝ)
  | succ d ih =>
    have hhead := ih (fun k hk => hf k (by omega))
    have hlast := hf d (by omega)
    have hadd : HasDerivAt
        (fun t : ℝ => (Finset.range d).sum (fun k => f k t) + f d t)
        ((Finset.range d).sum f' + f' d) x :=
      hhead.add hlast
    have hfun : (fun t : ℝ => (Finset.range d).sum (fun k => f k t) + f d t) =
        (fun t : ℝ => (Finset.range (d + 1)).sum (fun k => f k t)) := by
      funext t
      exact (Finset.sum_range_succ (fun k => f k t) d).symm
    rw [hfun, ← Finset.sum_range_succ f' d] at hadd
    exact hadd

/-- Exact real derivative of
`evalZPoly p`: `d/dx (evalZPoly p x) = evalZPoly (hasseDeriv 1 p) x`. -/
theorem hasDerivAt_evalZPoly (p : ZPoly) (x : ℝ) :
    HasDerivAt (fun t : ℝ => evalZPoly p t) (evalZPoly (hasseDeriv 1 p) x) x := by
  induction p with
  | nil =>
    simpa [evalZPoly, hasseDeriv] using hasDerivAt_const x (0 : ℝ)
  | cons a q ih =>
    have hid : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have hmul : HasDerivAt (fun t : ℝ => t * evalZPoly q t)
        (1 * evalZPoly q x + x * evalZPoly (hasseDeriv 1 q) x) x :=
      hid.mul ih
    have hadd : HasDerivAt (fun t : ℝ => (a : ℝ) + t * evalZPoly q t)
        (0 + (1 * evalZPoly q x + x * evalZPoly (hasseDeriv 1 q) x)) x :=
      (hasDerivAt_const x (a : ℝ)).add hmul
    have hder_eq :
        0 + (1 * evalZPoly q x + x * evalZPoly (hasseDeriv 1 q) x) =
          evalZPoly (hasseDeriv 1 (a :: q)) x := by
      conv_rhs => unfold hasseDeriv
      rw [evalZPoly_add, evalZPoly_cons, Int.cast_zero, hasseDeriv_zero]
      ring
    exact hadd.congr_deriv hder_eq

/-- Full real derivative sum
`G(x) = ∑_{m < (n - 1) + (M * n + 3)} m! * (𝒟^{(m)} P_{M, n, k})(x)`. -/
def hermiteRealG (M n : ℕ) (k : Fin (M + 1)) (x : ℝ) : ℝ :=
  (Finset.range ((n - 1) + (M * n + 3))).sum fun m =>
    (m.factorial : ℝ) * evalZPoly (hasseDeriv m (hermitePoly M n k)) x

/-- **Grid Alignment Identity**:
At every grid node `j ∈ {0, ..., M}`, `hermiteRealG M n k j = (n - 1)! * hermiteEntry M n k j`. -/
theorem hermiteRealG_grid_eq {M n : ℕ} (hn : 1 ≤ n) (k j : Fin (M + 1)) :
    hermiteRealG M n k (j.val : ℝ) =
      ((n - 1).factorial : ℝ) * (hermiteEntry M n k j : ℝ) := by
  unfold hermiteRealG hermiteEntry
  rw [Finset.sum_range_add]
  have hlow_zero :
      (Finset.range (n - 1)).sum
        (fun m => (m.factorial : ℝ) *
          evalZPoly (hasseDeriv m (hermitePoly M n k)) (j.val : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    rw [hermitePoly_hasseDeriv_lt_eq_zero M n k j (Finset.mem_range.mp hm), mul_zero]
  rw [hlow_zero, zero_add, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have hfac : ((n - 1 + t).factorial : ℝ) =
      ((n - 1).factorial : ℝ) * (ascFactorial n t : ℝ) := by
    exact_mod_cast (factorial_mul_ascFactorial hn t).symm
  have heval_cast :
      ((evalZPoly (hasseDeriv (n - 1 + t) (hermitePoly M n k)) (j.val : ℤ) : ℤ) : ℝ) =
        evalZPoly (hasseDeriv (n - 1 + t) (hermitePoly M n k)) (j.val : ℝ) := by
    rw [evalZPoly_int_cast]
    push_cast
    rfl
  push_cast
  rw [hfac, heval_cast]
  ring

/-- **Telescoping Differential Equation `G'(x) = G(x) - P(x)`**:
Every `hermiteRealG M n k` (`n ≥ 1`) satisfies
`d/dx G(x) = G(x) - evalZPoly (hermitePoly M n k) x`. -/
theorem hasDerivAt_hermiteRealG {M n : ℕ} (hn : 1 ≤ n) (k : Fin (M + 1)) (x : ℝ) :
    HasDerivAt (hermiteRealG M n k)
      (hermiteRealG M n k x - evalZPoly (hermitePoly M n k) x) x := by
  let P : ZPoly := hermitePoly M n k
  let D : ℕ := (n - 1) + (M * n + 3)
  let u : ℕ → ℝ → ℝ := fun m t => (m.factorial : ℝ) * evalZPoly (hasseDeriv m P) t
  have hsum_deriv :
      HasDerivAt (fun t : ℝ => (Finset.range D).sum (fun m => u m t))
        ((Finset.range D).sum (fun m => u (m + 1) x)) x := by
    apply hasDerivAt_sum_range D u (fun m => u (m + 1) x) x
    intro m _
    have hp_der := (hasDerivAt_evalZPoly (hasseDeriv m P) x).const_mul (m.factorial : ℝ)
    have hstep_eq :
        (m.factorial : ℝ) * evalZPoly (hasseDeriv 1 (hasseDeriv m P)) x = u (m + 1) x := by
      dsimp only [u]
      rw [evalZPoly_hasseDeriv_one_hasseDeriv, Nat.factorial_succ]
      push_cast
      ring
    exact hp_der.congr_deriv hstep_eq
  have hlen_le_D : P.length ≤ D := by
    have hlen := length_hermitePoly_le M n k
    dsimp only [P, D]
    rw [Nat.succ_mul] at hlen
    omega
  have huD_zero : u D x = 0 := by
    dsimp only [u]
    rw [evalZPoly_hasseDeriv_eq_zero_of_length_le P hlen_le_D x, mul_zero]
  have hu0_eq : u 0 x = evalZPoly P x := by
    dsimp only [u, hasseDeriv]
    simp
  have htele :
      (Finset.range D).sum (fun m => u (m + 1) x) =
        hermiteRealG M n k x - evalZPoly P x := by
    have h1 : (Finset.range (D + 1)).sum (fun m => u m x) =
        (Finset.range D).sum (fun m => u m x) + u D x :=
      Finset.sum_range_succ (fun m => u m x) D
    have h2 : (Finset.range (D + 1)).sum (fun m => u m x) =
        u 0 x + (Finset.range D).sum (fun m => u (m + 1) x) :=
      sum_range_head_real (fun m => u m x) D
    have hG : (Finset.range D).sum (fun m => u m x) = hermiteRealG M n k x := rfl
    linarith [h1, h2, huD_zero, hu0_eq, hG]
  exact hsum_deriv.congr_deriv htele

/-- Exact derivative of the damped auxiliary function `F(x) = exp(-x) * G(x)`:
`F'(x) = -exp(-x) * P(x)`. -/
theorem hasDerivAt_damped_hermiteRealG {M n : ℕ} (hn : 1 ≤ n) (k : Fin (M + 1)) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t) * hermiteRealG M n k t)
      (-Real.exp (-x) * evalZPoly (hermitePoly M n k) x) x := by
  have hid : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) x := hid.neg
  have hexp_neg : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
    have hc : HasDerivAt (Real.exp ∘ fun t : ℝ => -t) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x hneg
    exact hc.congr_deriv (by ring)
  have hprod : HasDerivAt (fun t : ℝ => Real.exp (-t) * hermiteRealG M n k t)
      ((-Real.exp (-x)) * hermiteRealG M n k x +
        Real.exp (-x) * (hermiteRealG M n k x - evalZPoly (hermitePoly M n k) x)) x :=
    hexp_neg.mul (hasDerivAt_hermiteRealG hn k x)
  exact hprod.congr_deriv (by ring)

/-! ### 2. Mean Value Remainder & Factorial Convergence (`IsCompactHorizonApprox`) -/

private theorem exp_one_pow (m : ℕ) : (Real.exp 1) ^ m = Real.exp (m : ℝ) := by
  induction m with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ih, ← Real.exp_add]
    congr 1
    push_cast
    ring

private theorem pow_le_pow_of_one_le_real {x : ℝ} (hx : 1 ≤ x) {a b : ℕ} (hab : a ≤ b) :
    x ^ a ≤ x ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, pow_succ]
    have hpos : 0 ≤ x ^ (a + m) := pow_nonneg (by linarith) _
    nlinarith [ih, hpos, hx]

private theorem abs_finProd_le_pow {m : ℕ} (f : Fin m → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ i : Fin m, |f i| ≤ B) :
    |finProd f| ≤ B ^ m := by
  induction m with
  | zero => simp [finProd]
  | succ d ih =>
    unfold finProd
    rw [abs_mul, pow_succ, mul_comm (B ^ d) B]
    exact mul_le_mul (hf 0) (ih (fun j => f j.succ) (fun j => hf j.succ))
      (abs_nonneg _) hB

/-- On `[0, M]` (`M ≥ 1`), `|evalZPoly (hermitePoly M n k) c| ≤ ((M : ℝ)^{M + 1})^n`. -/
theorem abs_evalZPoly_hermitePoly_le {M n : ℕ} (hM : 1 ≤ M) (k : Fin (M + 1))
    {c : ℝ} (hc0 : 0 ≤ c) (hcM : c ≤ (M : ℝ)) :
    |evalZPoly (hermitePoly M n k) c| ≤ ((M : ℝ) ^ (M + 1)) ^ n := by
  unfold hermitePoly
  rw [evalZPoly_prodLinearPowers]
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMn_nn : (0 : ℝ) ≤ (M : ℝ) ^ n := pow_nonneg (by linarith) n
  have hprod := abs_finProd_le_pow
    (fun r : Fin (M + 1) => (c - (r.val : ℝ)) ^ (hermiteExp n k r))
    ((M : ℝ) ^ n) hMn_nn ?_
  · have hpow_eq : ((M : ℝ) ^ n) ^ (M + 1) = ((M : ℝ) ^ (M + 1)) ^ n := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
    rwa [hpow_eq] at hprod
  · intro r
    have hr0 : (0 : ℝ) ≤ (r.val : ℝ) := Nat.cast_nonneg r.val
    have hrM : (r.val : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.mp r.isLt
    have habs_le : |c - (r.val : ℝ)| ≤ (M : ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_pow]
    have hstep1 : |c - (r.val : ℝ)| ^ (hermiteExp n k r) ≤ (M : ℝ) ^ (hermiteExp n k r) :=
      pow_le_pow_left₀ (abs_nonneg _) habs_le _
    have hexp_le : hermiteExp n k r ≤ n := by
      unfold hermiteExp; split <;> omega
    exact le_trans hstep1 (pow_le_pow_of_one_le_real hM1 hexp_le)

/-- **Uniform Simultaneous Remainder Bound via Lagrange Mean Value Theorem**:
For all `M ≥ 1`, `n ≥ 1`, and `k, j : Fin (M + 1)`,
`|hermiteEntry M n k j - hermiteEntry M n k 0 * (exp 1)^j| ≤ M * exp(M) * (M^{M+1})^n / (n-1)!`. -/
theorem hermiteEntry_approx_bound {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n)
    (k j : Fin (M + 1)) :
    |(hermiteEntry M n k j : ℝ) - (hermiteEntry M n k 0 : ℝ) * (Real.exp 1) ^ j.val| ≤
      ((M : ℝ) * Real.exp (M : ℝ) * (((M : ℝ) ^ (M + 1)) ^ n)) /
        ((n - 1).factorial : ℝ) := by
  have hfact_pos_nat : 0 < (n - 1).factorial := Nat.factorial_pos (n - 1)
  have hfact_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) := Nat.cast_pos.mpr hfact_pos_nat
  rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
  · have hj_eq0 : j = 0 := Fin.ext hj0
    subst hj_eq0
    simp only [Fin.val_zero, pow_zero, mul_one, sub_self, abs_zero]
    positivity
  · let F : ℝ → ℝ := fun t => Real.exp (-t) * hermiteRealG M n k t
    let F' : ℝ → ℝ := fun t => -Real.exp (-t) * evalZPoly (hermitePoly M n k) t
    have h0j : (0 : ℝ) < (j.val : ℝ) := Nat.cast_pos.mpr hj_pos
    have hF_deriv : ∀ x : ℝ, HasDerivAt F (F' x) x :=
      fun x => hasDerivAt_damped_hermiteRealG hn k x
    have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) (j.val : ℝ)) :=
      (continuous_iff_continuousAt.mpr fun x => (hF_deriv x).continuousAt).continuousOn
    have hmvt : ∃ c ∈ Set.Ioo (0 : ℝ) (j.val : ℝ),
        F' c = (F (j.val : ℝ) - F 0) / ((j.val : ℝ) - 0) := by
      apply exists_hasDerivAt_eq_slope
      · exact h0j
      · exact hF_cont
      · intro x _
        exact hF_deriv x
    obtain ⟨c, hc_mem, hc_slope⟩ := hmvt
    obtain ⟨hc_gt, hc_lt⟩ := Set.mem_Ioo.mp hc_mem
    have hj_ne0 : (j.val : ℝ) ≠ 0 := ne_of_gt h0j
    rw [sub_zero] at hc_slope
    have hF_diff : F (j.val : ℝ) - F 0 = (j.val : ℝ) * F' c := by
      have hm := congrArg (fun z : ℝ => (j.val : ℝ) * z) hc_slope
      field_simp [hj_ne0] at hm
      linarith [hm]
    have hG_j := hermiteRealG_grid_eq hn k j
    have hG_0 := hermiteRealG_grid_eq hn k 0
    simp only [Fin.val_zero, Nat.cast_zero] at hG_0
    have hexp_cancel : Real.exp (j.val : ℝ) * Real.exp (-(j.val : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hmain_id :
        ((n - 1).factorial : ℝ) *
          ((hermiteEntry M n k j : ℝ) -
            (hermiteEntry M n k 0 : ℝ) * (Real.exp 1) ^ j.val) =
        -(j.val : ℝ) * Real.exp ((j.val : ℝ) - c) *
          evalZPoly (hermitePoly M n k) c := by
      rw [exp_one_pow]
      have hmul_exp := congrArg (fun z : ℝ => Real.exp (j.val : ℝ) * z) hF_diff
      dsimp only [F, F'] at hmul_exp
      rw [neg_zero, Real.exp_zero, one_mul, hG_j, hG_0] at hmul_exp
      have hlhs :
          Real.exp (j.val : ℝ) *
            (Real.exp (-(j.val : ℝ)) *
              (((n - 1).factorial : ℝ) * (hermiteEntry M n k j : ℝ)) -
            ((n - 1).factorial : ℝ) * (hermiteEntry M n k 0 : ℝ)) =
          ((n - 1).factorial : ℝ) *
            ((hermiteEntry M n k j : ℝ) -
              (hermiteEntry M n k 0 : ℝ) * Real.exp (j.val : ℝ)) := by
        calc
          Real.exp (j.val : ℝ) *
              (Real.exp (-(j.val : ℝ)) *
                (((n - 1).factorial : ℝ) * (hermiteEntry M n k j : ℝ)) -
              ((n - 1).factorial : ℝ) * (hermiteEntry M n k 0 : ℝ))
            = (Real.exp (j.val : ℝ) * Real.exp (-(j.val : ℝ))) *
                (((n - 1).factorial : ℝ) * (hermiteEntry M n k j : ℝ)) -
              Real.exp (j.val : ℝ) *
                (((n - 1).factorial : ℝ) * (hermiteEntry M n k 0 : ℝ)) := by ring
          _ = 1 * (((n - 1).factorial : ℝ) * (hermiteEntry M n k j : ℝ)) -
              Real.exp (j.val : ℝ) *
                (((n - 1).factorial : ℝ) * (hermiteEntry M n k 0 : ℝ)) := by
                rw [hexp_cancel]
          _ = ((n - 1).factorial : ℝ) *
                ((hermiteEntry M n k j : ℝ) -
                  (hermiteEntry M n k 0 : ℝ) * Real.exp (j.val : ℝ)) := by ring
      have hrhs :
          Real.exp (j.val : ℝ) *
            ((j.val : ℝ) * (-Real.exp (-c) * evalZPoly (hermitePoly M n k) c)) =
          -(j.val : ℝ) * Real.exp ((j.val : ℝ) - c) *
            evalZPoly (hermitePoly M n k) c := by
        have hexp_sub : Real.exp (j.val : ℝ) * Real.exp (-c) = Real.exp ((j.val : ℝ) - c) := by
          rw [← Real.exp_add, sub_eq_add_neg]
        calc
          Real.exp (j.val : ℝ) *
              ((j.val : ℝ) * (-Real.exp (-c) * evalZPoly (hermitePoly M n k) c))
            = -(j.val : ℝ) * (Real.exp (j.val : ℝ) * Real.exp (-c)) *
                evalZPoly (hermitePoly M n k) c := by ring
          _ = -(j.val : ℝ) * Real.exp ((j.val : ℝ) - c) *
                evalZPoly (hermitePoly M n k) c := by rw [hexp_sub]
      linarith [hmul_exp, hlhs, hrhs]
    have hj_le_M : (j.val : ℝ) ≤ (M : ℝ) :=
      Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
    have hc_le_M : c ≤ (M : ℝ) := le_trans (le_of_lt hc_lt) hj_le_M
    have hexp_le : Real.exp ((j.val : ℝ) - c) ≤ Real.exp (M : ℝ) :=
      Real.exp_le_exp.mpr (by linarith)
    have hpoly_le := abs_evalZPoly_hermitePoly_le (n := n) hM k (le_of_lt hc_gt) hc_le_M
    have habs_id := congrArg abs hmain_id
    rw [abs_mul, abs_of_pos hfact_pos, abs_mul, abs_mul, abs_neg,
        abs_of_pos h0j, abs_of_pos (Real.exp_pos _)] at habs_id
    have hprod1 : (j.val : ℝ) * Real.exp ((j.val : ℝ) - c) ≤
        (M : ℝ) * Real.exp (M : ℝ) :=
      mul_le_mul hj_le_M hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
    have hprod2 :
        (j.val : ℝ) * Real.exp ((j.val : ℝ) - c) * |evalZPoly (hermitePoly M n k) c| ≤
          (M : ℝ) * Real.exp (M : ℝ) * (((M : ℝ) ^ (M + 1)) ^ n) :=
      mul_le_mul hprod1 hpoly_le (abs_nonneg _) (by positivity)
    rw [le_div_iff₀ hfact_pos, mul_comm _ (((n - 1).factorial : ℝ))]
    linarith [habs_id, hprod2]

private theorem pow_le_factorial_add (K d : ℕ) : K ^ d ≤ (K + d).factorial := by
  induction d with
  | zero =>
    rw [pow_zero, Nat.add_zero]
    exact Nat.succ_le_of_lt (Nat.factorial_pos K)
  | succ m ih =>
    have hstep : K ≤ K + m + 1 := by omega
    calc
      K ^ (m + 1) = K ^ m * K := pow_succ K m
      _ ≤ (K + m).factorial * (K + m + 1) := Nat.mul_le_mul ih hstep
      _ = (K + m + 1).factorial := by rw [Nat.factorial_succ, Nat.mul_comm]

private theorem succ_le_two_pow (d : ℕ) : d + 1 ≤ 2 ^ d := by
  induction d with
  | zero => simp
  | succ m ih =>
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    rw [pow_succ]
    omega

/-- **Horizon Compactness of `expWavefront M`** (for every operator degree `M ≥ 1`):
`max_j |w_{B, j} - w_{B, 0} * (Real.exp 1)^j| → 0` unconditionally as `B → ∞`. -/
theorem expWavefront_isCompactHorizonApprox {M : ℕ} (hM : 1 ≤ M) :
    IsCompactHorizonApprox M (Real.exp 1) (expWavefront M) := by
  intro ε hε
  let A : ℝ := (M : ℝ) ^ (M + 1)
  let C : ℝ := (M : ℝ) * Real.exp (M : ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (2 * A))
  have h1_lt_K : (1 : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_left 1 (2 * A)) hK
  have h2A_le_K : 2 * A ≤ (K : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_right 1 (2 * A)) hK)
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt ((C * (A ^ (K + 1))) / ε)
  let N₁ : ℕ := K + 1 + D₀
  refine ⟨N₁ * (M + 1), fun B hB j => ?_⟩
  let n : ℕ := expScale M B
  have hdiv_ge : N₁ ≤ B / (M + 1) := by
    by_contra hlt
    have hle : B / (M + 1) + 1 ≤ N₁ := by omega
    have hmul := Nat.mul_le_mul_left (M + 1) hle
    have hmod : B % (M + 1) < M + 1 := Nat.mod_lt B (Nat.succ_pos M)
    have hdm := Nat.div_add_mod B (M + 1)
    rw [Nat.mul_comm N₁ (M + 1)] at hB
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hn_ge : N₁ ≤ n := by
    dsimp only [n, expScale]
    omega
  have hn1 : 1 ≤ n := by dsimp only [N₁] at hn_ge; omega
  let d : ℕ := n - (K + 1)
  have hd_ge : D₀ ≤ d := by dsimp only [d, N₁] at hn_ge ⊢; omega
  have hn_eq : n = K + 1 + d := by dsimp only [d, N₁] at hn_ge ⊢; omega
  have hn_sub1 : n - 1 = K + d := by omega
  have herr := hermiteEntry_approx_bound hM hn1 (expSlot M B) j
  change |(hermiteEntry M n (expSlot M B) j : ℝ) -
    (hermiteEntry M n (expSlot M B) 0 : ℝ) * (Real.exp 1) ^ j.val| < ε
  have hfact_ge : (2 : ℝ) ^ d * (A ^ d) ≤ ((n - 1).factorial : ℝ) := by
    have hnat : K ^ d ≤ (n - 1).factorial := by
      rw [hn_sub1]
      exact pow_le_factorial_add K d
    have hreal : (K : ℝ) ^ d ≤ ((n - 1).factorial : ℝ) := by exact_mod_cast hnat
    have h2A_pow : (2 * A) ^ d ≤ (K : ℝ) ^ d :=
      pow_le_pow_left₀ (by positivity) h2A_le_K d
    rw [mul_pow] at h2A_pow
    exact le_trans h2A_pow hreal
  have h2d_gt : (C * (A ^ (K + 1))) / ε < (2 : ℝ) ^ d := by
    have hd_lt : (D₀ : ℝ) < (d : ℝ) + 1 := by
      have hd_le : (D₀ : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd_ge
      linarith
    have h2_ge : (d : ℝ) + 1 ≤ (2 : ℝ) ^ d := by exact_mod_cast succ_le_two_pow d
    exact lt_of_lt_of_le (lt_trans hD₀ hd_lt) h2_ge
  have hnum_lt : C * (A ^ n) < ε * ((n - 1).factorial : ℝ) := by
    have hmul1 : C * (A ^ (K + 1)) < (2 : ℝ) ^ d * ε := (div_lt_iff₀ hε).mp h2d_gt
    have hAd_pos : 0 < A ^ d := pow_pos hA_pos d
    have hmul2 : (C * (A ^ (K + 1))) * (A ^ d) < ((2 : ℝ) ^ d * ε) * (A ^ d) :=
      mul_lt_mul_of_pos_right hmul1 hAd_pos
    have hAn : C * (A ^ n) = (C * (A ^ (K + 1))) * (A ^ d) := by
      rw [hn_eq, pow_add]
      ring
    have hrhs_le : ((2 : ℝ) ^ d * ε) * (A ^ d) ≤ ε * ((n - 1).factorial : ℝ) := by
      have heq : ((2 : ℝ) ^ d * ε) * (A ^ d) = ε * ((2 : ℝ) ^ d * (A ^ d)) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hfact_ge (le_of_lt hε)
    linarith [hAn, hmul2, hrhs_le]
  have hfact_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (n - 1))
  have hquot_lt : (C * (A ^ n)) / ((n - 1).factorial : ℝ) < ε :=
    (div_lt_iff₀ hfact_pos).mpr (by linarith [hnum_lt])
  exact lt_of_le_of_lt herr hquot_lt

/-! ### 3. Main Classical Irrationality & Transcendence Theorems for `e` -/

/-- **Irrationality of `e`** directly from Degree-`1` Persistent Exterior Flux (`M = 1`). -/
theorem irrational_exp_one : Irrational (Real.exp 1) :=
  irrational_of_persistent_flux_one
    (expWavefront_isCompactHorizonApprox Nat.one_pos)
    (expWavefront_hasPersistentFlux 1)

/-- **Main Theorem (Pole III of the Horizon Trichotomy — Classical Transcendence of `e`)**:
Because `expWavefront M` sustains `IsCompactHorizonApprox M` and `HasPersistentFlux M` at every
operator degree `M ≥ 1`, `Real.exp 1` is **classically transcendental over `ℚ`**! -/
theorem transcendental_exp_one : Transcendental ℚ (Real.exp 1) := by
  apply transcendental_of_persistent_exteriorFlux (Real.exp 1)
  intro M hM
  exact ⟨expWavefront M,
    expWavefront_isCompactHorizonApprox hM,
    expWavefront_hasPersistentFlux M⟩

/-- **Constructive Triad Emergence Corollary**:
The purely rational budget-driven Euler base `dE B = (1 + 1/B)^B` converges unconditionally
as `B → ∞` to a limit `e_∞ ∈ ℝ` (`Real.exp 1`) that is transcendental over `ℚ`. -/
theorem tendsto_dE_transcendental_limit :
    ∃ e_inf : ℝ,
      Tendsto (fun B : ℕ => ((Valuation.dE B : ℚ) : ℝ)) atTop (nhds e_inf) ∧
      Transcendental ℚ e_inf :=
  ⟨Real.exp 1, tendsto_dE_exp_one, transcendental_exp_one⟩

end Bridge

end ConstructiveContinuum
