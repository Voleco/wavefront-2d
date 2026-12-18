/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Valuation.HarmonicCocycle
public import ConstructiveContinuum.Bridge.RealLogBridge
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Bridge to Classical `Real.eulerMascheroniConstant` (`RealEulerGammaBridge`)

File path: `ConstructiveContinuum/Bridge/RealEulerGammaBridge.lean`

**Architectural Isolation Notice**: Living inside `Bridge/`, this module connects the purely
rational 2D harmonic 2-cocycle `harmonicCocycle x w` and diagonal constant `dEulerGamma B`
(`Valuation/HarmonicCocycle.lean`) to Mathlib's `Real.eulerMascheroniConstant` (`γ`) without
invoking derivatives or Euler--Maclaurin integration:

1. **Alignment & Residual Limit (`tendsto_trapH_sub_log`)**:
   Aligns `Valuation.harmonicH` with Mathlib's `harmonic` and proves
   `(trapH n : ℝ) - Real.log n → Real.eulerMascheroniConstant` as `n → ∞`.
2. **2D Scaling & Diagonal Convergence (`tendsto_harmonicCocycle_scale`, `tendsto_dEulerGamma`)**:
   Proves `γ(Mx, Mw) → γ` as `M → ∞` and `dEulerGamma B → γ` as `B → ∞`, plus fixed-resolution
   convergence `γ(B, m) → trapH m - Real.log m`.
3. **Derivative-Free `1/12` & `1/120` Bernoulli Sandwiches (`trapH_sub_log_bernoulli_bounds`)**:
   Via dyadic `2^R` telescoping (`1/16 = (1/12)(1 - 1/4)` and `1/128 = (1/120)(1 - 1/16)`), proves
   `1/(12 n²) - 1/(120 n⁴) ≤ γ - (trapH n - ln n) ≤ 1/(12 n²)` for all `n ≥ 1`.
4. **Strict Rational Dedekind Bounds (`dEulerGamma_strict_bounds`, `harmonicCocycle_real_bounds`)**:
   * Global quasi-morphism bound: `1/2 ≤ γ(x, w) < γ` for all `x, w ≥ 1`;
   * Strict rational Dedekind interval for every finite budget `B ≥ 1`:
     `dEulerGamma B < γ < dEulerGamma B + (2 * B² - 1) / (12 * B⁴)`
     and refined lower bound `dEulerGamma B + (2 * B² - 1) / (12 * B⁴) - 1 / (60 * B⁴) ≤ γ`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Bridge

open Filter Topology
open _root_.ConstructiveContinuum.Valuation

/-! ### 1. Alignment with Mathlib `harmonic` and Convergence of `trapH n - ln n` -/

/-- Exact agreement between `Valuation.harmonicH` and Mathlib's `harmonic : ℕ → ℚ`. -/
theorem harmonicH_eq_harmonic (n : ℕ) : harmonicH n = harmonic n := by
  induction n with
  | zero => rw [harmonicH_zero, harmonic_zero]
  | succ m ih =>
    rw [harmonicH_succ, harmonic_succ, ih]
    push_cast
    rw [one_div]

private theorem tendsto_one_div_two_nat_zero :
    Tendsto (fun n : ℕ => 1 / (2 * (n : ℝ))) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  refine ⟨M + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hpos : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
  have h1 : 1 / (2 * (n : ℝ)) < 1 / (n : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hn_pos, one_mul, one_mul]
    linarith
  have hMn : (M : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : M < n)
  have h2 : 1 / (n : ℝ) < ε := by
    have hm : 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp (lt_trans hM hMn)
    rw [div_lt_iff₀ hn_pos, mul_comm]
    exact hm
  linarith [h1, h2]

/-- **Trapezoidal Euler--Mascheroni Limit**:
`((trapH n : ℚ) : ℝ) - Real.log n → Real.eulerMascheroniConstant` as `n → ∞`. -/
theorem tendsto_trapH_sub_log :
    Tendsto (fun n : ℕ => ((trapH n : ℚ) : ℝ) - Real.log (n : ℝ))
      atTop (nhds Real.eulerMascheroniConstant) := by
  have hsub := Real.tendsto_harmonic_sub_log.sub tendsto_one_div_two_nat_zero
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [trapH_eq_harmonicH_sub hn, harmonicH_eq_harmonic]
  push_cast
  ring

/-! ### 2. Convergence of `harmonicCocycle` and Diagonal Constant `dEulerGamma` -/

private theorem tendsto_mul_const_atTop {x : ℕ} (hx : 1 ≤ x) :
    Tendsto (fun M : ℕ => M * x) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro N
  refine Filter.eventually_atTop.mpr ⟨N, fun M hM => ?_⟩
  calc
    N ≤ M := hM
    _ = M * 1 := (Nat.mul_one M).symm
    _ ≤ M * x := Nat.mul_le_mul_left M hx

private theorem tendsto_prod_scale_atTop {x w : ℕ} (hx : 1 ≤ x) (hw : 1 ≤ w) :
    Tendsto (fun M : ℕ => (M * x) * (M * w)) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro N
  refine Filter.eventually_atTop.mpr ⟨max N 1, fun M hM => ?_⟩
  have hMN : N ≤ M := le_trans (le_max_left _ _) hM
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
  have hMw1 : 1 ≤ M * w := Nat.mul_pos hM1 hw
  calc
    N ≤ M := hMN
    _ = M * 1 := (Nat.mul_one M).symm
    _ ≤ M * x := Nat.mul_le_mul_left M hx
    _ = (M * x) * 1 := (Nat.mul_one _).symm
    _ ≤ (M * x) * (M * w) := Nat.mul_le_mul_left _ hMw1

/-- **Exact Real Residual Decomposition of `harmonicCocycle`**:
Because `ln(x * w) = ln x + ln w`, for all `x, w ≥ 1` we have identically
`γ(x, w) = (trapH x - ln x) + (trapH w - ln w) - (trapH (x * w) - ln (x * w))`. -/
theorem harmonicCocycle_eq_trapH_sub_log {x w : ℕ} (hx : 1 ≤ x) (hw : 1 ≤ w) :
    ((harmonicCocycle x w : ℚ) : ℝ) =
      (((trapH x : ℚ) : ℝ) - Real.log (x : ℝ)) +
        (((trapH w : ℚ) : ℝ) - Real.log (w : ℝ)) -
        (((trapH (x * w) : ℚ) : ℝ) - Real.log (((x * w : ℕ) : ℝ))) := by
  rw [harmonicCocycle_of_pos hx hw]
  have hx0 : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw0 : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((x * w : ℕ) : ℝ) = (x : ℝ) * (w : ℝ) := by push_cast; rfl
  rw [hcast, Real.log_mul hx0 hw0]
  push_cast
  ring

/-- **2D Ray Convergence**: For any fixed `x, w ≥ 1`, `γ(Mx, Mw) → γ` as `M → ∞`. -/
theorem tendsto_harmonicCocycle_scale {x w : ℕ} (hx : 1 ≤ x) (hw : 1 ≤ w) :
    Tendsto (fun M : ℕ => ((harmonicCocycle (M * x) (M * w) : ℚ) : ℝ))
      atTop (nhds Real.eulerMascheroniConstant) := by
  let res : ℕ → ℝ := fun n => ((trapH n : ℚ) : ℝ) - Real.log (n : ℝ)
  have h1 : Tendsto (fun M => res (M * x)) atTop (nhds Real.eulerMascheroniConstant) :=
    tendsto_trapH_sub_log.comp (tendsto_mul_const_atTop hx)
  have h2 : Tendsto (fun M => res (M * w)) atTop (nhds Real.eulerMascheroniConstant) :=
    tendsto_trapH_sub_log.comp (tendsto_mul_const_atTop hw)
  have h3 : Tendsto (fun M => res ((M * x) * (M * w))) atTop (nhds Real.eulerMascheroniConstant) :=
    tendsto_trapH_sub_log.comp (tendsto_prod_scale_atTop hx hw)
  have hcomb := (h1.add h2).sub h3
  have hlim_eq : Real.eulerMascheroniConstant + Real.eulerMascheroniConstant -
      Real.eulerMascheroniConstant = Real.eulerMascheroniConstant := by ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  exact (harmonicCocycle_eq_trapH_sub_log (Nat.mul_pos hM hx) (Nat.mul_pos hM hw)).symm

/-- **Unconditional Convergence of `dEulerGamma B`** (`γ̃_B → γ` as `B → ∞`). -/
theorem tendsto_dEulerGamma :
    Tendsto (fun B : ℕ => ((dEulerGamma B : ℚ) : ℝ))
      atTop (nhds Real.eulerMascheroniConstant) := by
  have h := tendsto_harmonicCocycle_scale Nat.one_pos Nat.one_pos
  refine h.congr ?_
  intro B
  simp [dEulerGamma]

/-- **Fixed-Resolution Horizon Limit**:
At fixed `m ≥ 1`, `γ(B, m) → trapH m - Real.log m` as `B → ∞`. -/
theorem tendsto_harmonicCocycle_fixed_right {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun B : ℕ => ((harmonicCocycle B m : ℚ) : ℝ))
      atTop (nhds (((trapH m : ℚ) : ℝ) - Real.log (m : ℝ))) := by
  let res : ℕ → ℝ := fun n => ((trapH n : ℚ) : ℝ) - Real.log (n : ℝ)
  have h1 : Tendsto res atTop (nhds Real.eulerMascheroniConstant) := tendsto_trapH_sub_log
  have h3 : Tendsto (fun B => res (B * m)) atTop (nhds Real.eulerMascheroniConstant) :=
    tendsto_trapH_sub_log.comp (tendsto_mul_const_atTop hm)
  have hcomb :=
    (h1.add (tendsto_const_nhds (x := ((trapH m : ℚ) : ℝ) - Real.log (m : ℝ)))).sub h3
  have hlim_eq : Real.eulerMascheroniConstant + (((trapH m : ℚ) : ℝ) - Real.log (m : ℝ)) -
      Real.eulerMascheroniConstant = ((trapH m : ℚ) : ℝ) - Real.log (m : ℝ) := by ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with B hB
  exact (harmonicCocycle_eq_trapH_sub_log hB hm).symm

/-! ### 3. Derivative-Free `1/12` & `1/120` Bernoulli Bounds via Dyadic Telescoping -/

/-- Exact rational two-sided bounds on single-step doubling `k ↦ [2k, 2k+2)` (`k ≥ 1`):
`(1/16)(1/k² - 1/(k+1)²) - (1/128)(1/k⁴ - 1/(k+1)⁴) < trapStep k - trapSum (2k) (2(k+1))`
`< (1/16)(1/k² - 1/(k+1)²)`. -/
theorem trapStep_sub_double_bounds {k : ℕ} (hk : 1 ≤ k) :
    (1 / 16 : ℚ) * (1 / ((k : ℚ) ^ 2) - 1 / ((((k + 1 : ℕ) : ℚ) ^ 2))) -
        (1 / 128 : ℚ) * (1 / ((k : ℚ) ^ 4) - 1 / ((((k + 1 : ℕ) : ℚ) ^ 4))) <
      trapStep k - trapSum (2 * k) (2 * (k + 1)) ∧
    trapStep k - trapSum (2 * k) (2 * (k + 1)) <
      (1 / 16 : ℚ) * (1 / ((k : ℚ) ^ 2) - 1 / ((((k + 1 : ℕ) : ℚ) ^ 2))) := by
  have hsub_len : 2 * (k + 1) - 2 * k = 2 := by omega
  have hts : trapSum (2 * k) (2 * (k + 1)) = trapStep (2 * k) + trapStep (2 * k + 1) := by
    unfold trapSum intervalSum
    rw [hsub_len, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
        Nat.add_zero, _root_.zero_add]
  rw [hts]
  have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  have hk0 : (k : ℚ) ≠ 0 := ne_of_gt hk_pos
  have hc1 : (((k + 1 : ℕ) : ℚ)) = (k : ℚ) + 1 := by push_cast; ring
  have hc2 : (((2 * k : ℕ) : ℚ)) = 2 * (k : ℚ) := by push_cast; ring
  have hc3 : (((2 * k + 1 : ℕ) : ℚ)) = 2 * (k : ℚ) + 1 := by push_cast; ring
  have hc4 : (((2 * k + 1 + 1 : ℕ) : ℚ)) = 2 * ((k : ℚ) + 1) := by push_cast; ring
  have hstep_diff :
      trapStep k - (trapStep (2 * k) + trapStep (2 * k + 1)) =
        1 / (4 * (k : ℚ) * ((k : ℚ) + 1) * (2 * (k : ℚ) + 1)) := by
    unfold trapStep
    rw [hc1, hc2, hc3, hc4]
    field_simp [hk0]
    ring
  rw [hstep_diff, hc1]
  constructor
  · have hlo_id :
        1 / (4 * (k : ℚ) * ((k : ℚ) + 1) * (2 * (k : ℚ) + 1)) -
          ((1 / 16 : ℚ) * (1 / ((k : ℚ) ^ 2) - 1 / (((k : ℚ) + 1) ^ 2)) -
            (1 / 128 : ℚ) * (1 / ((k : ℚ) ^ 4) - 1 / (((k : ℚ) + 1) ^ 4))) =
        (6 * (k : ℚ) * ((k : ℚ) + 1) + 1) /
          (128 * ((k : ℚ) ^ 4) * (((k : ℚ) + 1) ^ 4) * (2 * (k : ℚ) + 1)) := by
      field_simp [hk0]
      ring
    have hpos : (0 : ℚ) <
        (6 * (k : ℚ) * ((k : ℚ) + 1) + 1) /
          (128 * ((k : ℚ) ^ 4) * (((k : ℚ) + 1) ^ 4) * (2 * (k : ℚ) + 1)) := by
      positivity
    linarith [hlo_id, hpos]
  · have hhi_id :
        (1 / 16 : ℚ) * (1 / ((k : ℚ) ^ 2) - 1 / (((k : ℚ) + 1) ^ 2)) -
          1 / (4 * (k : ℚ) * ((k : ℚ) + 1) * (2 * (k : ℚ) + 1)) =
        1 / (16 * ((k : ℚ) ^ 2) * (((k : ℚ) + 1) ^ 2) * (2 * (k : ℚ) + 1)) := by
      field_simp [hk0]
      ring
    have hpos : (0 : ℚ) <
        1 / (16 * ((k : ℚ) ^ 2) * (((k : ℚ) + 1) ^ 2) * (2 * (k : ℚ) + 1)) := by
      positivity
    linarith [hhi_id, hpos]

/-- Interval doubling strict upper bound (`a ≥ 2`):
`trapSum n (a * n) - trapSum (2 * n) (2 * (a * n)) < (1/16) * (1/n² - 1/(a*n)²)`. -/
theorem trapSum_double_sub_lt {n a : ℕ} (hn : 1 ≤ n) (ha : 2 ≤ a) :
    trapSum n (a * n) - trapSum (2 * n) (2 * (a * n)) <
      (1 / 16 : ℚ) * (1 / ((n : ℚ) ^ 2) - 1 / ((((a * n : ℕ) : ℚ) ^ 2))) := by
  have hlt : n < a * n := by
    calc
      n = 1 * n := (Nat.one_mul n).symm
      _ < 2 * n := by omega
      _ ≤ a * n := Nat.mul_le_mul_right n ha
  have hdecomp :
      trapSum n (a * n) - trapSum (2 * n) (2 * (a * n)) =
        intervalSum (fun k => trapStep k - trapSum (2 * k) (2 * (k + 1))) n (a * n) := by
    unfold trapSum
    rw [intervalSum_mul_block (le_of_lt hlt) 2 trapStep, ← intervalSum_sub_eq]
  have htele :
      intervalSum
          (fun k => (1 / 16 : ℚ) * (1 / ((k : ℚ) ^ 2) - 1 / ((((k + 1 : ℕ) : ℚ) ^ 2))))
          n (a * n) =
        (1 / 16 : ℚ) * (1 / ((n : ℚ) ^ 2) - 1 / ((((a * n : ℕ) : ℚ) ^ 2))) := by
    rw [intervalSum_mul_const,
        intervalSum_sub_telescope (le_of_lt hlt) (fun k => 1 / ((k : ℚ) ^ 2))]
  rw [hdecomp, ← htele]
  exact intervalSum_lt_intervalSum hlt fun k hk _ =>
    (trapStep_sub_double_bounds (le_trans hn hk)).2

/-- Dyadic `2^R` lower-bound telescoping identity in `ℚ`:
`trapSum n (a * n) - trapSum (2^R * n) (2^R * (a * n))` is bounded below by
`(1/12)(1 - 1/4^R)(1/n² - 1/(an)²) - (1/120)(1 - 1/16^R)(1/n⁴ - 1/(an)⁴)`. -/
theorem trapSum_dyadic_lower_bound {n a : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (R : ℕ) :
    (1 / 12 : ℚ) * (1 - 1 / (((4 ^ R : ℕ) : ℚ))) *
        (1 / ((n : ℚ) ^ 2) - 1 / ((((a * n : ℕ) : ℚ) ^ 2))) -
      (1 / 120 : ℚ) * (1 - 1 / (((16 ^ R : ℕ) : ℚ))) *
        (1 / ((n : ℚ) ^ 4) - 1 / ((((a * n : ℕ) : ℚ) ^ 4))) ≤
      trapSum n (a * n) - trapSum (2 ^ R * n) (2 ^ R * (a * n)) := by
  have hle_na : n ≤ a * n := by
    calc n = 1 * n := (Nat.one_mul n).symm
    _ ≤ a * n := Nat.mul_le_mul_right n ha
  have hone_step : ∀ m : ℕ, 1 ≤ m →
      (1 / 16 : ℚ) * (1 / ((m : ℚ) ^ 2) - 1 / ((((a * m : ℕ) : ℚ) ^ 2))) -
          (1 / 128 : ℚ) * (1 / ((m : ℚ) ^ 4) - 1 / ((((a * m : ℕ) : ℚ) ^ 4))) ≤
        trapSum m (a * m) - trapSum (2 * m) (2 * (a * m)) := by
    intro m hm
    have hle_ma : m ≤ a * m := by
      calc m = 1 * m := (Nat.one_mul m).symm
      _ ≤ a * m := Nat.mul_le_mul_right m ha
    have hdecomp :
        trapSum m (a * m) - trapSum (2 * m) (2 * (a * m)) =
          intervalSum (fun k => trapStep k - trapSum (2 * k) (2 * (k + 1))) m (a * m) := by
      unfold trapSum
      rw [intervalSum_mul_block hle_ma 2 trapStep, ← intervalSum_sub_eq]
    have htele :
        intervalSum
            (fun k =>
              (1 / 16 : ℚ) * (1 / ((k : ℚ) ^ 2) - 1 / ((((k + 1 : ℕ) : ℚ) ^ 2))) -
                (1 / 128 : ℚ) * (1 / ((k : ℚ) ^ 4) - 1 / ((((k + 1 : ℕ) : ℚ) ^ 4))))
            m (a * m) =
          (1 / 16 : ℚ) * (1 / ((m : ℚ) ^ 2) - 1 / ((((a * m : ℕ) : ℚ) ^ 2))) -
            (1 / 128 : ℚ) * (1 / ((m : ℚ) ^ 4) - 1 / ((((a * m : ℕ) : ℚ) ^ 4))) := by
      rw [intervalSum_sub_eq, intervalSum_mul_const, intervalSum_mul_const,
          intervalSum_sub_telescope hle_ma (fun k => 1 / ((k : ℚ) ^ 2)),
          intervalSum_sub_telescope hle_ma (fun k => 1 / ((k : ℚ) ^ 4))]
    rw [hdecomp, ← htele]
    exact intervalSum_le_intervalSum fun k hk _ =>
      le_of_lt (trapStep_sub_double_bounds (le_trans hm hk)).1
  induction R with
  | zero =>
    simp
  | succ r ih =>
    let m : ℕ := 2 ^ r * n
    have hm_pos : 1 ≤ m := Nat.mul_pos (Nat.one_le_pow r 2 (by decide)) hn
    have hstep := hone_step m hm_pos
    have hm_mul : a * m = 2 ^ r * (a * n) := by dsimp [m]; ring
    have h2m1 : 2 * m = 2 ^ (r + 1) * n := by dsimp [m]; ring
    have h2m2 : 2 * (a * m) = 2 ^ (r + 1) * (a * n) := by dsimp [m]; ring
    rw [h2m2, hm_mul, h2m1] at hstep
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2r0 : ((2 : ℚ) ^ r) ≠ 0 := pow_ne_zero r (by norm_num)
    have halg :
        ((1 / 12 : ℚ) * (1 - 1 / (((4 ^ r : ℕ) : ℚ))) *
            (1 / ((n : ℚ) ^ 2) - 1 / ((((a * n : ℕ) : ℚ) ^ 2))) -
          (1 / 120 : ℚ) * (1 - 1 / (((16 ^ r : ℕ) : ℚ))) *
            (1 / ((n : ℚ) ^ 4) - 1 / ((((a * n : ℕ) : ℚ) ^ 4)))) +
        ((1 / 16 : ℚ) * (1 / ((m : ℚ) ^ 2) - 1 / ((((2 ^ r * (a * n) : ℕ) : ℚ) ^ 2))) -
          (1 / 128 : ℚ) * (1 / ((m : ℚ) ^ 4) - 1 / ((((2 ^ r * (a * n) : ℕ) : ℚ) ^ 4)))) =
        (1 / 12 : ℚ) * (1 - 1 / (((4 ^ (r + 1) : ℕ) : ℚ))) *
            (1 / ((n : ℚ) ^ 2) - 1 / ((((a * n : ℕ) : ℚ) ^ 2))) -
          (1 / 120 : ℚ) * (1 - 1 / (((16 ^ (r + 1) : ℕ) : ℚ))) *
            (1 / ((n : ℚ) ^ 4) - 1 / ((((a * n : ℕ) : ℚ) ^ 4))) := by
      dsimp [m]
      have h4r : ((4 : ℚ) ^ r) = ((2 : ℚ) ^ r) ^ 2 := by
        rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul]
      have h16r : ((16 : ℚ) ^ r) = ((2 : ℚ) ^ r) ^ 4 := by
        rw [show (16 : ℚ) = 2 ^ 4 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul]
      push_cast
      rw [pow_succ (4 : ℚ) r, pow_succ (16 : ℚ) r, h4r, h16r]
      field_simp [hn0, ha0, h2r0]
      ring
    linarith [ih, hstep, halg]

private theorem tendsto_two_pow_atTop : Tendsto (fun R : ℕ => 2 ^ R) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro N
  refine Filter.eventually_atTop.mpr ⟨N, fun R hR => le_trans hR ?_⟩
  clear hR N
  induction R with
  | zero => omega
  | succ k ih =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega

/-- **Sharp `1/12` & `1/120` Sandwich on `trapSum n (a * n) - Real.log a`**:
For all `n ≥ 1` and `a ≥ 1`, passing to the continuum limit yields both the `1/12` upper bound
and the `1/12 - 1/120` 4th-order lower bound. -/
theorem trapSum_sub_log_bernoulli_bounds {n a : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) :
    (1 / 12 : ℝ) * (1 / ((n : ℝ) ^ 2) - 1 / ((((a * n : ℕ) : ℝ) ^ 2))) -
        (1 / 120 : ℝ) * (1 / ((n : ℝ) ^ 4) - 1 / ((((a * n : ℕ) : ℝ) ^ 4))) ≤
      ((trapSum n (a * n) : ℚ) : ℝ) - Real.log (a : ℝ) ∧
    ((trapSum n (a * n) : ℚ) : ℝ) - Real.log (a : ℝ) ≤
      (1 / 12 : ℝ) * (1 / ((n : ℝ) ^ 2) - 1 / ((((a * n : ℕ) : ℝ) ^ 2))) := by
  constructor
  · have hdyad_log :
        Tendsto (fun R : ℕ => ((trapSum (2 ^ R * n) (2 ^ R * (a * n)) : ℚ) : ℝ))
          atTop (nhds (Real.log (a : ℝ))) := by
      have hcomp := (tendsto_trapSum_mul_log hn ha).comp tendsto_two_pow_atTop
      refine hcomp.congr fun R => ?_
      dsimp only [Function.comp_apply]
      have hmul : a * 2 ^ R * n = 2 ^ R * (a * n) := by ring
      rw [hmul]
    have h4_zero : Tendsto (fun R : ℕ => 1 / (((4 ^ R : ℕ) : ℝ))) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
      refine ⟨M + 1, fun R hR => ?_⟩
      have hpow_ge : M + 1 ≤ 4 ^ R := by
        calc M + 1 ≤ R := hR
        _ ≤ 2 ^ R := by
          clear hR; induction R with
          | zero => omega
          | succ k ih => rw [Nat.pow_succ]; have := Nat.one_le_pow k 2 (by decide); omega
        _ ≤ 4 ^ R := Nat.pow_le_pow_left (by decide) R
      have hpos : (0 : ℝ) < ((4 ^ R : ℕ) : ℝ) := by positivity
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos zero_lt_one hpos)]
      have hMR : (M : ℝ) < ((4 ^ R : ℕ) : ℝ) := by exact_mod_cast (by omega : M < 4 ^ R)
      have hm : 1 < ((4 ^ R : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp (lt_trans hM hMR)
      rwa [div_lt_iff₀ hpos, mul_comm]
    have h16_zero : Tendsto (fun R : ℕ => 1 / (((16 ^ R : ℕ) : ℝ))) atTop (nhds 0) := by
      have hsq := h4_zero.mul h4_zero
      rw [mul_zero] at hsq
      refine hsq.congr fun R => ?_
      have h16 : (16 ^ R : ℕ) = (4 ^ R) * (4 ^ R) := by rw [← Nat.mul_pow]
      rw [h16]
      push_cast
      ring
    let c2 : ℝ := 1 / ((n : ℝ) ^ 2) - 1 / ((((a * n : ℕ) : ℝ) ^ 2))
    let c4 : ℝ := 1 / ((n : ℝ) ^ 4) - 1 / ((((a * n : ℕ) : ℝ) ^ 4))
    have hrhs_lim :
        Tendsto (fun R : ℕ =>
          (((trapSum n (a * n) - trapSum (2 ^ R * n) (2 ^ R * (a * n)) : ℚ) : ℝ)) -
            ((1 / 12 : ℝ) * (1 - 1 / (((4 ^ R : ℕ) : ℝ))) * c2 -
             (1 / 120 : ℝ) * (1 - 1 / (((16 ^ R : ℕ) : ℝ))) * c4))
          atTop
          (nhds ((((trapSum n (a * n) : ℚ) : ℝ) - Real.log (a : ℝ)) -
            ((1 / 12 : ℝ) * c2 - (1 / 120 : ℝ) * c4))) := by
      have ht1 := (tendsto_const_nhds (x := ((trapSum n (a * n) : ℚ) : ℝ))).sub hdyad_log
      have ht4 :=
        (((tendsto_const_nhds (x := (1 : ℝ))).sub h4_zero).const_mul (1 / 12 : ℝ)).mul_const c2
      have ht16 :=
        (((tendsto_const_nhds (x := (1 : ℝ))).sub h16_zero).const_mul (1 / 120 : ℝ)).mul_const c4
      simpa [sub_zero, one_mul, Rat.cast_sub] using ht1.sub (ht4.sub ht16)
    have hnn : 0 ≤ (((trapSum n (a * n) : ℚ) : ℝ) - Real.log (a : ℝ)) -
        ((1 / 12 : ℝ) * c2 - (1 / 120 : ℝ) * c4) := by
      refine const_le_of_tendsto hrhs_lim ?_
      filter_upwards with R
      have hq := trapSum_dyadic_lower_bound hn ha R
      have hr : ((0 : ℚ) : ℝ) ≤
          (((trapSum n (a * n) - trapSum (2 ^ R * n) (2 ^ R * (a * n)) -
            ((1 / 12 : ℚ) * (1 - 1 / (((4 ^ R : ℕ) : ℚ))) *
                (1 / ((n : ℚ) ^ 2) - 1 / ((((a * n : ℕ) : ℚ) ^ 2))) -
              (1 / 120 : ℚ) * (1 - 1 / (((16 ^ R : ℕ) : ℚ))) *
                (1 / ((n : ℚ) ^ 4) - 1 / ((((a * n : ℕ) : ℚ) ^ 4)))) : ℚ) : ℝ)) := by
        exact_mod_cast sub_nonneg.mpr hq
      dsimp [c2, c4]
      push_cast at hr ⊢
      linarith [hr]
    linarith [hnn]
  · have hlim :
        Tendsto (fun m : ℕ => ((trapSum n (a * n) : ℚ) : ℝ) -
            ((trapSum (m * n) (a * m * n) : ℚ) : ℝ))
          atTop (nhds (((trapSum n (a * n) : ℚ) : ℝ) - Real.log (a : ℝ))) :=
      tendsto_const_nhds.sub (tendsto_trapSum_mul_log hn ha)
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hq := (trapSum_scale_bounds_twelfth hn hm ha).2
    have hfac : 1 - 1 / ((m : ℚ) ^ 2) ≤ 1 := by
      have hp : (0 : ℚ) ≤ 1 / ((m : ℚ) ^ 2) := by positivity
      linarith
    have hdiff_nn : (0 : ℚ) ≤ 1 / ((n : ℚ) ^ 2) - 1 / ((((a * n : ℕ) : ℚ) ^ 2)) := by
      have hle_sq : ((n : ℚ) ^ 2) ≤ (((a * n : ℕ) : ℚ) ^ 2) := by
        have hle_n : (n : ℚ) ≤ ((a * n : ℕ) : ℚ) :=
          Nat.cast_le.mpr (by calc n = 1 * n := (Nat.one_mul n).symm
            _ ≤ a * n := Nat.mul_le_mul_right n ha)
        nlinarith [hle_n, (by positivity : (0 : ℚ) ≤ (n : ℚ))]
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one (by positivity) hle_sq)
    have hq' : trapSum n (a * n) - trapSum (m * n) (a * m * n) ≤
        (1 / 12 : ℚ) * (1 / ((n : ℚ) ^ 2) - 1 / ((((a * n : ℕ) : ℚ) ^ 2))) := by
      have hmul : m * (a * n) = a * m * n := by ring
      rw [hmul] at hq
      nlinarith [hq, hfac, hdiff_nn]
    have hr : ((trapSum n (a * n) - trapSum (m * n) (a * m * n) : ℚ) : ℝ) ≤
        (((1 / 12 : ℚ) * (1 / ((n : ℚ) ^ 2) - 1 / ((((a * n : ℕ) : ℚ) ^ 2))) : ℚ) : ℝ) := by
      exact_mod_cast hq'
    push_cast at hr ⊢
    exact hr

/-- **1D Bernoulli Sandwich on `γ - (trapH n - Real.log n)`**:
For all `n ≥ 1`, `1/(12 n²) - 1/(120 n⁴) ≤ γ - (trapH n - ln n) ≤ 1/(12 n²)`. -/
theorem trapH_sub_log_bernoulli_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / (12 * ((n : ℝ) ^ 2)) - 1 / (120 * ((n : ℝ) ^ 4)) ≤
        Real.eulerMascheroniConstant - (((trapH n : ℚ) : ℝ) - Real.log (n : ℝ)) ∧
      Real.eulerMascheroniConstant - (((trapH n : ℚ) : ℝ) - Real.log (n : ℝ)) ≤
        1 / (12 * ((n : ℝ) ^ 2)) := by
  have hstep_id : ∀ a : ℕ, 1 ≤ a →
      (((trapH (a * n) : ℚ) : ℝ) - Real.log (((a * n : ℕ) : ℝ))) -
        (((trapH n : ℚ) : ℝ) - Real.log (n : ℝ)) =
      ((trapSum n (a * n) : ℚ) : ℝ) - Real.log (a : ℝ) := by
    intro a ha
    have hsh := shoelaceLog_eq_trapH_sub hn ha
    rw [shoelaceLog_of_pos hn ha] at hsh
    have hr := congrArg (fun q : ℚ => (q : ℝ)) hsh
    push_cast at hr
    have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc : ((a * n : ℕ) : ℝ) = (a : ℝ) * (n : ℝ) := by push_cast; rfl
    rw [hc, Real.log_mul ha0 hn0]
    linarith [hr]
  have han_lim :
      Tendsto (fun a : ℕ =>
        (((trapH (a * n) : ℚ) : ℝ) - Real.log (((a * n : ℕ) : ℝ))) -
          (((trapH n : ℚ) : ℝ) - Real.log (n : ℝ)))
        atTop (nhds (Real.eulerMascheroniConstant - (((trapH n : ℚ) : ℝ) - Real.log (n : ℝ)))) :=
    (tendsto_trapH_sub_log.comp (tendsto_mul_const_atTop hn)).sub tendsto_const_nhds
  have hinv_sq : Tendsto (fun a : ℕ => 1 / ((((a * n : ℕ) : ℝ) ^ 2))) atTop (nhds 0) := by
    have h8 := tendsto_div_eight_sq_zero 8
    refine (h8.comp (tendsto_mul_const_atTop hn)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with a ha
    dsimp only [Function.comp_apply]
    have hpos : (((a * n : ℕ) : ℝ) ^ 2) ≠ 0 := by positivity
    field_simp [hpos]
  have hinv_4 : Tendsto (fun a : ℕ => 1 / ((((a * n : ℕ) : ℝ) ^ 4))) atTop (nhds 0) := by
    have hsq := hinv_sq.mul hinv_sq
    rw [mul_zero] at hsq
    refine hsq.congr fun a => by ring
  constructor
  · have hlo_lim :
        Tendsto (fun a : ℕ =>
          ((((trapH (a * n) : ℚ) : ℝ) - Real.log (((a * n : ℕ) : ℝ))) -
            (((trapH n : ℚ) : ℝ) - Real.log (n : ℝ))) -
          ((1 / 12 : ℝ) * (1 / ((n : ℝ) ^ 2) - 1 / ((((a * n : ℕ) : ℝ) ^ 2))) -
            (1 / 120 : ℝ) * (1 / ((n : ℝ) ^ 4) - 1 / ((((a * n : ℕ) : ℝ) ^ 4)))))
          atTop
          (nhds ((Real.eulerMascheroniConstant - (((trapH n : ℚ) : ℝ) - Real.log (n : ℝ))) -
            ((1 / 12 : ℝ) * (1 / ((n : ℝ) ^ 2)) - (1 / 120 : ℝ) * (1 / ((n : ℝ) ^ 4))))) := by
      have ht2 :=
        ((tendsto_const_nhds (x := 1 / ((n : ℝ) ^ 2))).sub hinv_sq).const_mul (1 / 12 : ℝ)
      have ht4 :=
        ((tendsto_const_nhds (x := 1 / ((n : ℝ) ^ 4))).sub hinv_4).const_mul (1 / 120 : ℝ)
      simpa [sub_zero] using han_lim.sub (ht2.sub ht4)
    have hnn : 0 ≤ (Real.eulerMascheroniConstant - (((trapH n : ℚ) : ℝ) - Real.log (n : ℝ))) -
        ((1 / 12 : ℝ) * (1 / ((n : ℝ) ^ 2)) - (1 / 120 : ℝ) * (1 / ((n : ℝ) ^ 4))) := by
      refine const_le_of_tendsto hlo_lim ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with a ha
      rw [hstep_id a ha]
      linarith [(trapSum_sub_log_bernoulli_bounds hn ha).1]
    linarith [hnn, show (1 / 12 : ℝ) * (1 / ((n : ℝ) ^ 2)) = 1 / (12 * ((n : ℝ) ^ 2)) by ring,
      show (1 / 120 : ℝ) * (1 / ((n : ℝ) ^ 4)) = 1 / (120 * ((n : ℝ) ^ 4)) by ring]
  · refine le_of_tendsto han_lim ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with a ha
    rw [hstep_id a ha]
    have hub := (trapSum_sub_log_bernoulli_bounds hn ha).2
    have hpos : (0 : ℝ) ≤ 1 / ((((a * n : ℕ) : ℝ) ^ 2)) := by positivity
    linarith [hub, hpos,
      show (1 / 12 : ℝ) * (1 / ((n : ℝ) ^ 2)) = 1 / (12 * ((n : ℝ) ^ 2)) by ring]

/-! ### 4. Global Quasi-Morphism Bounds & Strict Rational Dedekind Intervals for `γ` -/

/-- Upper rational Dedekind bound `dEulerGamma B + (2 * B² - 1) / (12 * B⁴)`. -/
def dEulerGammaUpper (B : ℕ) : ℚ :=
  dEulerGamma B + (2 * ((B : ℚ) ^ 2) - 1) / (12 * ((B : ℚ) ^ 4))

/-- Purely rational strict contraction `dEulerGammaUpper (2 * B) < dEulerGammaUpper B` (`B ≥ 1`). -/
theorem dEulerGammaUpper_double_lt {B : ℕ} (hB : 1 ≤ B) :
    dEulerGammaUpper (2 * B) < dEulerGammaUpper B := by
  have h2B : 1 ≤ 2 * B := by omega
  have hB2 : 1 ≤ B * B := Nat.mul_pos hB hB
  have hdecomp :
      dEulerGamma (2 * B) - dEulerGamma B =
        (trapSum B (2 * B) - trapSum (B * B) (B * (2 * B))) +
          (trapSum B (2 * B) - trapSum (2 * B) (2 * (2 * B))) +
          (trapSum (2 * B) (2 * (2 * B)) - trapSum (B * (2 * B)) (B * (2 * (2 * B)))) := by
    have h1 := shoelaceLog_eq_trapH_sub hB (by decide : 0 < 2)
    rw [shoelaceLog_of_pos hB (by decide)] at h1
    have h2 := shoelaceLog_eq_trapH_sub hB2 (by decide : 0 < 4)
    rw [shoelaceLog_of_pos hB2 (by decide)] at h2
    have h4B2 : 4 * (B * B) = (2 * B) * (2 * B) := by ring
    have hB4B : B * (2 * (2 * B)) = (2 * B) * (2 * B) := by ring
    rw [h4B2] at h2
    have hle1 : B * B ≤ B * (2 * B) := Nat.mul_le_mul_left B (by omega)
    have hle2 :
      B * (2 * B) ≤ (2 * B) * (2 * B) := by rw [← hB4B]; exact Nat.mul_le_mul_left B (by omega)
    have hadj : trapSum (B * B) ((2 * B) * (2 * B)) =
        trapSum (B * B) (B * (2 * B)) + trapSum (B * (2 * B)) (B * (2 * (2 * B))) := by
      unfold trapSum
      rw [← intervalSum_add_adjacent hle1 hle2 trapStep, hB4B]
    rw [dEulerGamma_of_pos h2B, dEulerGamma_of_pos hB]
    linarith [h1, h2, hadj]
  have hb1 := (trapSum_scale_bounds_twelfth hB hB (by decide : 1 ≤ 2)).2
  have hb2 := trapSum_double_sub_lt hB (by decide : 2 ≤ 2)
  have hb3 := (trapSum_scale_bounds_twelfth h2B hB (by decide : 1 ≤ 2)).2
  have hB0 : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_id :
      (1 / 12 : ℚ) * (1 - 1 / ((B : ℚ) ^ 2)) *
          (1 / ((B : ℚ) ^ 2) - 1 / ((((2 * B : ℕ) : ℚ) ^ 2))) +
        (1 / 16 : ℚ) * (1 / ((B : ℚ) ^ 2) - 1 / ((((2 * B : ℕ) : ℚ) ^ 2))) +
        (1 / 12 : ℚ) * (1 - 1 / ((B : ℚ) ^ 2)) *
          (1 / ((((2 * B : ℕ) : ℚ) ^ 2)) - 1 / ((((2 * (2 * B) : ℕ) : ℚ) ^ 2))) =
      (2 * ((B : ℚ) ^ 2) - 1) / (12 * ((B : ℚ) ^ 4)) -
        (2 * ((((2 * B : ℕ) : ℚ) ^ 2)) - 1) / (12 * ((((2 * B : ℕ) : ℚ) ^ 4))) := by
    push_cast
    field_simp [hB0]
    ring
  unfold dEulerGammaUpper
  linarith [hdecomp, hb1, hb2, hb3, hsum_id]

/-- **2D Harmonic Cocycle Real Sandwich & Quasi-Morphism Theorem**:
For all `x, w ≥ 1`, `1/2 ≤ γ(x, w) < γ` and
`0 < γ - γ(x, w) ≤ (1/12) * (1/x² + 1/w² - 1/(xw)²)`. -/
theorem harmonicCocycle_real_bounds {x w : ℕ} (hx : 1 ≤ x) (hw : 1 ≤ w) :
    (1 / 2 : ℝ) ≤ ((harmonicCocycle x w : ℚ) : ℝ) ∧
      ((harmonicCocycle x w : ℚ) : ℝ) < Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant - ((harmonicCocycle x w : ℚ) : ℝ) ≤
        (1 / 12 : ℝ) *
          (1 / ((x : ℝ) ^ 2) + 1 / ((w : ℝ) ^ 2) - 1 / ((((x * w : ℕ) : ℝ) ^ 2))) := by
  have hlo : (1 / 2 : ℝ) ≤ ((harmonicCocycle x w : ℚ) : ℝ) := by
    have hq : ((1 / 2 : ℚ) : ℝ) ≤ ((harmonicCocycle x w : ℚ) : ℝ) :=
      Rat.cast_le.mpr (harmonicCocycle_rational_bounds hx hw).1
    simpa using hq
  have hdiff_lim :
      Tendsto (fun M : ℕ =>
        ((harmonicCocycle (M * x) (M * w) : ℚ) : ℝ) - ((harmonicCocycle x w : ℚ) : ℝ))
        atTop (nhds (Real.eulerMascheroniConstant - ((harmonicCocycle x w : ℚ) : ℝ))) :=
    (tendsto_harmonicCocycle_scale hx hw).sub tendsto_const_nhds
  have hub :
      Real.eulerMascheroniConstant - ((harmonicCocycle x w : ℚ) : ℝ) ≤
        (1 / 12 : ℝ) *
          (1 / ((x : ℝ) ^ 2) + 1 / ((w : ℝ) ^ 2) - 1 / ((((x * w : ℕ) : ℝ) ^ 2))) := by
    refine le_of_tendsto hdiff_lim ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hq := (harmonicCocycle_scale_bounds hx hw hM).2
    have hfac : 1 - 1 / ((M : ℚ) ^ 2) ≤ 1 := by
      have hp : (0 : ℚ) ≤ 1 / ((M : ℚ) ^ 2) := by positivity
      linarith
    have hcurv_nn : (0 : ℚ) ≤
        1 / ((x : ℚ) ^ 2) + 1 / ((w : ℚ) ^ 2) - 1 / ((((x * w : ℕ) : ℚ) ^ 2)) := by
      have h1_le : ((x : ℚ) ^ 2) ≤ (((x * w : ℕ) : ℚ) ^ 2) := by
        have hx_le : (x : ℚ) ≤ ((x * w : ℕ) : ℚ) :=
          Nat.cast_le.mpr (by calc x = x * 1 := (Nat.mul_one x).symm
            _ ≤ x * w := Nat.mul_le_mul_left x hw)
        nlinarith [hx_le, (by positivity : (0 : ℚ) ≤ (x : ℚ))]
      have hsub1 : (0 : ℚ) ≤ 1 / ((x : ℚ) ^ 2) - 1 / ((((x * w : ℕ) : ℚ) ^ 2)) :=
        sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one (by positivity) h1_le)
      have hw_nn : (0 : ℚ) ≤ 1 / ((w : ℚ) ^ 2) := by positivity
      linarith
    have hq' : harmonicCocycle (M * x) (M * w) - harmonicCocycle x w ≤
        (1 / 12 : ℚ) *
          (1 / ((x : ℚ) ^ 2) + 1 / ((w : ℚ) ^ 2) - 1 / ((((x * w : ℕ) : ℚ) ^ 2))) := by
      nlinarith [hq, hfac, hcurv_nn]
    have hr : (((harmonicCocycle (M * x) (M * w) - harmonicCocycle x w : ℚ)) : ℝ) ≤
        (((1 / 12 : ℚ) *
          (1 / ((x : ℚ) ^ 2) + 1 / ((w : ℚ) ^ 2) - 1 / ((((x * w : ℕ) : ℚ) ^ 2))) : ℚ) : ℝ) := by
      exact_mod_cast hq'
    push_cast at hr ⊢
    exact hr
  have hle_gamma : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      ((harmonicCocycle a b : ℚ) : ℝ) ≤ Real.eulerMascheroniConstant := by
    intro a b ha hb
    have hnn : (0 : ℝ) ≤ Real.eulerMascheroniConstant - ((harmonicCocycle a b : ℚ) : ℝ) := by
      refine const_le_of_tendsto
        ((tendsto_harmonicCocycle_scale ha hb).sub
          (tendsto_const_nhds (x := ((harmonicCocycle a b : ℚ) : ℝ)))) ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hq := (harmonicCocycle_scale_bounds ha hb hM).1
      have hr : (0 : ℝ) ≤
          (((harmonicCocycle (M * a) (M * b) - harmonicCocycle a b : ℚ)) : ℝ) := by
        exact_mod_cast hq
      push_cast at hr
      exact hr
    linarith
  have hlt_gamma : ((harmonicCocycle x w : ℚ) : ℝ) < Real.eulerMascheroniConstant := by
    by_cases hx2 : 2 ≤ x
    · have hst : ((harmonicCocycle x w : ℚ) : ℝ) < ((harmonicCocycle x (w + 1) : ℚ) : ℝ) := by
        exact_mod_cast harmonicCocycle_strictMono_right hx2 hw
      exact lt_of_lt_of_le hst (hle_gamma x (w + 1) hx (by omega))
    · have hx1 : x = 1 := by omega
      subst hx1
      rw [harmonicCocycle_one_left hw]
      have h12 : ((1 / 2 : ℚ) : ℝ) < ((dEulerGamma 2 : ℚ) : ℝ) := by
        rw [dEulerGamma_two]; norm_num
      exact lt_of_lt_of_le h12 (hle_gamma 2 2 (by decide) (by decide))
  exact ⟨hlo, hlt_gamma, hub⟩

/-- **Main Dedekind Interval Theorem for `dEulerGamma B`**:
For every finite budget `B ≥ 1`:
1. `(dEulerGamma B : ℝ) < Real.eulerMascheroniConstant`;
2. `Real.eulerMascheroniConstant < (dEulerGammaUpper B : ℝ)`;
3. Refined `O(B⁻⁴)` lower bound:
   `((dEulerGammaUpper B - 1 / (60 * B⁴) : ℚ) : ℝ) ≤ Real.eulerMascheroniConstant`. -/
theorem dEulerGamma_strict_bounds {B : ℕ} (hB : 1 ≤ B) :
    ((dEulerGamma B : ℚ) : ℝ) < Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant < ((dEulerGammaUpper B : ℚ) : ℝ) ∧
      (((dEulerGammaUpper B - 1 / (60 * ((B : ℚ) ^ 4)) : ℚ) : ℝ)) ≤
        Real.eulerMascheroniConstant := by
  have hlt_lo : ((dEulerGamma B : ℚ) : ℝ) < Real.eulerMascheroniConstant :=
    (harmonicCocycle_real_bounds hB hB).2.1
  have hle_upper : ∀ N : ℕ, 1 ≤ N →
      Real.eulerMascheroniConstant ≤ ((dEulerGammaUpper N : ℚ) : ℝ) := by
    intro N hN
    have hub := (harmonicCocycle_real_bounds hN hN).2.2
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold dEulerGammaUpper dEulerGamma
    push_cast
    have hid :
        (1 / 12 : ℝ) * (1 / ((N : ℝ) ^ 2) + 1 / ((N : ℝ) ^ 2) - 1 / (((N : ℝ) * (N : ℝ)) ^ 2)) =
          (2 * ((N : ℝ) ^ 2) - 1) / (12 * ((N : ℝ) ^ 4)) := by
      field_simp [hN0]
      ring
    have hc : (((N * N : ℕ) : ℝ) ^ 2) = ((N : ℝ) * (N : ℝ)) ^ 2 := by push_cast; rfl
    rw [hc, hid] at hub
    linarith [hub]
  have hlt_hi : Real.eulerMascheroniConstant < ((dEulerGammaUpper B : ℚ) : ℝ) := by
    have h2B := hle_upper (2 * B) (by omega)
    have hdrop : ((dEulerGammaUpper (2 * B) : ℚ) : ℝ) < ((dEulerGammaUpper B : ℚ) : ℝ) := by
      exact_mod_cast dEulerGammaUpper_double_lt hB
    exact lt_of_le_of_lt h2B hdrop
  have href_lo :
      (((dEulerGammaUpper B - 1 / (60 * ((B : ℚ) ^ 4)) : ℚ) : ℝ)) ≤
        Real.eulerMascheroniConstant := by
    have hb1 := (trapH_sub_log_bernoulli_bounds hB).1
    have hb2 := (trapH_sub_log_bernoulli_bounds (Nat.mul_pos hB hB)).2
    have hid := harmonicCocycle_eq_trapH_sub_log hB hB
    change ((dEulerGamma B : ℚ) : ℝ) = _ at hid
    have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hBB : (((B * B : ℕ) : ℝ) ^ 2) = (B : ℝ) ^ 4 := by push_cast; ring
    rw [hBB] at hb2
    unfold dEulerGammaUpper
    push_cast
    have halg :
        2 * (1 / (12 * ((B : ℝ) ^ 2)) - 1 / (120 * ((B : ℝ) ^ 4))) - 1 / (12 * ((B : ℝ) ^ 4)) =
          (2 * ((B : ℝ) ^ 2) - 1) / (12 * ((B : ℝ) ^ 4)) - 1 / (60 * ((B : ℝ) ^ 4)) := by
      field_simp [hB0]
      ring
    linarith [hb1, hb2, hid, halg]
  exact ⟨hlt_lo, hlt_hi, href_lo⟩

end Bridge

end ConstructiveContinuum
