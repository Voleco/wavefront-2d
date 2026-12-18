/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Valuation.HarmonicLog
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Basic

/-!
# 2D Harmonic 2-Cocycle and Rational Euler--Mascheroni Constant (`HarmonicCocycle`)

File path: `ConstructiveContinuum/Valuation/HarmonicCocycle.lean`

This module upgrades the twin rational constants `(dE B, dPi B)` into the **Constructive Constant
Triad `(dE B, dPi B, dEulerGamma B)`** strictly within rational arithmetic (zero `Real`, zero `ln`,
zero `noncomputable`):

1. **Trapezoidal Harmonic Potential (`trapH`)**:
   `H̃_n = 1/2 + trapSum 1 n = H_n - 1/(2n)` for `n ≥ 1`, carrying exact zero-point energy
   `H̃_1 = 1/2`.
2. **Resolution-`w` Hyperbolic Shoelace Logarithm (`shoelaceLog`)**:
   `T_w(x) = trapSum w (x * w) = H̃_{xw} - H̃_w`, aligning identically with `wtLogPrime` on primes.
3. **2D Harmonic 2-Cocycle (`harmonicCocycle`) and Diagonal Constant (`dEulerGamma`)**:
   `γ(x, w) = H̃_x - T_w(x) = H̃_x + H̃_w - H̃_{xw}`, with diagonal specialization
   `γ̃_B = γ(B, B) = 2 H̃_B - H̃_{B²}`.
4. **Exact Pre-Limit Rigidity & Sharp `1/12` Rational Bounds**:
   * Symmetry `γ(x, w) = γ(w, x)`, boundary value `γ(x, 1) = 1/2`, and 2-cocycle associativity;
   * Symmetric-pairing proof of the sharp `1/12` Bernoulli step & scale refinement bounds;
   * Strict monotonicity `dEulerGamma B < dEulerGamma (B + 1)` and global rational quasi-morphism
     bounds `1/2 ≤ γ(x, w) < 37/64 < 7/12` for all `x, w ≥ 1`;
   * Equipartition (`σ = 1/2`, `x = w`) uniquely minimizes the 2nd-order curvature defect along
     constant-product hyperbolas `x * w = B²`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Valuation

/-! ### 1. Classical & Trapezoidal Harmonic Potentials (`harmonicH`, `trapH`) -/

/-- Standard rational harmonic number `H_n = ∑_{k=1}^n (1 / k)` (`H_0 = 0`). -/
def harmonicH (n : ℕ) : ℚ :=
  intervalSum (fun k => 1 / (k : ℚ)) 1 (n + 1)

/-- Trapezoidal harmonic potential `H̃_n = 1/2 + trapSum 1 n` for `n ≥ 1` (`H̃_0 = 0`). -/
def trapH (n : ℕ) : ℚ :=
  if n = 0 then 0 else (1 / 2 : ℚ) + trapSum 1 n

@[simp]
theorem harmonicH_zero : harmonicH 0 = 0 := by
  simp [harmonicH]

@[simp]
theorem trapH_zero : trapH 0 = 0 := rfl

theorem trapH_of_pos {n : ℕ} (hn : 0 < n) :
    trapH n = (1 / 2 : ℚ) + trapSum 1 n := by
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  simp [trapH, hne]

@[simp]
theorem trapH_one : trapH 1 = 1 / 2 := by
  rw [trapH_of_pos Nat.one_pos]
  simp [trapSum]

theorem harmonicH_succ (n : ℕ) :
    harmonicH (n + 1) = harmonicH n + 1 / (((n + 1 : ℕ) : ℚ)) := by
  unfold harmonicH
  exact intervalSum_succ_right (by omega) _

theorem trapH_succ {n : ℕ} (hn : 0 < n) :
    trapH (n + 1) = trapH n + trapStep n := by
  rw [trapH_of_pos (by omega), trapH_of_pos hn]
  unfold trapSum
  rw [intervalSum_succ_right hn]
  ring

/-- **Exact Endpoint Symmetrization Identity**:
For every `n ≥ 1`, `trapH n = harmonicH n - 1 / (2 * n)`. -/
theorem trapH_eq_harmonicH_sub {n : ℕ} (hn : 0 < n) :
    trapH n = harmonicH n - 1 / (2 * (n : ℚ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero =>
    rw [Nat.add_zero, trapH_one]
    unfold harmonicH
    rw [intervalSum_succ_right (Nat.le_refl 1), intervalSum_self]
    norm_num
  | succ k ih =>
    have hk1 : 0 < 1 + k := by omega
    have hidx : 1 + (k + 1) = (1 + k) + 1 := by omega
    rw [hidx, trapH_succ hk1, harmonicH_succ (1 + k), ih]
    unfold trapStep
    have hne1 : ((1 + k : ℕ) : ℚ) ≠ 0 := by positivity
    have hne2 : (((1 + k + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
    field_simp [hne1, hne2]
    ring

theorem trapH_pos {n : ℕ} (hn : 0 < n) : 0 < trapH n := by
  rw [trapH_of_pos hn]
  have hnonneg : 0 ≤ trapSum 1 n :=
    intervalSum_nonneg fun _ hk _ => le_of_lt (trapStep_pos (by omega))
  linarith

/-! ### 2. Resolution-`w` Shoelace Logarithm and 2D Harmonic 2-Cocycle -/

/-- Unnormalized resolution-`w` hyperbolic Shoelace logarithm `T_w(x) = trapSum w (x * w)`. -/
def shoelaceLog (w x : ℕ) : ℚ :=
  if w = 0 ∨ x = 0 then 0 else trapSum w (x * w)

/-- **2D Harmonic 2-Cocycle** `γ(x, w) = H̃_x + H̃_w - H̃_{xw}` (`0` if `x = 0` or `w = 0`). -/
def harmonicCocycle (x w : ℕ) : ℚ :=
  if x = 0 ∨ w = 0 then 0 else trapH x + trapH w - trapH (x * w)

/-- **Diagonal Rational Euler--Mascheroni Constant** `γ̃_B = γ(B, B) = 2 H̃_B - H̃_{B²}`. -/
def dEulerGamma (B : ℕ) : ℚ :=
  harmonicCocycle B B

@[simp]
theorem dEulerGamma_zero : dEulerGamma 0 = 0 := rfl

theorem shoelaceLog_of_pos {w x : ℕ} (hw : 0 < w) (hx : 0 < x) :
    shoelaceLog w x = trapSum w (x * w) := by
  have hw0 : w ≠ 0 := Nat.ne_of_gt hw
  have hx0 : x ≠ 0 := Nat.ne_of_gt hx
  simp [shoelaceLog, hw0, hx0]

theorem harmonicCocycle_of_pos {x w : ℕ} (hx : 0 < x) (hw : 0 < w) :
    harmonicCocycle x w = trapH x + trapH w - trapH (x * w) := by
  have hx0 : x ≠ 0 := Nat.ne_of_gt hx
  have hw0 : w ≠ 0 := Nat.ne_of_gt hw
  simp [harmonicCocycle, hx0, hw0]

theorem dEulerGamma_of_pos {B : ℕ} (hB : 0 < B) :
    dEulerGamma B = 2 * trapH B - trapH (B * B) := by
  unfold dEulerGamma
  rw [harmonicCocycle_of_pos hB hB]
  ring

/-- Alignment with `HarmonicLog.wtLogPrime`: on any prime `p` and `B > 0`,
`shoelaceLog B p.val = wtLogPrime B p`. -/
theorem shoelaceLog_prime_eq_wtLogPrime {B : ℕ} (hB : 0 < B) (p : Primes) :
    shoelaceLog B p.val = wtLogPrime B p := by
  rw [shoelaceLog_of_pos hB p.prop.pos]
  rfl

/-- Geometric hyperbolic Shoelace area along `XY = 1` from `x` down to `1` at step `1 / w`
coincides identically with `shoelaceLog w x` for `w, x > 0`. -/
theorem shoelaceLog_eq_geom {w x : ℕ} (hw : 0 < w) (hx : 0 < x) :
    intervalSum (fun k => sectorStep (hypNode w (k + 1)) (hypNode w k)) w (x * w) =
      shoelaceLog w x := by
  rw [shoelaceLog_of_pos hw hx]
  unfold trapSum intervalSum
  apply Finset.sum_congr rfl
  intro j _
  exact sectorStep_hypNode_eq_trapStep hw (by omega)

/-- **Fundamental Coboundary Identity**: `shoelaceLog w x = trapH (x * w) - trapH w`. -/
theorem shoelaceLog_eq_trapH_sub {w x : ℕ} (hw : 0 < w) (hx : 0 < x) :
    shoelaceLog w x = trapH (x * w) - trapH w := by
  have hwx_pos : 0 < x * w := Nat.mul_pos hx hw
  have hw_le : w ≤ x * w := by
    calc
      w = 1 * w := (Nat.one_mul w).symm
      _ ≤ x * w := Nat.mul_le_mul_right w hx
  rw [shoelaceLog_of_pos hw hx, trapH_of_pos hwx_pos, trapH_of_pos hw]
  unfold trapSum
  have hadj := intervalSum_add_adjacent hw hw_le trapStep
  linarith [hadj]

/-- **Discrete--Continuum Residual Perspective**:
`harmonicCocycle x w = trapH x - shoelaceLog w x`. -/
theorem harmonicCocycle_eq_trapH_sub_shoelaceLog {x w : ℕ} (hx : 0 < x) (hw : 0 < w) :
    harmonicCocycle x w = trapH x - shoelaceLog w x := by
  rw [harmonicCocycle_of_pos hx hw, shoelaceLog_eq_trapH_sub hw hx]
  ring

/-- Concrete rational evaluations at small budgets (`B = 1, 2, 3`). -/
theorem dEulerGamma_one : dEulerGamma 1 = 1 / 2 := by
  rw [dEulerGamma_of_pos Nat.one_pos, Nat.mul_one, trapH_one]
  norm_num

theorem dEulerGamma_two : dEulerGamma 2 = 13 / 24 := by
  have hpos : (0 : ℕ) < 2 := by decide
  rw [dEulerGamma_of_pos hpos]
  simp only [trapH, trapSum, intervalSum, trapStep,
    Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem dEulerGamma_three : dEulerGamma 3 = 1411 / 2520 := by
  have hpos : (0 : ℕ) < 3 := by decide
  rw [dEulerGamma_of_pos hpos]
  simp only [trapH, trapSum, intervalSum, trapStep,
    Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

/-! ### 3. Exact 2-Cocycle Algebraic Identities & Holographic Reconstruction -/

/-- **Symmetric Commutativity**: `γ(x, w) = γ(w, x)` for all `x, w : ℕ`. -/
theorem harmonicCocycle_comm (x w : ℕ) :
    harmonicCocycle x w = harmonicCocycle w x := by
  by_cases hx : x = 0
  · subst hx; simp [harmonicCocycle]
  · by_cases hw : w = 0
    · subst hw; simp [harmonicCocycle]
    · have hx_pos : 0 < x := Nat.pos_of_ne_zero hx
      have hw_pos : 0 < w := Nat.pos_of_ne_zero hw
      rw [harmonicCocycle_of_pos hx_pos hw_pos,
          harmonicCocycle_of_pos hw_pos hx_pos, Nat.mul_comm]
      ring

@[simp]
theorem harmonicCocycle_one_left {w : ℕ} (hw : 0 < w) :
    harmonicCocycle 1 w = 1 / 2 := by
  rw [harmonicCocycle_of_pos Nat.one_pos hw, Nat.one_mul, trapH_one]
  ring

@[simp]
theorem harmonicCocycle_one_right {x : ℕ} (hx : 0 < x) :
    harmonicCocycle x 1 = 1 / 2 := by
  rw [harmonicCocycle_comm, harmonicCocycle_one_left hx]

/-- **Exact 2-Cocycle Associativity Law**:
`γ(x, y) + γ(xy, z) = γ(x, yz) + γ(y, z)` for all `x, y, z ≥ 1`. -/
theorem harmonicCocycle_assoc {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    harmonicCocycle x y + harmonicCocycle (x * y) z =
      harmonicCocycle x (y * z) + harmonicCocycle y z := by
  have hxy : 0 < x * y := Nat.mul_pos hx hy
  have hyz : 0 < y * z := Nat.mul_pos hy hz
  rw [harmonicCocycle_of_pos hx hy,
      harmonicCocycle_of_pos hxy hz,
      harmonicCocycle_of_pos hx hyz,
      harmonicCocycle_of_pos hy hz,
      Nat.mul_assoc]
  ring

/-- **Lossless Holographic Reconstruction**:
Both `trapH (x * w)` and `shoelaceLog w x` are uniquely reconstructed without loss from `γ`. -/
theorem trapH_mul_reconstruct {x w : ℕ} (hx : 0 < x) (hw : 0 < w) :
    trapH (x * w) = trapH x + trapH w - harmonicCocycle x w ∧
      shoelaceLog w x = trapH x - harmonicCocycle x w := by
  rw [harmonicCocycle_of_pos hx hw, shoelaceLog_eq_trapH_sub hw hx]
  constructor <;> ring

/-- **Step-Difference Duality**: Stepping `w ↦ w + 1` at fixed `x ≥ 1` reduces via cocycle
symmetry to subdividing the single interval `[w, w + 1)` into `x` uniform micro-steps. -/
theorem harmonicCocycle_succ_right_sub {x w : ℕ} (hx : 0 < x) (hw : 0 < w) :
    harmonicCocycle x (w + 1) - harmonicCocycle x w =
      trapStep w - trapSum (x * w) (x * (w + 1)) := by
  have hxw_pos : 0 < x * w := Nat.mul_pos hx hw
  have hxw1_pos : 0 < x * (w + 1) := Nat.mul_pos hx (by omega)
  have hxw_le : x * w ≤ x * (w + 1) := Nat.mul_le_mul_left x (by omega)
  rw [harmonicCocycle_of_pos hx (by omega), harmonicCocycle_of_pos hx hw,
      trapH_succ hw, trapH_of_pos hxw1_pos, trapH_of_pos hxw_pos]
  unfold trapSum
  have hadj := intervalSum_add_adjacent hxw_pos hxw_le trapStep
  linarith [hadj]

/-! ### 4. Symmetric Pairing & Sharp `1/12` Bernoulli Refinement Bounds -/

private theorem sum_range_zero_head (g : ℕ → ℚ) (n : ℕ) :
    (Finset.range (n + 1)).sum g = g 0 + (Finset.range n).sum (fun j => g (j + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

private theorem sum_range_rev (f : ℕ → ℚ) (m : ℕ) :
    (Finset.range m).sum (fun j => f (m - 1 - j)) = (Finset.range m).sum f := by
  induction m with
  | zero => simp
  | succ d ih =>
    rw [sum_range_zero_head, Finset.sum_range_succ]
    have h0 : d + 1 - 1 - 0 = d := by omega
    have hbody : (Finset.range d).sum (fun j => f (d + 1 - 1 - (j + 1))) =
        (Finset.range d).sum (fun j => f (d - 1 - j)) := by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      omega
    rw [h0, hbody, ih, add_comm]

private theorem sum_range_const_rat (m : ℕ) (c : ℚ) :
    (Finset.range m).sum (fun _ => c) = (m : ℚ) * c := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem sum_range_cast_rat (m : ℕ) :
    (Finset.range m).sum (fun j => (j : ℚ)) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem sum_range_sq_rat (m : ℕ) :
    (Finset.range m).sum (fun j => (j : ℚ) ^ 2) =
      (m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) / 6 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem sum_arch_parabola (m : ℕ) :
    (Finset.range m).sum (fun j => (j : ℚ) * ((m : ℚ) - (j : ℚ))) =
      (m : ℚ) * ((m : ℚ) ^ 2 - 1) / 6 := by
  have hexp : (Finset.range m).sum (fun j => (j : ℚ) * ((m : ℚ) - (j : ℚ))) =
      (m : ℚ) * (Finset.range m).sum (fun j => (j : ℚ)) -
        (Finset.range m).sum (fun j => (j : ℚ) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hexp, sum_range_cast_rat, sum_range_sq_rat]
  ring

private theorem sum_arch_parabola_shift (m : ℕ) :
    (Finset.range m).sum (fun j => ((j : ℚ) + 1) * ((m : ℚ) - 1 - (j : ℚ))) =
      (m : ℚ) * ((m : ℚ) ^ 2 - 1) / 6 := by
  have hexp : (Finset.range m).sum (fun j => ((j : ℚ) + 1) * ((m : ℚ) - 1 - (j : ℚ))) =
      (Finset.range m).sum (fun _ => (m : ℚ) - 1) +
        ((m : ℚ) - 2) * (Finset.range m).sum (fun j => (j : ℚ)) -
        (Finset.range m).sum (fun j => (j : ℚ) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hexp, sum_range_const_rat, sum_range_cast_rat, sum_range_sq_rat]
  ring

/-- Pointwise symmetric-sum inequality: for `0 < A ≤ x ≤ B` and `x + y = A + B`,
`0 ≤ (1/A + 1/B) - (1/x + 1/y) ≤ (A + B)(x - A)(B - x) / (A² B²)`,
with strict `0 <` when `A < x < B`. -/
private theorem inv_pair_diff_bounds {A B x y : ℚ}
    (hA : 0 < A) (hxA : A ≤ x) (hxB : x ≤ B) (hsum : x + y = A + B) :
    0 ≤ (1 / A + 1 / B) - (1 / x + 1 / y) ∧
      (1 / A + 1 / B) - (1 / x + 1 / y) ≤
        (A + B) * (x - A) * (B - x) / (A ^ 2 * B ^ 2) ∧
      (A < x → x < B → 0 < (1 / A + 1 / B) - (1 / x + 1 / y)) := by
  have hB : 0 < B := lt_of_lt_of_le hA (le_trans hxA hxB)
  have hx : 0 < x := lt_of_lt_of_le hA hxA
  have hyA : A ≤ y := by linarith
  have hy : 0 < y := lt_of_lt_of_le hA hyA
  have hA0 : A ≠ 0 := ne_of_gt hA
  have hB0 : B ≠ 0 := ne_of_gt hB
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hy0 : y ≠ 0 := ne_of_gt hy
  have hy_eq : y = A + B - x := by linarith
  have hident : (1 / A + 1 / B) - (1 / x + 1 / y) =
      (A + B) * (x - A) * (B - x) / (A * B * (x * y)) := by
    field_simp [hA0, hB0, hx0, hy0]
    rw [hy_eq]
    ring
  have hxy_sub : x * y - A * B = (x - A) * (B - x) := by
    rw [hy_eq]
    ring
  have hprod_nonneg : 0 ≤ (x - A) * (B - x) :=
    mul_nonneg (sub_nonneg.mpr hxA) (sub_nonneg.mpr hxB)
  have hAB_le_xy : A * B ≤ x * y := by linarith [hxy_sub, hprod_nonneg]
  have hnum_nonneg : 0 ≤ (A + B) * (x - A) * (B - x) :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hxA)) (sub_nonneg.mpr hxB)
  refine ⟨?_, ?_, ?_⟩
  · rw [hident]
    exact div_nonneg hnum_nonneg (by positivity)
  · rw [hident]
    have hden_le : A ^ 2 * B ^ 2 ≤ A * B * (x * y) := by
      have hAB_pos : 0 ≤ A * B := by positivity
      calc
        A ^ 2 * B ^ 2 = (A * B) * (A * B) := by ring
        _ ≤ (A * B) * (x * y) := mul_le_mul_of_nonneg_left hAB_le_xy hAB_pos
    exact div_le_div_of_nonneg_left hnum_nonneg (by positivity) hden_le
  · intro hAx hxB_lt
    rw [hident]
    have hnum_pos : 0 < (A + B) * (x - A) * (B - x) :=
      mul_pos (mul_pos (by positivity) (sub_pos.mpr hAx)) (sub_pos.mpr hxB_lt)
    exact div_pos hnum_pos (by positivity)

/-- **Sharp `1/12` Single-Step Subdivision Bound**:
For every `m ≥ 1` and `k ≥ 1`, subdividing `[k, k+1)` into `m` uniform steps obeys
`0 ≤ trapStep k - trapSum (m * k) (m * (k + 1)) ≤ (1/12) * (1 - 1/m²) * (1/k² - 1/(k+1)²)`,
with strict positivity `0 < ...` whenever `m ≥ 2`. -/
theorem trapStep_sub_subdiv_bounds {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    0 ≤ trapStep k - trapSum (m * k) (m * (k + 1)) ∧
      trapStep k - trapSum (m * k) (m * (k + 1)) ≤
        (1 / 12 : ℚ) * (1 - 1 / ((m : ℚ) ^ 2)) *
          (1 / ((k : ℚ) ^ 2) - 1 / ((((k + 1 : ℕ) : ℚ) ^ 2))) ∧
      (2 ≤ m → 0 < trapStep k - trapSum (m * k) (m * (k + 1))) := by
  let A : ℚ := ((m * k : ℕ) : ℚ)
  let B : ℚ := ((m * (k + 1) : ℕ) : ℚ)
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  have hA_pos : 0 < A := Nat.cast_pos.mpr (Nat.mul_pos hm hk)
  have hA_eq : A = (m : ℚ) * (k : ℚ) := by dsimp [A]; push_cast; rfl
  have hB_eq : B = (m : ℚ) * (((k + 1 : ℕ) : ℚ)) := by dsimp [B]; push_cast; rfl
  have hAB_inv : 1 / A + 1 / B = (2 / (m : ℚ)) * trapStep k := by
    rw [hA_eq, hB_eq]
    unfold trapStep
    have hm0 : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
    have hk0 : (k : ℚ) ≠ 0 := ne_of_gt hk_pos
    have hk10 : (((k + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
    field_simp [hm0, hk0, hk10]
  let pairDiff : ℕ → ℚ := fun j =>
    (2 / (m : ℚ)) * trapStep k -
      (trapStep (m * k + j) + trapStep (m * k + (m - 1 - j)))
  have hdouble :
      (Finset.range m).sum pairDiff =
        2 * (trapStep k - trapSum (m * k) (m * (k + 1))) := by
    have hsub : m * (k + 1) - m * k = m := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hts : trapSum (m * k) (m * (k + 1)) =
        (Finset.range m).sum (fun j => trapStep (m * k + j)) := by
      unfold trapSum intervalSum
      rw [hsub]
    dsimp [pairDiff]
    rw [Finset.sum_sub_distrib, sum_range_const_rat, Finset.sum_add_distrib,
        sum_range_rev (fun j => trapStep (m * k + j)) m, ← hts]
    have hm0 : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
    field_simp [hm0]
    ring
  have hterm : ∀ j : ℕ, j < m →
      0 ≤ pairDiff j ∧
        pairDiff j ≤ (1 / 2 : ℚ) * ((A + B) / (A ^ 2 * B ^ 2)) *
          ((j : ℚ) * ((m : ℚ) - (j : ℚ)) + ((j : ℚ) + 1) * ((m : ℚ) - 1 - (j : ℚ))) ∧
        (2 ≤ m → j = 0 → 0 < pairDiff j) := by
    intro j hj
    let u₁ : ℕ := m * k + j
    let v₁ : ℕ := m * k + (m - 1 - j) + 1
    let u₂ : ℕ := m * k + j + 1
    let v₂ : ℕ := m * k + (m - 1 - j)
    have hsum1_nat : u₁ + v₁ = m * k + m * (k + 1) := by
      dsimp [u₁, v₁]; rw [Nat.mul_add, Nat.mul_one]; omega
    have hsum2_nat : u₂ + v₂ = m * k + m * (k + 1) := by
      dsimp [u₂, v₂]; rw [Nat.mul_add, Nat.mul_one]; omega
    have hu1_lo : A ≤ (u₁ : ℚ) := Nat.cast_le.mpr (by dsimp [u₁]; omega)
    have hu1_hi : (u₁ : ℚ) ≤ B :=
      Nat.cast_le.mpr (by dsimp [u₁]; rw [Nat.mul_add, Nat.mul_one]; omega)
    have hu2_lo : A ≤ (u₂ : ℚ) := Nat.cast_le.mpr (by dsimp [u₂]; omega)
    have hu2_hi : (u₂ : ℚ) ≤ B :=
      Nat.cast_le.mpr (by dsimp [u₂]; rw [Nat.mul_add, Nat.mul_one]; omega)
    have hsum1 : (u₁ : ℚ) + (v₁ : ℚ) = A + B := by
      dsimp [A, B]; exact_mod_cast hsum1_nat
    have hsum2 : (u₂ : ℚ) + (v₂ : ℚ) = A + B := by
      dsimp [A, B]; exact_mod_cast hsum2_nat
    have hb1 := inv_pair_diff_bounds hA_pos hu1_lo hu1_hi hsum1
    have hb2 := inv_pair_diff_bounds hA_pos hu2_lo hu2_hi hsum2
    have hp_decomp : pairDiff j =
        (1 / 2 : ℚ) * (((1 / A + 1 / B) - (1 / (u₁ : ℚ) + 1 / (v₁ : ℚ))) +
          ((1 / A + 1 / B) - (1 / (u₂ : ℚ) + 1 / (v₂ : ℚ)))) := by
      dsimp [pairDiff, u₁, v₁, u₂, v₂]
      rw [hAB_inv]
      unfold trapStep
      ring
    have hu1_subA : (u₁ : ℚ) - A = (j : ℚ) := by
      dsimp [u₁, A]; push_cast; ring
    have hB_sub_u1 : B - (u₁ : ℚ) = (m : ℚ) - (j : ℚ) := by
      dsimp [u₁, B]; push_cast; ring
    have hu2_subA : (u₂ : ℚ) - A = (j : ℚ) + 1 := by
      dsimp [u₂, A]; push_cast; ring
    have hB_sub_u2 : B - (u₂ : ℚ) = (m : ℚ) - 1 - (j : ℚ) := by
      dsimp [u₂, B]; push_cast; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hp_decomp]
      linarith [hb1.1, hb2.1]
    · rw [hp_decomp]
      have h1_ub := hb1.2.1
      have h2_ub := hb2.2.1
      rw [hu1_subA, hB_sub_u1] at h1_ub
      rw [hu2_subA, hB_sub_u2] at h2_ub
      have hcomb :
          (A + B) * (j : ℚ) * ((m : ℚ) - (j : ℚ)) / (A ^ 2 * B ^ 2) +
            (A + B) * ((j : ℚ) + 1) * ((m : ℚ) - 1 - (j : ℚ)) / (A ^ 2 * B ^ 2) =
          ((A + B) / (A ^ 2 * B ^ 2)) *
            ((j : ℚ) * ((m : ℚ) - (j : ℚ)) + ((j : ℚ) + 1) * ((m : ℚ) - 1 - (j : ℚ))) := by
        ring
      linarith [h1_ub, h2_ub, hcomb]
    · intro hm2 hj0
      rw [hp_decomp]
      have hu2_gt : A < (u₂ : ℚ) := by
        dsimp [A, u₂]; exact_mod_cast (by omega : m * k < m * k + j + 1)
      have hu2_lt : (u₂ : ℚ) < B := by
        dsimp [B, u₂]
        exact_mod_cast (by rw [Nat.mul_add, Nat.mul_one]; omega : m * k + j + 1 < m * (k + 1))
      have hstrict2 := hb2.2.2 hu2_gt hu2_lt
      linarith [hb1.1, hstrict2]
  refine ⟨?_, ?_, ?_⟩
  · have hsum_nn : 0 ≤ (Finset.range m).sum pairDiff :=
      Finset.sum_nonneg fun j hj => (hterm j (Finset.mem_range.mp hj)).1
    linarith [hdouble, hsum_nn]
  · have hsum_ub :
        (Finset.range m).sum pairDiff ≤
          (1 / 2 : ℚ) * ((A + B) / (A ^ 2 * B ^ 2)) *
            ((Finset.range m).sum (fun j => (j : ℚ) * ((m : ℚ) - (j : ℚ))) +
             (Finset.range m).sum (fun j => ((j : ℚ) + 1) * ((m : ℚ) - 1 - (j : ℚ)))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => (hterm j (Finset.mem_range.mp hj)).2.1
    rw [sum_arch_parabola, sum_arch_parabola_shift, hdouble] at hsum_ub
    have hrhs_eq :
        (1 / 2 : ℚ) * ((A + B) / (A ^ 2 * B ^ 2)) *
            ((m : ℚ) * ((m : ℚ) ^ 2 - 1) / 6 + (m : ℚ) * ((m : ℚ) ^ 2 - 1) / 6) =
          2 * ((1 / 12 : ℚ) * (1 - 1 / ((m : ℚ) ^ 2)) *
            (1 / ((k : ℚ) ^ 2) - 1 / ((((k + 1 : ℕ) : ℚ) ^ 2)))) := by
      rw [hA_eq, hB_eq]
      have hm0 : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
      have hk0 : (k : ℚ) ≠ 0 := ne_of_gt hk_pos
      have hk10 : (((k + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
      have hc1 : (((k + 1 : ℕ) : ℚ)) = (k : ℚ) + 1 := by push_cast; ring
      rw [hc1]
      field_simp [hm0, hk0]
      ring
    linarith [hsum_ub, hrhs_eq]
  · intro hm2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_comm 1 d] at hdouble ⊢
    have split0 := sum_range_zero_head pairDiff d
    have hp0 : 0 < pairDiff 0 := (hterm 0 (by omega)).2.2 hm2 rfl
    have htail_nn : 0 ≤ (Finset.range d).sum (fun j => pairDiff (j + 1)) :=
      Finset.sum_nonneg fun j hj =>
        (hterm (j + 1) (by have := Finset.mem_range.mp hj; omega)).1
    linarith [hdouble, split0, hp0, htail_nn]

/-- **Sharp `1/12` Scale Refinement Bound on `trapSum`** (upgrade of `1/8` bound):
For every `B ≥ 1`, `m ≥ 1`, and `a ≥ 1`,
`0 ≤ trapSum B (a * B) - trapSum (m * B) (m * (a * B))`
`  ≤ (1/12) * (1 - 1/m²) * (1/B² - 1/(a * B)²)`. -/
theorem trapSum_scale_bounds_twelfth {B m a : ℕ}
    (hB : 1 ≤ B) (hm : 1 ≤ m) (ha : 1 ≤ a) :
    0 ≤ trapSum B (a * B) - trapSum (m * B) (m * (a * B)) ∧
      trapSum B (a * B) - trapSum (m * B) (m * (a * B)) ≤
        (1 / 12 : ℚ) * (1 - 1 / ((m : ℚ) ^ 2)) *
          (1 / ((B : ℚ) ^ 2) - 1 / ((((a * B : ℕ) : ℚ) ^ 2))) := by
  have hle : B ≤ a * B := by
    calc
      B = 1 * B := (Nat.one_mul B).symm
      _ ≤ a * B := Nat.mul_le_mul_right B ha
  have hdecomp :
      trapSum B (a * B) - trapSum (m * B) (m * (a * B)) =
        intervalSum (fun k => trapStep k - trapSum (m * k) (m * (k + 1))) B (a * B) := by
    unfold trapSum
    rw [intervalSum_mul_block hle m trapStep, ← intervalSum_sub_eq]
  rw [hdecomp]
  constructor
  · exact intervalSum_nonneg fun k hk _ =>
      (trapStep_sub_subdiv_bounds hm (le_trans hB hk)).1
  · have htele :
        intervalSum
            (fun k => (1 / 12 : ℚ) * (1 - 1 / ((m : ℚ) ^ 2)) *
              (1 / ((k : ℚ) ^ 2) - 1 / ((((k + 1 : ℕ) : ℚ) ^ 2))))
            B (a * B) =
          (1 / 12 : ℚ) * (1 - 1 / ((m : ℚ) ^ 2)) *
            (1 / ((B : ℚ) ^ 2) - 1 / ((((a * B : ℕ) : ℚ) ^ 2))) := by
      rw [intervalSum_mul_const,
          intervalSum_sub_telescope hle (fun k => 1 / ((k : ℚ) ^ 2))]
    rw [← htele]
    exact intervalSum_le_intervalSum fun k hk _ =>
      (trapStep_sub_subdiv_bounds hm (le_trans hB hk)).2.1

/-! ### 5. Monotonicity, Global Rational Quasi-Morphism Bounds, and `σ = 1/2` Extremality -/

/-- `harmonicCocycle x w` is monotone non-decreasing in `w` for `x, w ≥ 1`, and strictly
increasing in `w` whenever `x ≥ 2`. -/
theorem harmonicCocycle_mono_right {x w₁ w₂ : ℕ}
    (hx : 1 ≤ x) (hw₁ : 1 ≤ w₁) (hw : w₁ ≤ w₂) :
    harmonicCocycle x w₁ ≤ harmonicCocycle x w₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hw
  clear hw
  induction d with
  | zero => simp
  | succ k ih =>
    have hstep := harmonicCocycle_succ_right_sub hx (by omega : 0 < w₁ + k)
    have hnn := (trapStep_sub_subdiv_bounds hx (by omega : 1 ≤ w₁ + k)).1
    rw [← Nat.add_assoc]
    linarith [ih, hstep, hnn]

theorem harmonicCocycle_strictMono_right {x w : ℕ} (hx : 2 ≤ x) (hw : 1 ≤ w) :
    harmonicCocycle x w < harmonicCocycle x (w + 1) := by
  have hstep := harmonicCocycle_succ_right_sub (by omega : 0 < x) hw
  have hpos := (trapStep_sub_subdiv_bounds (by omega : 1 ≤ x) hw).2.2 hx
  linarith [hstep, hpos]

theorem harmonicCocycle_mono {x₁ x₂ w₁ w₂ : ℕ}
    (hx₁ : 1 ≤ x₁) (hw₁ : 1 ≤ w₁) (hx : x₁ ≤ x₂) (hw : w₁ ≤ w₂) :
    harmonicCocycle x₁ w₁ ≤ harmonicCocycle x₂ w₂ := by
  have h1 : harmonicCocycle x₁ w₁ ≤ harmonicCocycle x₁ w₂ :=
    harmonicCocycle_mono_right hx₁ hw₁ hw
  have h2 : harmonicCocycle x₁ w₂ ≤ harmonicCocycle x₂ w₂ := by
    rw [harmonicCocycle_comm x₁ w₂, harmonicCocycle_comm x₂ w₂]
    exact harmonicCocycle_mono_right (le_trans hw₁ hw) hx₁ hx
  exact le_trans h1 h2

/-- **Strict Monotonicity of `dEulerGamma B`**:
`γ̃_B < γ̃_{B+1}` holds strictly for every `B ≥ 1`. -/
theorem dEulerGamma_lt_succ {B : ℕ} (hB : 1 ≤ B) :
    dEulerGamma B < dEulerGamma (B + 1) := by
  unfold dEulerGamma
  have h1 : harmonicCocycle B B ≤ harmonicCocycle (B + 1) B := by
    rw [harmonicCocycle_comm (B + 1) B]
    exact harmonicCocycle_mono_right hB hB (Nat.le_succ B)
  have h2 : harmonicCocycle (B + 1) B < harmonicCocycle (B + 1) (B + 1) :=
    harmonicCocycle_strictMono_right (by omega) hB
  exact lt_of_le_of_lt h1 h2

/-- **2D Scale Refinement Cauchy Bound**:
For all `x, w ≥ 1` and `M ≥ 1`,
`0 ≤ γ(Mx, Mw) - γ(x, w) ≤ (1/12) * (1 - 1/M²) * (1/x² + 1/w² - 1/(xw)²)`. -/
theorem harmonicCocycle_scale_bounds {x w M : ℕ}
    (hx : 1 ≤ x) (hw : 1 ≤ w) (hM : 1 ≤ M) :
    0 ≤ harmonicCocycle (M * x) (M * w) - harmonicCocycle x w ∧
      harmonicCocycle (M * x) (M * w) - harmonicCocycle x w ≤
        (1 / 12 : ℚ) * (1 - 1 / ((M : ℚ) ^ 2)) *
          (1 / ((x : ℚ) ^ 2) + 1 / ((w : ℚ) ^ 2) - 1 / ((((x * w : ℕ) : ℚ) ^ 2))) := by
  have hMx : 0 < M * x := Nat.mul_pos hM hx
  have hMw : 0 < M * w := Nat.mul_pos hM hw
  have hxw : 0 < x * w := Nat.mul_pos hx hw
  have hM2xw : 0 < (M * x) * (M * w) := Nat.mul_pos hMx hMw
  have hsplit :
      harmonicCocycle (M * x) (M * w) - harmonicCocycle x w =
        (trapSum x (M * x) - trapSum (w * x) (w * (M * x))) +
          (trapSum w (M * w) - trapSum ((M * x) * w) ((M * x) * (M * w))) := by
    have h1 := shoelaceLog_eq_trapH_sub hx hM
    have h2 := shoelaceLog_eq_trapH_sub hw hM
    have h3 := shoelaceLog_eq_trapH_sub (x := M * M) hxw (Nat.mul_pos hM hM)
    rw [shoelaceLog_of_pos hx hM] at h1
    rw [shoelaceLog_of_pos hw hM] at h2
    rw [shoelaceLog_of_pos hxw (Nat.mul_pos hM hM)] at h3
    have hmul_eq : (M * M) * (x * w) = (M * x) * (M * w) := by ring
    rw [hmul_eq] at h3
    have hmid_le1 : x * w ≤ (M * x) * w := by
      calc
        x * w = 1 * (x * w) := (Nat.one_mul _).symm
        _ ≤ M * (x * w) := Nat.mul_le_mul_right _ hM
        _ = (M * x) * w := (Nat.mul_assoc M x w).symm
    have hmid_le2 : (M * x) * w ≤ (M * x) * (M * w) := by
      calc
        (M * x) * w = (M * x) * (1 * w) := by rw [Nat.one_mul]
        _ ≤ (M * x) * (M * w) := Nat.mul_le_mul_left (M * x) (Nat.mul_le_mul_right w hM)
    have hadj : trapSum (x * w) ((M * x) * (M * w)) =
        trapSum (w * x) (w * (M * x)) + trapSum ((M * x) * w) ((M * x) * (M * w)) := by
      unfold trapSum
      rw [← intervalSum_add_adjacent hmid_le1 hmid_le2 trapStep]
      have hc1 : x * w = w * x := Nat.mul_comm x w
      have hc2 : (M * x) * w = w * (M * x) := Nat.mul_comm (M * x) w
      rw [hc1, ← hc2]
    rw [harmonicCocycle_of_pos hMx hMw, harmonicCocycle_of_pos hx hw]
    linarith [h1, h2, h3, hadj]
  have hb1 := trapSum_scale_bounds_twelfth hx hw hM
  have hb2 := trapSum_scale_bounds_twelfth hw hMx hM
  rw [hsplit]
  constructor
  · linarith [hb1.1, hb2.1]
  · have hx0 : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hw0 : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb1_eq :
        (1 / 12 : ℚ) * (1 - 1 / ((w : ℚ) ^ 2)) *
            (1 / ((x : ℚ) ^ 2) - 1 / ((((M * x : ℕ) : ℚ) ^ 2))) =
          (1 / 12 : ℚ) * (1 - 1 / ((M : ℚ) ^ 2)) *
            (1 / ((x : ℚ) ^ 2) - 1 / ((((x * w : ℕ) : ℚ) ^ 2))) := by
      push_cast
      field_simp [hx0, hw0, hM0]
    have hb2_le :
        (1 / 12 : ℚ) * (1 - 1 / ((((M * x : ℕ) : ℚ) ^ 2))) *
            (1 / ((w : ℚ) ^ 2) - 1 / ((((M * w : ℕ) : ℚ) ^ 2))) ≤
          (1 / 12 : ℚ) * (1 - 1 / ((M : ℚ) ^ 2)) * (1 / ((w : ℚ) ^ 2)) := by
      have hfac_le : 1 - 1 / ((((M * x : ℕ) : ℚ) ^ 2)) ≤ 1 := by
        have hpos : (0 : ℚ) ≤ 1 / ((((M * x : ℕ) : ℚ) ^ 2)) := by positivity
        linarith
      have hdiff_eq :
          1 / ((w : ℚ) ^ 2) - 1 / ((((M * w : ℕ) : ℚ) ^ 2)) =
            (1 - 1 / ((M : ℚ) ^ 2)) * (1 / ((w : ℚ) ^ 2)) := by
        push_cast
        field_simp [hw0, hM0]
      have hM_ge1 : (1 : ℚ) ≤ (M : ℚ) ^ 2 := by
        have hm1 : (1 : ℚ) ≤ (M : ℚ) := Nat.cast_le.mpr hM
        nlinarith
      have hfac2_nn : (0 : ℚ) ≤ 1 - 1 / ((M : ℚ) ^ 2) := by
        have heq : 1 - 1 / ((M : ℚ) ^ 2) = ((M : ℚ) ^ 2 - 1) / ((M : ℚ) ^ 2) := by
          field_simp [hM0]
        rw [heq]
        exact div_nonneg (by linarith) (by positivity)
      rw [hdiff_eq]
      have hprod_nn : (0 : ℚ) ≤
          (1 / 12 : ℚ) * ((1 - 1 / ((M : ℚ) ^ 2)) * (1 / ((w : ℚ) ^ 2))) :=
        mul_nonneg (by norm_num) (mul_nonneg hfac2_nn (by positivity))
      nlinarith [hfac_le, hprod_nn]
    linarith [hb1.2, hb2.2, hb1_eq, hb2_le]

/-- **Diagonal Pre-Limit Scale Bound**:
For every `B ≥ 1` and `M ≥ 1`,
`0 ≤ dEulerGamma (M * B) - dEulerGamma B ≤ ((2 * B² - 1) / (12 * B⁴)) * (1 - 1 / M²)`. -/
theorem dEulerGamma_scale_bounds {B M : ℕ} (hB : 1 ≤ B) (hM : 1 ≤ M) :
    0 ≤ dEulerGamma (M * B) - dEulerGamma B ∧
      dEulerGamma (M * B) - dEulerGamma B ≤
        ((2 * ((B : ℚ) ^ 2) - 1) / (12 * ((B : ℚ) ^ 4))) * (1 - 1 / ((M : ℚ) ^ 2)) := by
  unfold dEulerGamma
  obtain ⟨hlo, hhi⟩ := harmonicCocycle_scale_bounds hB hB hM
  refine ⟨hlo, le_trans hhi ?_⟩
  apply le_of_eq
  have hB0 : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hB0]
  ring

/-- **Global Purely Rational Quasi-Morphism Bounds**:
Every `(x, w)` with `x, w ≥ 1` satisfies `1/2 ≤ γ(x, w) < 37/64 < 7/12`. -/
theorem harmonicCocycle_rational_bounds {x w : ℕ} (hx : 1 ≤ x) (hw : 1 ≤ w) :
    (1 / 2 : ℚ) ≤ harmonicCocycle x w ∧
      harmonicCocycle x w < 37 / 64 ∧
      harmonicCocycle x w < 7 / 12 := by
  have hlo : (1 / 2 : ℚ) ≤ harmonicCocycle x w := by
    have h11 : harmonicCocycle 1 1 = 1 / 2 := harmonicCocycle_one_left Nat.one_pos
    rw [← h11]
    exact harmonicCocycle_mono Nat.one_pos Nat.one_pos hx hw
  let N : ℕ := max x w
  have hN : 1 ≤ N := le_trans hx (le_max_left x w)
  have hle_diag : harmonicCocycle x w ≤ dEulerGamma N :=
    harmonicCocycle_mono hx hw (le_max_left x w) (le_max_right x w)
  have hlt_2N : dEulerGamma N < dEulerGamma (N * 2) := by
    have h1 : N < N * 2 := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h1
    rw [hd]
    clear hle_diag h1 hd
    induction d with
    | zero =>
      simpa using dEulerGamma_lt_succ hN
    | succ k ih =>
      have hstep := dEulerGamma_lt_succ (B := N + k + 1) (by omega)
      have hassoc : N + (k + 1) + 1 = (N + k + 1) + 1 := by omega
      rw [hassoc]
      exact lt_trans ih hstep
  have h2N_ub : dEulerGamma (N * 2) ≤ 37 / 64 := by
    have hsc := (dEulerGamma_scale_bounds (B := 2) (M := N) (by decide) hN).2
    rw [dEulerGamma_two] at hsc
    have hfac : 1 - 1 / ((N : ℚ) ^ 2) ≤ 1 := by
      have hp : (0 : ℚ) ≤ 1 / ((N : ℚ) ^ 2) := by positivity
      linarith
    have hcoef : (2 * (((2 : ℕ) : ℚ) ^ 2) - 1) / (12 * (((2 : ℕ) : ℚ) ^ 4)) = 7 / 192 := by
      norm_num
    rw [hcoef] at hsc
    have hsum : (13 / 24 : ℚ) + 7 / 192 = 37 / 64 := by norm_num
    nlinarith [hsc, hfac, hsum]
  have h37 : harmonicCocycle x w < 37 / 64 :=
    lt_of_le_of_lt hle_diag (lt_of_lt_of_le hlt_2N h2N_ub)
  refine ⟨hlo, h37, lt_trans h37 (by norm_num)⟩

/-- **Budget-Halving (`σ = 1/2`) Curvature Extremality Theorem**:
Along any constant-product hyperbola `x * w = B²` (`x, w > 0`), the 2nd-order Bernoulli
curvature coefficient `(1/12) * (1/x² + 1/w² - 1/(xw)²)` exceeds its diagonal value at `(B, B)`
by `(1/12) * (1/x - 1/w)² ≥ 0`, vanishing if and only if `x = w`. -/
theorem equipartition_curv2_min {x w B : ℚ}
    (hx : 0 < x) (hw : 0 < w) (hprod : x * w = B ^ 2) :
    (1 / 12 : ℚ) * (1 / (x ^ 2) + 1 / (w ^ 2) - 1 / ((x * w) ^ 2)) -
        (1 / 12 : ℚ) * (2 / (B ^ 2) - 1 / (B ^ 4)) =
      (1 / 12 : ℚ) * (1 / x - 1 / w) ^ 2 ∧
    ((1 / 12 : ℚ) * (1 / (x ^ 2) + 1 / (w ^ 2) - 1 / ((x * w) ^ 2)) =
        (1 / 12 : ℚ) * (2 / (B ^ 2) - 1 / (B ^ 4)) ↔ x = w) := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hw0 : w ≠ 0 := ne_of_gt hw
  have hB2_pos : 0 < B ^ 2 := by linarith [mul_pos hx hw, hprod]
  have hB2_ne : B ^ 2 ≠ 0 := ne_of_gt hB2_pos
  have hB4_eq : B ^ 4 = (B ^ 2) ^ 2 := by ring
  have hdiff :
      (1 / 12 : ℚ) * (1 / (x ^ 2) + 1 / (w ^ 2) - 1 / ((x * w) ^ 2)) -
          (1 / 12 : ℚ) * (2 / (B ^ 2) - 1 / (B ^ 4)) =
        (1 / 12 : ℚ) * (1 / x - 1 / w) ^ 2 := by
    rw [hB4_eq, ← hprod]
    field_simp [hx0, hw0]
    ring
  refine ⟨hdiff, ?_⟩
  constructor
  · intro heq
    have hsq0 : (1 / x - 1 / w) ^ 2 = 0 := by linarith [hdiff, heq]
    have hsub0 : 1 / x - 1 / w = 0 := sq_eq_zero_iff.mp hsq0
    have hinv_eq : 1 / x = 1 / w := sub_eq_zero.mp hsub0
    field_simp [hx0, hw0] at hinv_eq
    exact hinv_eq.symm
  · intro hxw
    subst hxw
    have hsub0 : (1 / x - 1 / x) ^ 2 = 0 := by ring
    linarith [hdiff, hsub0]


/-! ### 6. Partial-Fraction Step Fingerprint (Bridge to `ExpressionAlgebra`) -/

/-- **Single-Step Interior Pole Expansion**:
For every `m ≥ 1` and `B : ℕ`,
`trapSum (m * B) (m * (B + 1)) = 1/(2mB) + ∑_{r=1}^{m-1} 1/(mB + r) + 1/(2m(B+1))`. -/
theorem trapSum_mul_step_eq_harmonic {m B : ℕ} (hm : 1 ≤ m) :
    trapSum (m * B) (m * (B + 1)) =
      1 / (2 * ((m * B : ℕ) : ℚ)) +
        intervalSum (fun r => 1 / ((m * B + r : ℕ) : ℚ)) 1 m +
        1 / (2 * ((m * (B + 1) : ℕ) : ℚ)) := by
  have hlt : m * B < m * (B + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hhalf : ∀ x : ℚ, (1 / 2 : ℚ) * (1 / x) = 1 / (2 * x) := fun x => by
    rw [div_mul_div_comm, one_mul]
  have hshift :
      intervalSum (fun k => 1 / (k : ℚ)) (m * B + 1) (m * (B + 1)) =
        intervalSum (fun r => 1 / ((m * B + r : ℕ) : ℚ)) 1 m := by
    unfold intervalSum
    have hsub : m * (B + 1) - (m * B + 1) = m - 1 := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hsub]
    apply Finset.sum_congr rfl
    intro j _
    have hidx : (m * B + 1) + j = m * B + (1 + j) := by omega
    rw [hidx]
  unfold trapSum trapStep
  rw [intervalSum_mul_const, intervalSum_add_distrib,
      intervalSum_shift_one (fun k : ℕ => 1 / (k : ℚ)) (m * B) (m * (B + 1)),
      intervalSum_succ_left hlt,
      intervalSum_succ_right (by omega : m * B + 1 ≤ m * (B + 1)),
      hshift, ← hhalf ((m * B : ℕ) : ℚ), ← hhalf ((m * (B + 1) : ℕ) : ℚ)]
  ring

/-- **Partial-Fraction Step Fingerprint of `γ(B, m)`**:
For every `m ≥ 1` and `B ≥ 1`, stepping the budget `B ↦ B + 1` at fixed resolution `m` yields
`γ(B + 1, m) - γ(B, m) = ((m - 1) / (2m)) * (1 / B + 1 / (B + 1))`
`  - (1 / m) * ∑_{r=1}^{m-1} 1 / (B + r / m)`. -/
theorem harmonicCocycle_succ_left_partialFrac {m B : ℕ} (hm : 1 ≤ m) (hB : 1 ≤ B) :
    harmonicCocycle (B + 1) m - harmonicCocycle B m =
      (((m : ℚ) - 1) / (2 * (m : ℚ))) * (1 / (B : ℚ) + 1 / (((B + 1 : ℕ) : ℚ))) -
        (1 / (m : ℚ)) *
          intervalSum (fun r => 1 / ((B : ℚ) + (r : ℚ) / (m : ℚ))) 1 m := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB0 : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB10 : (((B + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
  rw [harmonicCocycle_comm (B + 1) m, harmonicCocycle_comm B m,
      harmonicCocycle_succ_right_sub hm hB, trapSum_mul_step_eq_harmonic hm]
  have hsum_eq :
      intervalSum (fun r => 1 / ((m * B + r : ℕ) : ℚ)) 1 m =
        (1 / (m : ℚ)) * intervalSum (fun r => 1 / ((B : ℚ) + (r : ℚ) / (m : ℚ))) 1 m := by
    rw [← intervalSum_mul_const]
    unfold intervalSum
    apply Finset.sum_congr rfl
    intro j _
    have hfactor :
        ((m * B + (1 + j) : ℕ) : ℚ) =
          (m : ℚ) * ((B : ℚ) + ((1 + j : ℕ) : ℚ) / (m : ℚ)) := by
      rw [mul_add, mul_div_cancel₀ _ hm0]
      push_cast
      rfl
    dsimp only
    rw [hfactor, div_mul_div_comm, one_mul]
  have hbd :
      trapStep B - 1 / (2 * ((m * B : ℕ) : ℚ)) - 1 / (2 * ((m * (B + 1) : ℕ) : ℚ)) =
        (((m : ℚ) - 1) / (2 * (m : ℚ))) * (1 / (B : ℚ) + 1 / (((B + 1 : ℕ) : ℚ))) := by
    unfold trapStep
    have hc1 : ((m * B : ℕ) : ℚ) = (m : ℚ) * (B : ℚ) := by push_cast; rfl
    have hc2 : ((m * (B + 1) : ℕ) : ℚ) = (m : ℚ) * (((B + 1 : ℕ) : ℚ)) := by push_cast; rfl
    rw [hc1, hc2]
    field_simp [hm0, hB0, hB10]
    ring
  rw [hsum_eq]
  linarith [hbd]

/-- Prime-indexed specialization of `harmonicCocycle_succ_left_partialFrac`. -/
theorem harmonicCocycle_succ_left_prime (p : Primes) {B : ℕ} (hB : 1 ≤ B) :
    harmonicCocycle (B + 1) p.val - harmonicCocycle B p.val =
      (((p.val : ℚ) - 1) / (2 * (p.val : ℚ))) * (1 / (B : ℚ) + 1 / (((B + 1 : ℕ) : ℚ))) -
        (1 / (p.val : ℚ)) *
          intervalSum (fun r => 1 / ((B : ℚ) + (r : ℚ) / (p.val : ℚ))) 1 p.val :=
  harmonicCocycle_succ_left_partialFrac p.prop.one_lt.le hB

end Valuation

end ConstructiveContinuum
