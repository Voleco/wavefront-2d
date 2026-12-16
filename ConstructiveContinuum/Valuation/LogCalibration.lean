/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Valuation.HarmonicLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Purely Rational Calibration of `dLog` and Rational Haar Measure (`LogCalibration`)

File path: `ConstructiveContinuum/Valuation/LogCalibration.lean`

This file establishes Lemma 5.1 and Definition 5.2 of the manuscript **strictly inside `ℚ`**,
without touching `Real.log` or `Classical.choice`:
1. **Refinement Monotonicity & `1 / (8 B²)` Error Bound**: By reversing the second half of
   `trapSum (m * k) (m * (k + 1))` to pair `(m*k + j)` with `(m*(k+1) - j)` (constant sum
   `m*(2k + 1)`), elementary algebra yields
   `0 ≤ trapSum B (a * B) - trapSum (m * B) (a * m * B) ≤ 1 / (8 * B²)` for all `m, a, B ≥ 1`.
2. **Prime-Factorization Defect Bound**: Inducting along `ofPosNat_step`, the discrepancy between
   `wtLog B (ofPosNat n)` and `trapSum B (n * B)` is bounded by `wordLen (ofPosNat n) / (8 * B²)`.
3. **Unconditional Positivity `0 < wtLog B (dEVec B)`**: Proved purely rationally for every `B ≥ 1`.
4. **Normalized `dLog` & Rational Haar Valuation**: Exact homomorphism `dLog B : PrimeVec → ℚ`
   satisfying `dLog B (dEVec B) = 1` and multiplicative invariance `haarMeasure B`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Valuation

/-! ### 1. Symmetric Pairing & Refinement Bounds on `trapSum` -/

/-- Split off the `j = 0` head term from `Finset.range (n + 1)`. -/
theorem sum_range_head_shift (f : ℕ → ℚ) (n : ℕ) :
    (Finset.range (n + 1)).sum f = f 0 + (Finset.range n).sum (fun j => f (j + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- Reversing summation order over `Finset.range m`:
`∑_{j=0}^{m-1} g (m - 1 - j) = ∑_{j=0}^{m-1} g j`. -/
theorem sum_range_reflect_rat (g : ℕ → ℚ) (m : ℕ) :
    (Finset.range m).sum (fun j => g (m - 1 - j)) = (Finset.range m).sum g := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [sum_range_head_shift (fun j => g (n + 1 - 1 - j)) n, Finset.sum_range_succ]
    have hhead : n + 1 - 1 - 0 = n := by omega
    have hshift : (Finset.range n).sum (fun j => g (n + 1 - 1 - (j + 1))) =
        (Finset.range n).sum (fun j => g (n - 1 - j)) := by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      omega
    rw [hhead, hshift, ih]
    ring

/-- Symmetric pairing identity on a single refinement block `[m * k, m * (k + 1))`:
`trapSum (m * k) (m * (k + 1)) = (1/2) * ∑_{j=0}^{m-1} (1/(m*k + j) + 1/(m*(k+1) - j))`. -/
theorem trapSum_block_eq_symm {m k : ℕ} :
    trapSum (m * k) (m * (k + 1)) =
      (Finset.range m).sum fun j =>
        (1 / 2 : ℚ) * (1 / ((m * k + j : ℕ) : ℚ) + 1 / ((m * (k + 1) - j : ℕ) : ℚ)) := by
  unfold trapSum intervalSum trapStep
  have hlen : m * (k + 1) - m * k = m := by
    calc
      m * (k + 1) - m * k = m * k + m - m * k := by rw [Nat.mul_succ]
      _ = m := by omega
  rw [hlen]
  have hlhs :
      ((Finset.range m).sum fun j =>
        (1 / 2 : ℚ) * (1 / ((m * k + j : ℕ) : ℚ) + 1 / ((m * k + j + 1 : ℕ) : ℚ))) =
      ((Finset.range m).sum fun j => (1 / 2 : ℚ) * (1 / ((m * k + j : ℕ) : ℚ))) +
        ((Finset.range m).sum fun j => (1 / 2 : ℚ) * (1 / ((m * k + j + 1 : ℕ) : ℚ))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hrhs :
      ((Finset.range m).sum fun j =>
        (1 / 2 : ℚ) * (1 / ((m * k + j : ℕ) : ℚ) + 1 / ((m * (k + 1) - j : ℕ) : ℚ))) =
      ((Finset.range m).sum fun j => (1 / 2 : ℚ) * (1 / ((m * k + j : ℕ) : ℚ))) +
        ((Finset.range m).sum fun j => (1 / 2 : ℚ) * (1 / ((m * (k + 1) - j : ℕ) : ℚ))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hlhs, hrhs]
  congr 1
  rw [← sum_range_reflect_rat (fun j => (1 / 2 : ℚ) * (1 / ((m * k + j + 1 : ℕ) : ℚ))) m]
  apply Finset.sum_congr rfl
  intro j hj
  have hj_lt : j < m := Finset.mem_range.mp hj
  have hidx : m * k + (m - 1 - j) + 1 = m * (k + 1) - j := by
    have hmul : m * (k + 1) = m * k + m := Nat.mul_succ m k
    omega
  exact congrArg (fun n : ℕ => (1 / 2 : ℚ) * (1 / (n : ℚ))) hidx

/-- Pointwise algebraic bounds for each symmetric pair `j < m` inside block `k ≥ 1`:
`0 ≤ trapStep k / m - symmTerm j ≤ (1 / m) * (1 / 8) * (1 / k² - 1 / (k + 1)²)`. -/
theorem trapStep_sub_symm_bounds {m k j : ℕ} (hm : 0 < m) (hk : 0 < k) (hj : j < m) :
    let symmTerm : ℚ :=
      (1 / 2 : ℚ) * (1 / ((m * k + j : ℕ) : ℚ) + 1 / ((m * (k + 1) - j : ℕ) : ℚ))
    0 ≤ trapStep k / (m : ℚ) - symmTerm ∧
      trapStep k / (m : ℚ) - symmTerm ≤
        (1 / (m : ℚ)) * ((1 / 8 : ℚ) * (1 / (k : ℚ) ^ 2 - 1 / ((k + 1 : ℕ) : ℚ) ^ 2)) := by
  intro symmTerm
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  have hj_nonneg : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
  have hmj_pos : (0 : ℚ) < (m : ℚ) - (j : ℚ) := by
    have hlt : (j : ℚ) < (m : ℚ) := Nat.cast_lt.mpr hj
    linarith
  have hu_pos : (0 : ℚ) < (m : ℚ) * (k : ℚ) + (j : ℚ) := by positivity
  have hv_pos : (0 : ℚ) < (m : ℚ) * ((k + 1 : ℕ) : ℚ) - (j : ℚ) := by
    have hge : (m : ℚ) ≤ (m : ℚ) * ((k + 1 : ℕ) : ℚ) := by
      have hk1_ge : (1 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 1 ≤ k + 1)
      nlinarith [hm_pos, hk1_ge]
    linarith [hmj_pos, hge]
  have hcast_u : ((m * k + j : ℕ) : ℚ) = (m : ℚ) * (k : ℚ) + (j : ℚ) := by
    push_cast; ring
  have hcast_v : ((m * (k + 1) - j : ℕ) : ℚ) =
      (m : ℚ) * ((k + 1 : ℕ) : ℚ) - (j : ℚ) := by
    have hle : j ≤ m * (k + 1) := by
      calc
        j ≤ m := Nat.le_of_lt hj
        _ = m * 1 := (Nat.mul_one m).symm
        _ ≤ m * (k + 1) := Nat.mul_le_mul_left m (by omega)
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hcast_k1 : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by push_cast; ring
  have hdiff_eq : trapStep k / (m : ℚ) - symmTerm =
      ((2 * (k : ℚ) + 1) * ((j : ℚ) * ((m : ℚ) - (j : ℚ)))) /
        (2 * (m : ℚ) * (k : ℚ) * ((k : ℚ) + 1) *
          (((m : ℚ) * (k : ℚ) + (j : ℚ)) * ((m : ℚ) * ((k + 1 : ℕ) : ℚ) - (j : ℚ)))) := by
    dsimp only [symmTerm]
    unfold trapStep
    rw [hcast_u, hcast_v, hcast_k1]
    set u : ℚ := (m : ℚ) * (k : ℚ) + (j : ℚ) with hu_def
    set v : ℚ := (m : ℚ) * ((k : ℚ) + 1) - (j : ℚ) with hv_def
    have hm0 : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
    have hk0 : (k : ℚ) ≠ 0 := ne_of_gt hk_pos
    have hk10 : (k : ℚ) + 1 ≠ 0 := by linarith [hk_pos]
    have hu0 : u ≠ 0 := ne_of_gt hu_pos
    have hv0 : v ≠ 0 := by
      have hv_eq : v = (m : ℚ) * ((k + 1 : ℕ) : ℚ) - (j : ℚ) := by
        rw [hv_def, hcast_k1]
      rw [hv_eq]
      exact ne_of_gt hv_pos
    have hden0 : 2 * (m : ℚ) * (k : ℚ) * ((k : ℚ) + 1) * (u * v) ≠ 0 :=
      mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hm0) hk0) hk10)
        (mul_ne_zero hu0 hv0)
    rw [eq_div_iff hden0]
    have hA : (1 / 2 : ℚ) * (1 / (k : ℚ) + 1 / ((k : ℚ) + 1)) / (m : ℚ) *
        (2 * (m : ℚ) * (k : ℚ) * ((k : ℚ) + 1) * (u * v)) =
        (2 * (k : ℚ) + 1) * (u * v) := by
      calc
        (1 / 2 : ℚ) * (1 / (k : ℚ) + 1 / ((k : ℚ) + 1)) / (m : ℚ) *
            (2 * (m : ℚ) * (k : ℚ) * ((k : ℚ) + 1) * (u * v))
          = ((1 / 2 : ℚ) * (1 / (k : ℚ) + 1 / ((k : ℚ) + 1)) / (m : ℚ) * (m : ℚ)) *
              (2 * (k : ℚ) * ((k : ℚ) + 1)) * (u * v) := by ring
        _ = (1 / 2 : ℚ) * (1 / (k : ℚ) + 1 / ((k : ℚ) + 1)) *
              (2 * (k : ℚ) * ((k : ℚ) + 1)) * (u * v) := by rw [div_mul_cancel₀ _ hm0]
        _ = ((1 / (k : ℚ) * (k : ℚ)) * ((k : ℚ) + 1) +
              (1 / ((k : ℚ) + 1) * ((k : ℚ) + 1)) * (k : ℚ)) * (u * v) := by ring
        _ = (1 * ((k : ℚ) + 1) + 1 * (k : ℚ)) * (u * v) := by
              rw [one_div_mul_cancel hk0, one_div_mul_cancel hk10]
        _ = (2 * (k : ℚ) + 1) * (u * v) := by ring
    have hB_term : (1 / 2 : ℚ) * (1 / u + 1 / v) *
        (2 * (m : ℚ) * (k : ℚ) * ((k : ℚ) + 1) * (u * v)) =
        (v + u) * ((m : ℚ) * (k : ℚ) * ((k : ℚ) + 1)) := by
      calc
        (1 / 2 : ℚ) * (1 / u + 1 / v) *
            (2 * (m : ℚ) * (k : ℚ) * ((k : ℚ) + 1) * (u * v))
          = ((1 / u * u) * v + (1 / v * v) * u) *
              ((m : ℚ) * (k : ℚ) * ((k : ℚ) + 1)) := by ring
        _ = (1 * v + 1 * u) * ((m : ℚ) * (k : ℚ) * ((k : ℚ) + 1)) := by
              rw [one_div_mul_cancel hu0, one_div_mul_cancel hv0]
        _ = (v + u) * ((m : ℚ) * (k : ℚ) * ((k : ℚ) + 1)) := by ring
    rw [sub_mul, hA, hB_term, hu_def, hv_def]
    ring
  rw [hdiff_eq]
  constructor
  · positivity
  · have hjm : 4 * ((j : ℚ) * ((m : ℚ) - (j : ℚ))) ≤ (m : ℚ) ^ 2 := by
      have hsq : 0 ≤ ((m : ℚ) - 2 * (j : ℚ)) ^ 2 := sq_nonneg _
      linarith [hsq]
    have huv : (m : ℚ) ^ 2 * (k : ℚ) * ((k : ℚ) + 1) ≤
        ((m : ℚ) * (k : ℚ) + (j : ℚ)) * ((m : ℚ) * ((k + 1 : ℕ) : ℚ) - (j : ℚ)) := by
      rw [hcast_k1]
      have hprod : 0 ≤ (j : ℚ) * ((m : ℚ) - (j : ℚ)) :=
        mul_nonneg hj_nonneg (le_of_lt hmj_pos)
      have hexpand : ((m : ℚ) * (k : ℚ) + (j : ℚ)) *
          ((m : ℚ) * ((k : ℚ) + 1) - (j : ℚ)) =
          (m : ℚ) ^ 2 * (k : ℚ) * ((k : ℚ) + 1) +
            (j : ℚ) * ((m : ℚ) - (j : ℚ)) := by ring
      linarith [hprod, hexpand]
    have htele_eq :
        (1 / (m : ℚ)) *
            ((1 / 8 : ℚ) * (1 / (k : ℚ) ^ 2 - 1 / ((k + 1 : ℕ) : ℚ) ^ 2)) =
          (2 * (k : ℚ) + 1) / (8 * (m : ℚ) * (k : ℚ) ^ 2 * ((k : ℚ) + 1) ^ 2) := by
      rw [hcast_k1]
      have hm0 : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
      have hk0 : (k : ℚ) ≠ 0 := ne_of_gt hk_pos
      have hk10 : (k : ℚ) + 1 ≠ 0 := by linarith [hk_pos]
      field_simp [hm0, hk0, hk10]
      ring
    rw [htele_eq]
    have hden1_pos : (0 : ℚ) < 2 * (m : ℚ) * (k : ℚ) * ((k : ℚ) + 1) *
        (((m : ℚ) * (k : ℚ) + (j : ℚ)) * ((m : ℚ) * ((k + 1 : ℕ) : ℚ) - (j : ℚ))) := by
      positivity
    have hden2_pos : (0 : ℚ) < 8 * (m : ℚ) * (k : ℚ) ^ 2 * ((k : ℚ) + 1) ^ 2 := by
      positivity
    rw [div_le_div_iff₀ hden1_pos hden2_pos]
    have hstep1 : (2 * (k : ℚ) + 1) * ((j : ℚ) * ((m : ℚ) - (j : ℚ))) *
          (8 * (m : ℚ) * (k : ℚ) ^ 2 * ((k : ℚ) + 1) ^ 2) ≤
        (2 * (k : ℚ) + 1) * (m : ℚ) ^ 2 *
          (2 * (m : ℚ) * (k : ℚ) ^ 2 * ((k : ℚ) + 1) ^ 2) := by
      have hfac : (0 : ℚ) ≤
          (2 * (k : ℚ) + 1) * (2 * (m : ℚ) * (k : ℚ) ^ 2 * ((k : ℚ) + 1) ^ 2) := by
        positivity
      nlinarith [hjm, hfac]
    have hstep2 : (2 * (k : ℚ) + 1) * (m : ℚ) ^ 2 *
          (2 * (m : ℚ) * (k : ℚ) ^ 2 * ((k : ℚ) + 1) ^ 2) ≤
        (2 * (k : ℚ) + 1) * (2 * (m : ℚ) * (k : ℚ) * ((k : ℚ) + 1) *
          (((m : ℚ) * (k : ℚ) + (j : ℚ)) * ((m : ℚ) * ((k + 1 : ℕ) : ℚ) - (j : ℚ)))) := by
      have hfac : (0 : ℚ) ≤
          (2 * (k : ℚ) + 1) * (2 * (m : ℚ) * (k : ℚ) * ((k : ℚ) + 1)) := by
        positivity
      have hmull := mul_le_mul_of_nonneg_left huv hfac
      have hid1 : (2 * (k : ℚ) + 1) * (m : ℚ) ^ 2 *
          (2 * (m : ℚ) * (k : ℚ) ^ 2 * ((k : ℚ) + 1) ^ 2) =
        (2 * (k : ℚ) + 1) * (2 * (m : ℚ) * (k : ℚ) * ((k : ℚ) + 1)) *
          ((m : ℚ) ^ 2 * (k : ℚ) * ((k : ℚ) + 1)) := by ring
      have hid2 : (2 * (k : ℚ) + 1) * (2 * (m : ℚ) * (k : ℚ) * ((k : ℚ) + 1)) *
          (((m : ℚ) * (k : ℚ) + (j : ℚ)) * ((m : ℚ) * ((k + 1 : ℕ) : ℚ) - (j : ℚ))) =
        (2 * (k : ℚ) + 1) * (2 * (m : ℚ) * (k : ℚ) * ((k : ℚ) + 1) *
          (((m : ℚ) * (k : ℚ) + (j : ℚ)) * ((m : ℚ) * ((k + 1 : ℕ) : ℚ) - (j : ℚ)))) := by
        ring
      linarith [hmull, hid1, hid2]
    exact le_trans hstep1 hstep2

/-- Single-block refinement bound: for `m ≥ 1` and `k ≥ 1`,
`0 ≤ trapStep k - trapSum (m * k) (m * (k + 1)) ≤ (1 / 8) * (1 / k² - 1 / (k + 1)²)`. -/
theorem trapStep_sub_block_bounds {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    0 ≤ trapStep k - trapSum (m * k) (m * (k + 1)) ∧
      trapStep k - trapSum (m * k) (m * (k + 1)) ≤
        (1 / 8 : ℚ) * (1 / (k : ℚ) ^ 2 - 1 / ((k + 1 : ℕ) : ℚ) ^ 2) := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hconst_lhs :
      (Finset.range m).sum (fun _ => trapStep k / (m : ℚ)) = trapStep k := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hm0]
  have hconst_rhs :
      (Finset.range m).sum
          (fun _ => (1 / (m : ℚ)) *
            ((1 / 8 : ℚ) * (1 / (k : ℚ) ^ 2 - 1 / ((k + 1 : ℕ) : ℚ) ^ 2))) =
        (1 / 8 : ℚ) * (1 / (k : ℚ) ^ 2 - 1 / ((k + 1 : ℕ) : ℚ) ^ 2) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        mul_one_div_cancel hm0, one_mul]
  rw [trapSum_block_eq_symm, ← hconst_lhs, ← Finset.sum_sub_distrib]
  constructor
  · apply Finset.sum_nonneg
    intro j hj
    exact (trapStep_sub_symm_bounds hm hk (Finset.mem_range.mp hj)).1
  · rw [← hconst_rhs]
    apply Finset.sum_le_sum
    intro j hj
    exact (trapStep_sub_symm_bounds hm hk (Finset.mem_range.mp hj)).2

/-- **Global Scale Refinement Theorem** (Rational counterpart of Lemma 5.1):
For any budget `B ≥ 1`, scale `m ≥ 1`, and integer multiplier `a ≥ 1`,
`0 ≤ trapSum B (a * B) - trapSum (m * B) (a * m * B) ≤ 1 / (8 * B²)`. -/
theorem trapSum_scale_bounds {B m a : ℕ} (hB : 0 < B) (hm : 0 < m) (ha : 1 ≤ a) :
    0 ≤ trapSum B (a * B) - trapSum (m * B) (a * m * B) ∧
      trapSum B (a * B) - trapSum (m * B) (a * m * B) ≤ 1 / (8 * (B : ℚ) ^ 2) := by
  have hle : B ≤ a * B := by
    calc
      B = 1 * B := (Nat.one_mul B).symm
      _ ≤ a * B := Nat.mul_le_mul_right B ha
  have hblock : trapSum (m * B) (a * m * B) =
      intervalSum (fun k => trapSum (m * k) (m * (k + 1))) B (a * B) := by
    unfold trapSum
    have hmul : a * m * B = m * (a * B) := by ring
    rw [hmul, intervalSum_mul_block hle m trapStep]
  rw [hblock]
  unfold trapSum
  rw [← intervalSum_sub_eq]
  constructor
  · apply intervalSum_nonneg
    intro k hk _
    have hk_pos : 0 < k := Nat.lt_of_lt_of_le hB hk
    exact (trapStep_sub_block_bounds hm hk_pos).1
  · have hsum_le :
        intervalSum (fun k => trapStep k - trapSum (m * k) (m * (k + 1))) B (a * B) ≤
          intervalSum
            (fun k => (1 / 8 : ℚ) * (1 / (k : ℚ) ^ 2 - 1 / ((k + 1 : ℕ) : ℚ) ^ 2))
            B (a * B) := by
      apply intervalSum_le_intervalSum
      intro k hk _
      have hk_pos : 0 < k := Nat.lt_of_lt_of_le hB hk
      exact (trapStep_sub_block_bounds hm hk_pos).2
    rw [intervalSum_mul_const,
        intervalSum_sub_telescope hle (fun k => 1 / (k : ℚ) ^ 2)] at hsum_le
    have htail_nonneg : (0 : ℚ) ≤ 1 / ((a * B : ℕ) : ℚ) ^ 2 := by positivity
    have hhalf_eq : (1 / 8 : ℚ) * (1 / (B : ℚ) ^ 2) = 1 / (8 * (B : ℚ) ^ 2) := by ring
    have htarget : (1 / 8 : ℚ) * (1 / (B : ℚ) ^ 2 - 1 / ((a * B : ℕ) : ℚ) ^ 2) ≤
        1 / (8 * (B : ℚ) ^ 2) := by
      linarith [htail_nonneg, hhalf_eq]
    exact le_trans hsum_le htarget

/-! ### 2. Prime-Factorization Defect Bound & Strict Positivity of `wtLog B (dEVec B)` -/

/-- Comparing `wtLog B (ofPosNat n)` with the direct composite sum `trapSum B (n * B)`:
for every `B ≥ 1` and `n ≥ 1`, `trapSum B (n * B) ≤ wtLog B (ofPosNat n)` and their difference
is at most `L(n) / (8 * B²)`. -/
theorem wtLog_ofPosNat_bounds {B n : ℕ} (hB : 0 < B) (hn : 0 < n) :
    trapSum B (n * B) ≤ wtLog B (ofPosNat n) ∧
      wtLog B (ofPosNat n) - trapSum B (n * B) ≤
        (PrimeVec.wordLen (ofPosNat n) : ℚ) / (8 * (B : ℚ) ^ 2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : 2 ≤ n
    · have hp : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
      let p : Primes := ⟨n.minFac, hp⟩
      let q : ℕ := n / n.minFac
      have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmul : p.val * q = n := Nat.mul_div_cancel' hdvd
      have hq_lt : q < n := Nat.div_lt_self hn hp.one_lt
      have hq_pos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with h0 | hpos
        · rw [h0, Nat.mul_zero] at hmul; omega
        · exact hpos
      have ihq := ih q hq_lt hq_pos
      have hB_le_qB : B ≤ q * B := by
        calc
          B = 1 * B := (Nat.one_mul B).symm
          _ ≤ q * B := Nat.mul_le_mul_right B hq_pos
      have hqB_le_nB : q * B ≤ n * B := Nat.mul_le_mul_right B (Nat.le_of_lt hq_lt)
      have hsplit : trapSum B (n * B) =
          trapSum B (q * B) + trapSum (q * B) (p.val * q * B) := by
        have hmulB : p.val * q * B = n * B := by rw [hmul]
        rw [hmulB]
        exact (intervalSum_add_adjacent hB_le_qB hqB_le_nB trapStep).symm
      have hscale := trapSum_scale_bounds hB hq_pos (Nat.le_of_lt hp.one_lt)
      have hwt : wtLog B (ofPosNat n) = wtLogPrime B p + wtLog B (ofPosNat q) := by
        rw [ofPosNat_step h2, wtLog_add, wtLog_single]
        dsimp only [p, q]
        ring
      have hlen : (PrimeVec.wordLen (ofPosNat n) : ℚ) =
          1 + (PrimeVec.wordLen (ofPosNat q) : ℚ) := by
        rw [wordLen_ofPosNat_step h2]
        push_cast
        rfl
      rw [hwt, hsplit, hlen]
      unfold wtLogPrime
      constructor
      · linarith [hscale.1, ihq.1]
      · have hadd_div : (1 + (PrimeVec.wordLen (ofPosNat q) : ℚ)) / (8 * (B : ℚ) ^ 2) =
            1 / (8 * (B : ℚ) ^ 2) +
              (PrimeVec.wordLen (ofPosNat q) : ℚ) / (8 * (B : ℚ) ^ 2) :=
          add_div 1 _ _
        rw [hadd_div]
        linarith [hscale.2, ihq.2]
    · have hn1 : n = 1 := by omega
      subst hn1
      rw [ofPosNat_one, wtLog_zero, PrimeVec.wordLen_zero, Nat.one_mul]
      unfold trapSum
      rw [intervalSum_self]
      simp

/-- Lower bound on the main trapezoidal increment:
`trapSum (B * B) ((B + 1) * B) > 1 / (B + 1)`. -/
theorem trapSum_step_gt {B : ℕ} (hB : 0 < B) :
    1 / ((B + 1 : ℕ) : ℚ) < trapSum (B * B) ((B + 1) * B) := by
  have hlt : B * B < (B + 1) * B := by nlinarith [hB]
  have hconst :
      intervalSum (fun _ => 1 / ((B + 1 : ℕ) : ℚ) / (B : ℚ)) (B * B) ((B + 1) * B) =
        1 / ((B + 1 : ℕ) : ℚ) := by
    rw [intervalSum_const (Nat.le_of_lt hlt)]
    have hsub : (B + 1) * B - B * B = B := by ring_nf; omega
    have hb0 : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB)
    rw [hsub, mul_comm, div_mul_cancel₀ _ hb0]
  rw [← hconst]
  unfold trapSum
  apply intervalSum_lt_intervalSum hlt
  intro k hk_lo hk_hi
  unfold trapStep
  have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by nlinarith [hB, hk_lo])
  have hk1_pos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
  have hB1B_pos : (0 : ℚ) < ((B + 1 : ℕ) : ℚ) * (B : ℚ) := by positivity
  have hk_lt : (k : ℚ) < ((B + 1 : ℕ) : ℚ) * (B : ℚ) := by exact_mod_cast hk_hi
  have hk1_le : ((k + 1 : ℕ) : ℚ) ≤ ((B + 1 : ℕ) : ℚ) * (B : ℚ) := by
    exact_mod_cast (by omega : k + 1 ≤ (B + 1) * B)
  have h1 : 1 / (((B + 1 : ℕ) : ℚ) * (B : ℚ)) < 1 / (k : ℚ) := by
    rw [div_lt_div_iff₀ hB1B_pos hk_pos, one_mul, one_mul]
    exact hk_lt
  have h2 : 1 / (((B + 1 : ℕ) : ℚ) * (B : ℚ)) ≤ 1 / ((k + 1 : ℕ) : ℚ) := by
    rw [div_le_div_iff₀ hB1B_pos hk1_pos, one_mul, one_mul]
    exact hk1_le
  have hdiv_eq : 1 / ((B + 1 : ℕ) : ℚ) / (B : ℚ) = 1 / (((B + 1 : ℕ) : ℚ) * (B : ℚ)) :=
    div_div 1 _ _
  rw [hdiv_eq]
  linarith [h1, h2]

/-- **Purely Rational Lemma 5.1 (Positivity of `wtLog B (dEVec B)`)**:
For every budget `B ≥ 1`, `0 < wtLog B (dEVec B)` holds strictly inside `ℚ`. -/
theorem wtLog_dEVec_pos {B : ℕ} (hB : 0 < B) : 0 < wtLog B (dEVec B) := by
  have hB_ne : B ≠ 0 := Nat.ne_of_gt hB
  unfold dEVec
  simp only [hB_ne, ↓reduceIte]
  rw [wtLog_nsmul, wtLog_sub]
  have hB_q : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr hB
  suffices hstep : 0 < wtLog B (ofPosNat (B + 1)) - wtLog B (ofPosNat B) by
    exact mul_pos hB_q hstep
  by_cases hB1 : B = 1
  · subst hB1
    rw [ofPosNat_one, wtLog_zero, sub_zero]
    change 0 < wtLog 1 (ofPosNat Primes.p2.val)
    rw [ofPosNat_prime, wtLog_single, Int.cast_one, one_mul]
    exact wtLogPrime_pos Nat.one_pos Primes.p2
  · have hB2 : 2 ≤ B := by omega
    have hb_upper := (wtLog_ofPosNat_bounds hB hB).2
    have hb1_lower := (wtLog_ofPosNat_bounds hB (by omega : 0 < B + 1)).1
    have hsplit : trapSum B ((B + 1) * B) =
        trapSum B (B * B) + trapSum (B * B) ((B + 1) * B) := by
      have h1 : B ≤ B * B := by nlinarith [hB]
      have h2 : B * B ≤ (B + 1) * B := by nlinarith [hB]
      exact (intervalSum_add_adjacent h1 h2 trapStep).symm
    have hlen_le : (PrimeVec.wordLen (ofPosNat B) : ℚ) + 1 ≤ (B : ℚ) := by
      have hlt : PrimeVec.wordLen (ofPosNat B) + 1 ≤ B := wordLen_ofPosNat_lt hB
      exact_mod_cast hlt
    have hlen_lt : (PrimeVec.wordLen (ofPosNat B) : ℚ) ≤ (B : ℚ) - 1 := by
      linarith [hlen_le]
    have herr_le : (PrimeVec.wordLen (ofPosNat B) : ℚ) / (8 * (B : ℚ) ^ 2) <
        1 / ((B + 1 : ℕ) : ℚ) := by
      have hden1 : (0 : ℚ) < 8 * (B : ℚ) ^ 2 := by positivity
      have hden2 : (0 : ℚ) < ((B + 1 : ℕ) : ℚ) := by positivity
      rw [div_lt_div_iff₀ hden1 hden2]
      have hcast : ((B + 1 : ℕ) : ℚ) = (B : ℚ) + 1 := by push_cast; ring
      rw [hcast]
      have hB2_q : (2 : ℚ) ≤ (B : ℚ) := by exact_mod_cast hB2
      nlinarith [hB2_q, hlen_lt]
    have hmain := trapSum_step_gt hB
    linarith [hb_upper, hb1_lower, hsplit, herr_le, hmain]

theorem wtLog_dEVec_ne_zero {B : ℕ} (hB : 0 < B) : wtLog B (dEVec B) ≠ 0 :=
  ne_of_gt (wtLog_dEVec_pos hB)

/-! ### 3. Normalized Rational Logarithm `dLog` and Rational Haar Measure -/

/-- **Normalized Rational Discrete Logarithm `dLog B`** (Definition 5.2, Equation 12):
`dLog B x = wtLog B x / wtLog B (dEVec B)` (`0` when `B = 0`). -/
def dLog (B : ℕ) (v : PrimeVec) : ℚ :=
  wtLog B v / wtLog B (dEVec B)

@[simp]
theorem dLog_zero (B : ℕ) : dLog B 0 = 0 := by
  simp [dLog]

/-- Exact group homomorphism property: `dLog B (v + w) = dLog B v + dLog B w`. -/
theorem dLog_add (B : ℕ) (v w : PrimeVec) :
    dLog B (v + w) = dLog B v + dLog B w := by
  unfold dLog
  rw [wtLog_add, add_div]

theorem dLog_neg (B : ℕ) (v : PrimeVec) : dLog B (-v) = -dLog B v := by
  unfold dLog
  rw [wtLog_neg, neg_div]

theorem dLog_sub (B : ℕ) (v w : PrimeVec) : dLog B (v - w) = dLog B v - dLog B w := by
  unfold dLog
  rw [wtLog_sub, sub_div]

theorem dLog_nsmul (B n : ℕ) (v : PrimeVec) :
    dLog B (n • v) = (n : ℚ) * dLog B v := by
  unfold dLog
  rw [wtLog_nsmul, mul_div_assoc]

theorem dLog_zsmul (B : ℕ) (z : ℤ) (v : PrimeVec) :
    dLog B (z • v) = (z : ℚ) * dLog B v := by
  unfold dLog
  rw [wtLog_zsmul, mul_div_assoc]

/-- Bundle `dLog B` as a canonical `AddMonoidHom` `PrimeVec →+ ℚ`. -/
def dLogHom (B : ℕ) : PrimeVec →+ ℚ where
  toFun := dLog B
  map_zero' := dLog_zero B
  map_add' := dLog_add B

/-- **Exact Unit Calibration**: `dLog B (dEVec B) = 1` for every budget `B ≥ 1`. -/
@[simp]
theorem dLog_dEVec {B : ℕ} (hB : 0 < B) : dLog B (dEVec B) = 1 := by
  unfold dLog
  exact div_self (wtLog_dEVec_ne_zero hB)

/-- Strict positivity on every prime generator: `0 < dLog B (single p 1)` for `B ≥ 1`. -/
theorem dLog_prime_pos {B : ℕ} (hB : 0 < B) (p : Primes) :
    0 < dLog B (PrimeVec.single p 1) := by
  unfold dLog
  rw [wtLog_single, Int.cast_one, one_mul]
  exact div_pos (wtLogPrime_pos hB p) (wtLog_dEVec_pos hB)

/-- **Rational Haar Valuation `haarMeasure B`** (Definition 5.2):
Measures a multiplicative interval `[x₁, x₂]` on `PrimeVec` via `dLog B (x₂ - x₁) ∈ ℚ`. -/
def haarMeasure (B : ℕ) (x₁ x₂ : PrimeVec) : ℚ :=
  dLog B (x₂ - x₁)

@[simp]
theorem haarMeasure_self (B : ℕ) (x : PrimeVec) :
    haarMeasure B x x = 0 := by
  unfold haarMeasure
  rw [sub_self, dLog_zero]

/-- **Exact Multiplicative Translation Invariance (Haar Property)**:
Shifting both endpoints by `a` (`(a * x₁, a * x₂)`, written `a + x₁, a + x₂` in `PrimeVec`)
leaves `haarMeasure B` strictly invariant with zero error at every finite budget `B`. -/
@[simp]
theorem haarMeasure_translate (B : ℕ) (a x₁ x₂ : PrimeVec) :
    haarMeasure B (a + x₁) (a + x₂) = haarMeasure B x₁ x₂ := by
  unfold haarMeasure
  have hcancel : (a + x₂) - (a + x₁) = x₂ - x₁ := by
    ext p
    simp only [PrimeVec.sub_apply, PrimeVec.add_apply]
    omega
  rw [hcancel]

/-- **Exact Interval Additivity of Rational Haar Valuation**:
For any three points `x₁, x₂, x₃`, the measures over `[x₁, x₂]` and `[x₂, x₃]` sum
identically to the measure over `[x₁, x₃]`. -/
theorem haarMeasure_trans (B : ℕ) (x₁ x₂ x₃ : PrimeVec) :
    haarMeasure B x₁ x₂ + haarMeasure B x₂ x₃ = haarMeasure B x₁ x₃ := by
  unfold haarMeasure
  rw [← dLog_add]
  have hcancel : (x₂ - x₁) + (x₃ - x₂) = x₃ - x₁ := by
    ext p
    simp only [PrimeVec.add_apply, PrimeVec.sub_apply]
    omega
  rw [hcancel]

end Valuation

end ConstructiveContinuum
