/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Valuation.PreLimitField
public import ConstructiveContinuum.Bridge.RealZetaBridge
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Bridge to Classical `Real.log` and `Real.exp 1` (`RealLogBridge`)

File path: `ConstructiveContinuum/Bridge/RealLogBridge.lean`

**Architectural Isolation Notice**: This file lives inside `Bridge/` and connects our purely
rational, choice-free discrete logarithm `dLog B` and Euler base `dE B` to Mathlib's classical
`Real.log` and `Real.exp`:

1. **Elementary Sandwich on Refined Grids**: Using only `Real.add_one_le_exp` (`1 + x ≤ exp x`),
   we prove `trapSum (m * B) (a * m * B) → Real.log a` as `m → ∞`.
2. **Transfer of Purely Rational `1 / (8 B²)` Bounds**: Passing `m → ∞` in
   `LogCalibration.trapSum_scale_bounds` immediately yields
   `0 ≤ wtLogPrime B p - Real.log p ≤ 1 / (8 * B²)`.
3. **Sublinear Word-Length Bound (`2^L(n) ≤ n`)**: Proves `L(ofPosNat n)² ≤ 4 * n`, ensuring
   `|wtLog B (dEVec B) - Real.log (dE B)| = O(B⁻¹/²) → 0`.
4. **Unconditional Convergence Theorems** (Lemma 5.1 & Theorem 5.6):
   * `wtLog B v → Real.log v.toRat` as `B → ∞` for every `v : PrimeVec`;
   * `wtLog B (dEVec B) → 1` and `(dE B : ℝ) → Real.exp 1` as `B → ∞`;
   * **Main Theorem**: `dLog B v → Real.log v.toRat` as `B → ∞` for every `v : PrimeVec`;
   * **2D Readout Convergence**: `bdLog B P → ( (1/2) ln(xw), (1/2) ln(x/w) )`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Bridge

open Filter Topology
open _root_.ConstructiveContinuum.Valuation

/-! ### 0. Sublinear Prime-Factorization Word-Length Bound (`2^L(n) ≤ n`) -/

/-- Because every prime satisfies `p ≥ 2`, any `n ≥ 1` obeys `2 ^ wordLen(ofPosNat n) ≤ n`. -/
theorem two_pow_wordLen_ofPosNat_le {n : ℕ} (hn : 0 < n) :
    2 ^ PrimeVec.wordLen (ofPosNat n) ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : 2 ≤ n
    · have hp : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
      have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hdvd
      have hq_lt : n / n.minFac < n := Nat.div_lt_self hn hp.one_lt
      have hq_pos : 0 < n / n.minFac := by
        rcases Nat.eq_zero_or_pos (n / n.minFac) with h0 | hpos
        · rw [h0, Nat.mul_zero] at hmul; omega
        · exact hpos
      rw [wordLen_ofPosNat_step h2, Nat.pow_add, pow_one]
      calc
        2 * 2 ^ PrimeVec.wordLen (ofPosNat (n / n.minFac))
          ≤ 2 * (n / n.minFac) := Nat.mul_le_mul_left 2 (ih _ hq_lt hq_pos)
        _ ≤ n.minFac * (n / n.minFac) := Nat.mul_le_mul_right _ hp.two_le
        _ = n := hmul
    · have hn1 : n = 1 := by omega
      subst hn1
      simp [ofPosNat_one]

/-- Elementary exponential dominance: `k * k ≤ 4 * 2^k` for every natural number `k : ℕ`. -/
theorem sq_le_four_mul_two_pow (k : ℕ) : k * k ≤ 4 * 2 ^ k := by
  induction k with
  | zero => omega
  | succ j ih =>
    by_cases hj : j < 3
    · by_cases hj0 : j = 0
      · subst hj0; omega
      · by_cases hj1 : j = 1
        · subst hj1; omega
        · have hj2 : j = 2 := by omega
          subst hj2; omega
    · have h2j : 2 * j + 1 ≤ 4 * 2 ^ j := by
        have hlin : j + 1 ≤ 2 ^ j := by
          clear ih hj
          induction j with
          | zero => omega
          | succ r ihr =>
            rw [pow_succ]
            have hp : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
            omega
        omega
      have hexp : (j + 1) * (j + 1) = j * j + (2 * j + 1) := by ring
      rw [hexp, pow_succ]
      omega

/-- Sublinear word-length bound: `(wordLen (ofPosNat n))² ≤ 4 * n` for `n ≥ 1`. -/
theorem sq_wordLen_ofPosNat_le {n : ℕ} (hn : 0 < n) :
    PrimeVec.wordLen (ofPosNat n) * PrimeVec.wordLen (ofPosNat n) ≤ 4 * n :=
  le_trans (sq_le_four_mul_two_pow _) (Nat.mul_le_mul_left 4 (two_pow_wordLen_ofPosNat_le hn))

/-- Subquadratic word-length bound on `dEVec B`:
`(wordLen (dEVec B))² ≤ 16 * B² * (B + 1)` for every `B ≥ 1`. -/
theorem sq_wordLen_dEVec_le {B : ℕ} (hB : 1 ≤ B) :
    (PrimeVec.wordLen (dEVec B)) ^ 2 ≤ 16 * (B ^ 2) * (B + 1) := by
  have hB_ne : B ≠ 0 := by omega
  have hnsmul : ∀ m : ℕ, ∀ u : PrimeVec,
      PrimeVec.wordLen (m • u) ≤ m * PrimeVec.wordLen u := by
    intro m u
    induction m with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul]
      have htri := PrimeVec.wordLen_add_le (k • u) u
      have hmul : (k + 1) * PrimeVec.wordLen u =
          k * PrimeVec.wordLen u + PrimeVec.wordLen u := Nat.succ_mul k _
      omega
  have hdE_len : PrimeVec.wordLen (dEVec B) ≤
      B * (PrimeVec.wordLen (ofPosNat (B + 1)) + PrimeVec.wordLen (ofPosNat B)) := by
    unfold dEVec
    simp only [hB_ne, ↓reduceIte]
    have h1 := hnsmul B (ofPosNat (B + 1) - ofPosNat B)
    rw [sub_eq_add_neg] at h1
    have h2 := PrimeVec.wordLen_add_le (ofPosNat (B + 1)) (-ofPosNat B)
    rw [PrimeVec.wordLen_neg] at h2
    exact le_trans h1 (Nat.mul_le_mul_left B h2)
  let L₁ : ℕ := PrimeVec.wordLen (ofPosNat (B + 1))
  let L₂ : ℕ := PrimeVec.wordLen (ofPosNat B)
  have hsq1 : L₁ * L₁ ≤ 4 * (B + 1) := sq_wordLen_ofPosNat_le (by omega)
  have hsq2 : L₂ * L₂ ≤ 4 * B := sq_wordLen_ofPosNat_le hB
  have hcauchy : (L₁ + L₂) ^ 2 ≤ 16 * (B + 1) := by
    have hdiff_sq : 0 ≤ ((L₁ : ℤ) - (L₂ : ℤ)) ^ 2 := sq_nonneg _
    have hsum_z : ((L₁ + L₂ : ℕ) : ℤ) ^ 2 ≤ 2 * ((L₁ : ℤ) ^ 2 + (L₂ : ℤ) ^ 2) := by
      push_cast
      nlinarith [hdiff_sq]
    have hsum_n : (L₁ + L₂) ^ 2 ≤ 2 * (L₁ * L₁ + L₂ * L₂) := by
      have hz : ((L₁ + L₂ : ℕ) : ℤ) ^ 2 ≤ ((2 * (L₁ * L₁ + L₂ * L₂) : ℕ) : ℤ) := by
        push_cast
        linarith [hsum_z, sq (L₁ : ℤ), sq (L₂ : ℤ)]
      exact_mod_cast hz
    omega
  calc
    (PrimeVec.wordLen (dEVec B)) ^ 2
      ≤ (B * (L₁ + L₂)) ^ 2 := Nat.pow_le_pow_left hdE_len 2
    _ = (B ^ 2) * ((L₁ + L₂) ^ 2) := Nat.mul_pow B (L₁ + L₂) 2
    _ ≤ (B ^ 2) * (16 * (B + 1)) := Nat.mul_le_mul_left (B ^ 2) hcauchy
    _ = 16 * (B ^ 2) * (B + 1) := by ring

/-! ### 1. Fundamental Logarithm Inequalities from `1 + x ≤ exp x` -/

/-- Classical lower & upper bounds on `log ((k + 1) / k)` for `k ≥ 1`:
`1 / (k + 1) ≤ Real.log ((k + 1) / k) ≤ 1 / k`, proved purely from `Real.add_one_le_exp`. -/
theorem inv_succ_le_log_div_le_inv {k : ℕ} (hk : 1 ≤ k) :
    1 / (((k + 1 : ℕ) : ℝ)) ≤ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ∧
      Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hdiv_pos : 0 < ((k + 1 : ℕ) : ℝ) / (k : ℝ) := div_pos hk1_pos hk_pos
  constructor
  · have hexp := Real.add_one_le_exp (-(1 / ((k + 1 : ℕ) : ℝ)))
    have hlhs : -(1 / ((k + 1 : ℕ) : ℝ)) + 1 = (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      rw [hcast]
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := ne_of_gt (by linarith)
      field_simp [hk1_ne]
      ring
    rw [hlhs] at hexp
    have hlog := Real.log_le_log (div_pos hk_pos hk1_pos) hexp
    rw [Real.log_exp, Real.log_div (ne_of_gt hk_pos) (ne_of_gt hk1_pos)] at hlog
    have hlog_flip : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) =
        Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) :=
      Real.log_div (ne_of_gt hk1_pos) (ne_of_gt hk_pos)
    linarith [hlog, hlog_flip]
  · have hexp := Real.add_one_le_exp (1 / (k : ℝ))
    have hlhs : 1 / (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by
      rw [hcast]
      have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      field_simp [hk_ne]
      ring
    rw [hlhs] at hexp
    have hlog := Real.log_le_log hdiv_pos hexp
    rwa [Real.log_exp] at hlog

/-- Pointwise sandwich comparing `(trapStep k : ℝ)` with `Real.log (k + 1) - Real.log k`. -/
theorem trapStep_sub_log_bounds {k : ℕ} (hk : 1 ≤ k) :
    -(1 / 2 : ℝ) * (1 / (k : ℝ) - 1 / (((k + 1 : ℕ) : ℝ))) ≤
        ((trapStep k : ℚ) : ℝ) - (Real.log (((k + 1 : ℕ) : ℝ)) - Real.log (k : ℝ)) ∧
      ((trapStep k : ℚ) : ℝ) - (Real.log (((k + 1 : ℕ) : ℝ)) - Real.log (k : ℝ)) ≤
        (1 / 2 : ℝ) * (1 / (k : ℝ) - 1 / (((k + 1 : ℕ) : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨hlo, hhi⟩ := inv_succ_le_log_div_le_inv hk
  rw [Real.log_div (ne_of_gt hk1_pos) (ne_of_gt hk_pos)] at hlo hhi
  have htrap : ((trapStep k : ℚ) : ℝ) =
      (1 / 2 : ℝ) * (1 / (k : ℝ) + 1 / (((k + 1 : ℕ) : ℝ))) := by
    unfold trapStep
    push_cast
    rfl
  rw [htrap]
  constructor <;> linarith [hlo, hhi]

/-- Telescoping sum of `Real.log (k + 1) - Real.log k` over `k ∈ [N, a * N)` equals `Real.log a`. -/
theorem sum_log_diff_eq_log {N a : ℕ} (hN : 1 ≤ N) (ha : 1 ≤ a) :
    (Finset.range (a * N - N)).sum
        (fun j => Real.log (((N + j + 1 : ℕ) : ℝ)) - Real.log (((N + j : ℕ) : ℝ))) =
      Real.log (a : ℝ) := by
  have hle : N ≤ a * N := by
    calc
      N = 1 * N := (Nat.one_mul N).symm
      _ ≤ a * N := Nat.mul_le_mul_right N ha
  have htele : ∀ d : ℕ,
      (Finset.range d).sum
          (fun j => Real.log (((N + j + 1 : ℕ) : ℝ)) - Real.log (((N + j : ℕ) : ℝ))) =
        Real.log (((N + d : ℕ) : ℝ)) - Real.log (N : ℝ) := by
    intro d
    induction d with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hidx : N + m + 1 = N + (m + 1) := by omega
      rw [hidx]
      ring
  rw [htele (a * N - N)]
  have hadd : N + (a * N - N) = a * N := by omega
  rw [hadd]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((a * N : ℕ) : ℝ) = (a : ℝ) * (N : ℝ) := by push_cast; rfl
  rw [hcast, Real.log_mul ha0 hN0]
  ring

/-- Global sandwich on `trapSum N (a * N)` for any `N ≥ 1` and `a ≥ 1`:
`|trapSum N (a * N) - Real.log a| ≤ 1 / (2 * N)`. -/
theorem abs_trapSum_sub_log_le {N a : ℕ} (hN : 1 ≤ N) (ha : 1 ≤ a) :
    |((trapSum N (a * N) : ℚ) : ℝ) - Real.log (a : ℝ)| ≤ 1 / (2 * (N : ℝ)) := by
  have hle : N ≤ a * N := by
    calc
      N = 1 * N := (Nat.one_mul N).symm
      _ ≤ a * N := Nat.mul_le_mul_right N ha
  have hcast_sum : ((trapSum N (a * N) : ℚ) : ℝ) =
      (Finset.range (a * N - N)).sum (fun j => ((trapStep (N + j) : ℚ) : ℝ)) := by
    unfold trapSum intervalSum
    push_cast
    rfl
  rw [hcast_sum, ← sum_log_diff_eq_log hN ha, ← Finset.sum_sub_distrib]
  have htele_q :
      intervalSum (fun k => (1 / 2 : ℚ) * (1 / (k : ℚ) - 1 / (((k + 1 : ℕ) : ℚ)))) N (a * N) =
        (1 / 2 : ℚ) * (1 / (N : ℚ) - 1 / (((a * N : ℕ) : ℚ))) := by
    rw [intervalSum_mul_const, intervalSum_sub_telescope hle (fun k => 1 / (k : ℚ))]
  have htele_r :
      (Finset.range (a * N - N)).sum
          (fun j => (1 / 2 : ℝ) *
            (1 / (((N + j : ℕ) : ℝ)) - 1 / (((N + j + 1 : ℕ) : ℝ)))) =
        (1 / 2 : ℝ) * (1 / (N : ℝ) - 1 / ((a : ℝ) * (N : ℝ))) := by
    have hr := congrArg (fun q : ℚ => (q : ℝ)) htele_q
    unfold intervalSum at hr
    push_cast at hr
    rw [← hr]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  have hub :
      (Finset.range (a * N - N)).sum
          (fun j => ((trapStep (N + j) : ℚ) : ℝ) -
            (Real.log (((N + j + 1 : ℕ) : ℝ)) - Real.log (((N + j : ℕ) : ℝ)))) ≤
        (1 / 2 : ℝ) * (1 / (N : ℝ) - 1 / ((a : ℝ) * (N : ℝ))) := by
    rw [← htele_r]
    apply Finset.sum_le_sum
    intro j _
    exact (trapStep_sub_log_bounds (k := N + j) (by omega)).2
  have hlb :
      -((1 / 2 : ℝ) * (1 / (N : ℝ) - 1 / ((a : ℝ) * (N : ℝ)))) ≤
        (Finset.range (a * N - N)).sum
          (fun j => ((trapStep (N + j) : ℚ) : ℝ) -
            (Real.log (((N + j + 1 : ℕ) : ℝ)) - Real.log (((N + j : ℕ) : ℝ)))) := by
    rw [← htele_r, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro j _
    have h := (trapStep_sub_log_bounds (k := N + j) (by omega)).1
    linarith [h]
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have htail_nonneg : (0 : ℝ) ≤ 1 / ((a : ℝ) * (N : ℝ)) := by positivity
  have hhalf_eq : (1 / 2 : ℝ) * (1 / (N : ℝ)) = 1 / (2 * (N : ℝ)) := by ring
  rw [abs_le]
  constructor <;> linarith [hlb, hub, htail_nonneg, hhalf_eq]

/-- As refinement scale `m → ∞`, `trapSum (m * B) (a * m * B)` converges to `Real.log a`. -/
theorem tendsto_trapSum_mul_log {B a : ℕ} (hB : 1 ≤ B) (ha : 1 ≤ a) :
    Tendsto (fun m : ℕ => ((trapSum (m * B) (a * m * B) : ℚ) : ℝ))
      atTop (nhds (Real.log (a : ℝ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  refine ⟨M + 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hmB : 1 ≤ m * B := Nat.mul_pos hm1 hB
  have hmul_assoc : a * m * B = a * (m * B) := Nat.mul_assoc a m B
  rw [Real.dist_eq, hmul_assoc]
  have habs := abs_trapSum_sub_log_le hmB ha
  have hmB_ge_m : (m : ℝ) ≤ ((m * B : ℕ) : ℝ) := by
    exact_mod_cast (Nat.le_mul_of_pos_right m hB)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h2mB_ge : (m : ℝ) < 2 * ((m * B : ℕ) : ℝ) := by linarith [hmB_ge_m, hm_pos]
  have hinv_lt : 1 / (2 * ((m * B : ℕ) : ℝ)) < 1 / (m : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hm_pos, one_mul, one_mul]
    exact h2mB_ge
  have hMm : (M : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : M < m)
  have hm_eps : 1 / (m : ℝ) < ε := by
    have hmul : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp (lt_trans hM hMm)
    rw [div_lt_iff₀ hm_pos, mul_comm]
    exact hmul
  linarith [habs, hinv_lt, hm_eps]

/-! ### 2. Lemma 5.1 Bounds via Limit Transfer from `LogCalibration` -/

/-- **Transfer of Rational Scale Bounds to `Real.log`** (Lemma 5.1):
For every `B ≥ 1` and `a ≥ 1`, passing `m → ∞` in `trapSum_scale_bounds` yields
`0 ≤ trapSum B (a * B) - Real.log a ≤ 1 / (8 * B²)`. -/
theorem trapSum_sub_log_bounds {B a : ℕ} (hB : 1 ≤ B) (ha : 1 ≤ a) :
    0 ≤ ((trapSum B (a * B) : ℚ) : ℝ) - Real.log (a : ℝ) ∧
      ((trapSum B (a * B) : ℚ) : ℝ) - Real.log (a : ℝ) ≤ 1 / (8 * ((B : ℝ) ^ 2)) := by
  have hlim :
      Tendsto (fun m : ℕ => ((trapSum B (a * B) : ℚ) : ℝ) -
          ((trapSum (m * B) (a * m * B) : ℚ) : ℝ))
        atTop (nhds (((trapSum B (a * B) : ℚ) : ℝ) - Real.log (a : ℝ))) :=
    tendsto_const_nhds.sub (tendsto_trapSum_mul_log hB ha)
  constructor
  · refine const_le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hq := (trapSum_scale_bounds hB hm ha).1
    have hr : (0 : ℝ) ≤ ((trapSum B (a * B) - trapSum (m * B) (a * m * B) : ℚ) : ℝ) := by
      exact_mod_cast hq
    push_cast at hr
    exact hr
  · refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hq := (trapSum_scale_bounds hB hm ha).2
    have hr : ((trapSum B (a * B) - trapSum (m * B) (a * m * B) : ℚ) : ℝ) ≤
        ((1 / (8 * (B : ℚ) ^ 2) : ℚ) : ℝ) := by
      exact_mod_cast hq
    push_cast at hr
    exact hr

/-- Prime-basis error bound: for every prime `p` and `B ≥ 1`,
`0 ≤ wtLogPrime B p - Real.log p ≤ 1 / (8 * B²)`. -/
theorem wtLogPrime_sub_log_bounds {B : ℕ} (hB : 1 ≤ B) (p : Primes) :
    0 ≤ ((wtLogPrime B p : ℚ) : ℝ) - Real.log (p.val : ℝ) ∧
      ((wtLogPrime B p : ℚ) : ℝ) - Real.log (p.val : ℝ) ≤ 1 / (8 * ((B : ℝ) ^ 2)) := by
  unfold wtLogPrime
  exact trapSum_sub_log_bounds hB (Nat.le_of_lt p.prop.one_lt)

/-- Exact homomorphic alignment on `PrimeVec`:
`Real.log (v.toRat : ℝ) = ∑_{p ∈ v.support} (v p : ℝ) * Real.log p`. -/
theorem realLog_toRat_eq_sum (v : PrimeVec) :
    Real.log ((v.toRat : ℚ) : ℝ) =
      v.support.sum (fun p => (v p : ℝ) * Real.log (p.val : ℝ)) := by
  unfold PrimeVec.toRat
  have hcast : (((v.support.prod fun p => (p.val : ℚ) ^ (v p)) : ℚ) : ℝ) =
      v.support.prod (fun p => (p.val : ℝ) ^ (v p)) := by
    push_cast
    rfl
  rw [hcast]
  refine Finset.induction_on v.support ?_ ?_
  · simp
  · intro p s hp ih
    rw [Finset.prod_insert hp, Finset.sum_insert hp]
    have hp_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.prop.pos
    have hpz_ne : (p.val : ℝ) ^ (v p) ≠ 0 := zpow_ne_zero (v p) (ne_of_gt hp_pos)
    have hprod_pos : (0 : ℝ) < s.prod (fun q => (q.val : ℝ) ^ (v q)) := by
      clear hp ih
      refine Finset.induction_on s (by simp) ?_
      intro q t hq iht
      rw [Finset.prod_insert hq]
      have hq_pos : (0 : ℝ) < (q.val : ℝ) := Nat.cast_pos.mpr q.prop.pos
      exact mul_pos (zpow_pos hq_pos (v q)) iht
    rw [Real.log_mul hpz_ne (ne_of_gt hprod_pos), Real.log_zpow, ih]

/-- **Global Word-Length Error Bound for `wtLog B`** (Theorem 5.6 Proof):
For every `v : PrimeVec` and `B ≥ 1`,
`|wtLog B v - Real.log v.toRat| ≤ wordLen v / (8 * B²)`. -/
theorem abs_wtLog_sub_realLog_le {B : ℕ} (hB : 1 ≤ B) (v : PrimeVec) :
    |((wtLog B v : ℚ) : ℝ) - Real.log ((v.toRat : ℚ) : ℝ)| ≤
      (PrimeVec.wordLen v : ℝ) / (8 * ((B : ℝ) ^ 2)) := by
  unfold wtLog PrimeVec.wordLen
  rw [realLog_toRat_eq_sum]
  have hcast_wt : (((v.support.sum fun p => (v p : ℚ) * wtLogPrime B p) : ℚ) : ℝ) =
      v.support.sum (fun p => (v p : ℝ) * ((wtLogPrime B p : ℚ) : ℝ)) := by
    push_cast
    rfl
  have hcast_len : (((v.support.sum fun p => (v p).natAbs) : ℕ) : ℝ) / (8 * ((B : ℝ) ^ 2)) =
      v.support.sum (fun p => ((v p).natAbs : ℝ) * (1 / (8 * ((B : ℝ) ^ 2)))) := by
    rw [Nat.cast_sum, div_eq_mul_one_div, Finset.sum_mul]
  rw [hcast_wt, hcast_len, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  apply Finset.sum_le_sum
  intro p _
  have hsub : (v p : ℝ) * ((wtLogPrime B p : ℚ) : ℝ) - (v p : ℝ) * Real.log (p.val : ℝ) =
      (v p : ℝ) * (((wtLogPrime B p : ℚ) : ℝ) - Real.log (p.val : ℝ)) := by ring
  rw [hsub, abs_mul]
  have habs_int : |(v p : ℝ)| = ((v p).natAbs : ℝ) := by
      rcases le_or_gt 0 (v p) with hnonneg | hneg
      · have hz : ((v p).natAbs : ℤ) = v p := Int.natAbs_of_nonneg hnonneg
        have hr : (((v p).natAbs : ℤ) : ℝ) = (v p : ℝ) := congrArg Int.cast hz
        rw [Int.cast_natCast] at hr
        have hnonneg_r : (0 : ℝ) ≤ (v p : ℝ) := by exact_mod_cast hnonneg
        rw [abs_of_nonneg hnonneg_r, hr]
      · have hz : ((v p).natAbs : ℤ) = -(v p) := by omega
        have hr : (((v p).natAbs : ℤ) : ℝ) = ((-(v p) : ℤ) : ℝ) := congrArg Int.cast hz
        rw [Int.cast_natCast, Int.cast_neg] at hr
        have hneg_r : (v p : ℝ) < 0 := by exact_mod_cast hneg
        rw [abs_of_neg hneg_r, hr]
  have hp_bnds := wtLogPrime_sub_log_bounds hB p
  have habs_diff : |((wtLogPrime B p : ℚ) : ℝ) - Real.log (p.val : ℝ)| ≤
      1 / (8 * ((B : ℝ) ^ 2)) := by
    rw [abs_of_nonneg hp_bnds.1]
    exact hp_bnds.2
  rw [habs_int]
  exact mul_le_mul_of_nonneg_left habs_diff (Nat.cast_nonneg _)

/-! ### 3. Main Convergence Theorems: `wtLog → ln`, `dE → e`, and `dLog → ln` -/

/-- Elementary decay `c / (8 * B²) → 0` as `B → ∞`. -/
theorem tendsto_div_eight_sq_zero (c : ℝ) :
    Tendsto (fun B : ℕ => c / (8 * ((B : ℝ) ^ 2))) atTop (nhds 0) := by
  have hinv : Tendsto (fun B : ℕ => 1 / (8 * ((B : ℝ) ^ 2))) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    refine ⟨M + 1, fun B hB => ?_⟩
    have hB1 : 1 ≤ B := by omega
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
    have hpos : (0 : ℝ) < 1 / (8 * ((B : ℝ) ^ 2)) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    have hden_gt : (B : ℝ) < 8 * ((B : ℝ) ^ 2) := by
      have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
      nlinarith [hB_pos, hB_ge1]
    have h1 : 1 / (8 * ((B : ℝ) ^ 2)) < 1 / (B : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hB_pos, one_mul, one_mul]
      exact hden_gt
    have hMB : (M : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : M < B)
    have h2 : 1 / (B : ℝ) < ε := by
      have hm : 1 < (B : ℝ) * ε := (div_lt_iff₀ hε).mp (lt_trans hM hMB)
      rw [div_lt_iff₀ hB_pos, mul_comm]
      exact hm
    linarith [h1, h2]
  have hmul := tendsto_const_mul_zero c hinv
  have hfun : (fun B : ℕ => c * (1 / (8 * ((B : ℝ) ^ 2)))) =
      (fun B : ℕ => c / (8 * ((B : ℝ) ^ 2))) := by
    funext B; ring
  rwa [hfun] at hmul

/-- **Unnormalized Logarithm Convergence**:
For every fixed `v : PrimeVec`, `(wtLog B v : ℝ) → Real.log v.toRat` as `B → ∞`. -/
theorem tendsto_wtLog_realLog (v : PrimeVec) :
    Tendsto (fun B : ℕ => ((wtLog B v : ℚ) : ℝ))
      atTop (nhds (Real.log ((v.toRat : ℚ) : ℝ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim := tendsto_div_eight_sq_zero (PrimeVec.wordLen v : ℝ)
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N₀, hN₀⟩ := hlim ε hε
  refine ⟨max N₀ 1, fun B hB => ?_⟩
  have hB1 : 1 ≤ B := le_trans (le_max_right N₀ 1) hB
  have hBN₀ : N₀ ≤ B := le_trans (le_max_left N₀ 1) hB
  have herr := abs_wtLog_sub_realLog_le hB1 v
  have hbound := hN₀ B hBN₀
  rw [Real.dist_eq, sub_zero] at hbound
  have hnonneg : (0 : ℝ) ≤ (PrimeVec.wordLen v : ℝ) / (8 * ((B : ℝ) ^ 2)) := by positivity
  rw [abs_of_nonneg hnonneg] at hbound
  rw [Real.dist_eq]
  exact lt_of_le_of_lt herr hbound

/-- Explicit sandwich on `Real.log (dE B)`: `B / (B + 1) ≤ Real.log (dE B) ≤ 1`,
proving `Real.log (dE B) → 1` as `B → ∞`. -/
theorem tendsto_realLog_dE_one :
    Tendsto (fun B : ℕ => Real.log ((dE B : ℚ) : ℝ)) atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  refine ⟨M + 1, fun B hB => ?_⟩
  have hB1 : 1 ≤ B := by omega
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
  have hB1_pos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
  have hdE : ((dE B : ℚ) : ℝ) = ((((B + 1 : ℕ) : ℝ) / (B : ℝ)) ^ B) := by
    rw [dE_of_pos hB1]
    push_cast
    rfl
  rw [hdE, Real.log_pow]
  obtain ⟨hlo, hhi⟩ := inv_succ_le_log_div_le_inv hB1
  have hm_lo : (B : ℝ) * (1 / (((B + 1 : ℕ) : ℝ))) ≤
      (B : ℝ) * Real.log ((((B + 1 : ℕ) : ℝ) / (B : ℝ))) :=
    mul_le_mul_of_nonneg_left hlo (le_of_lt hB_pos)
  have hm_hi : (B : ℝ) * Real.log ((((B + 1 : ℕ) : ℝ) / (B : ℝ))) ≤
      (B : ℝ) * (1 / (B : ℝ)) :=
    mul_le_mul_of_nonneg_left hhi (le_of_lt hB_pos)
  rw [mul_one_div_cancel (ne_of_gt hB_pos)] at hm_hi
  have hdiff_le : 1 - (B : ℝ) * (1 / (((B + 1 : ℕ) : ℝ))) = 1 / (((B + 1 : ℕ) : ℝ)) := by
    have hcast : ((B + 1 : ℕ) : ℝ) = (B : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hne : (B : ℝ) + 1 ≠ 0 := ne_of_gt (by linarith)
    field_simp [hne]
    ring
  rw [Real.dist_eq]
  have habs : |(B : ℝ) * Real.log ((((B + 1 : ℕ) : ℝ) / (B : ℝ))) - 1| ≤
      1 / (((B + 1 : ℕ) : ℝ)) := by
    rw [abs_le]
    constructor <;> linarith [hm_lo, hm_hi, hdiff_le]
  have hMB : (M : ℝ) < ((B + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M < B + 1)
  have hlt_eps : 1 / (((B + 1 : ℕ) : ℝ)) < ε := by
    have hm : 1 < (((B + 1 : ℕ) : ℝ)) * ε := (div_lt_iff₀ hε).mp (lt_trans hM hMB)
    rw [div_lt_iff₀ hB1_pos, mul_comm]
    exact hm
  exact lt_of_le_of_lt habs hlt_eps

/-- **Unconditional Convergence of Euler Base (`dE B → e`)** (Theorem 5.6(ii)):
`((B + 1) / B) ^ B` converges in `ℝ` to `Real.exp 1`. -/
theorem tendsto_dE_exp_one :
    Tendsto (fun B : ℕ => ((dE B : ℚ) : ℝ)) atTop (nhds (Real.exp 1)) := by
  have hexp_cont : Tendsto (fun B : ℕ => Real.exp (Real.log ((dE B : ℚ) : ℝ)))
      atTop (nhds (Real.exp 1)) :=
    (Real.continuous_exp.tendsto 1).comp tendsto_realLog_dE_one
  refine hexp_cont.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with B _
  have hpos : (0 : ℝ) < ((dE B : ℚ) : ℝ) := by exact_mod_cast dE_pos B
  exact Real.exp_log hpos

/-- **Lemma 5.1 Limit (`wtLog B (dEVec B) → 1`)**:
As `B → ∞`, the calibration denominator `wtLog B (dEVec B)` converges strictly to `1`. -/
theorem tendsto_wtLog_dEVec_one :
    Tendsto (fun B : ℕ => ((wtLog B (dEVec B) : ℚ) : ℝ)) atTop (nhds 1) := by
  have hdiff_zero :
      Tendsto (fun B : ℕ => ((wtLog B (dEVec B) : ℚ) : ℝ) - Real.log ((dE B : ℚ) : ℝ))
        atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / (ε ^ 2))
    refine ⟨max (M + 1) 1, fun B hB => ?_⟩
    have hB1 : 1 ≤ B := le_trans (le_max_right _ 1) hB
    have hBM : M + 1 ≤ B := le_trans (le_max_left (M + 1) 1) hB
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
    have htoRat : (((dEVec B).toRat : ℚ) : ℝ) = ((dE B : ℚ) : ℝ) := by
      rw [toRat_dEVec]
    rw [Real.dist_eq, sub_zero, ← htoRat]
    have herr := abs_wtLog_sub_realLog_le hB1 (dEVec B)
    have hlen_sq_nat := sq_wordLen_dEVec_le hB1
    have hlen_sq_r : ((PrimeVec.wordLen (dEVec B) : ℝ) ^ 2) ≤
        16 * ((B : ℝ) ^ 2) * ((B : ℝ) + 1) := by
      have hr : (((PrimeVec.wordLen (dEVec B)) ^ 2 : ℕ) : ℝ) ≤
          ((16 * (B ^ 2) * (B + 1) : ℕ) : ℝ) := by exact_mod_cast hlen_sq_nat
      push_cast at hr
      exact hr
    have hquot_sq : ((PrimeVec.wordLen (dEVec B) : ℝ) / (8 * ((B : ℝ) ^ 2))) ^ 2 < ε ^ 2 := by
      rw [div_pow]
      have hden_pos : (0 : ℝ) < (8 * ((B : ℝ) ^ 2)) ^ 2 := by positivity
      have hle_invB : ((PrimeVec.wordLen (dEVec B) : ℝ) ^ 2) / ((8 * ((B : ℝ) ^ 2)) ^ 2) ≤
          1 / (B : ℝ) := by
        rw [div_le_div_iff₀ hden_pos hB_pos, one_mul]
        have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
        have hstep1 : ((PrimeVec.wordLen (dEVec B) : ℝ) ^ 2) * (B : ℝ) ≤
            (16 * ((B : ℝ) ^ 2) * ((B : ℝ) + 1)) * (B : ℝ) :=
          mul_le_mul_of_nonneg_right hlen_sq_r (le_of_lt hB_pos)
        have hstep2 : (16 * ((B : ℝ) ^ 2) * ((B : ℝ) + 1)) * (B : ℝ) ≤
            (8 * ((B : ℝ) ^ 2)) ^ 2 := by
          have hb2 : (B : ℝ) + 1 ≤ 2 * (B : ℝ) := by linarith [hB_ge1]
          have hb3_pos : (0 : ℝ) < 16 * ((B : ℝ) ^ 3) := by positivity
          have hm := mul_le_mul_of_nonneg_left hb2 (le_of_lt hb3_pos)
          nlinarith [hm, sq_nonneg ((B : ℝ) ^ 2)]
        exact le_trans hstep1 hstep2
      have hMB : (M : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : M < B)
      have hlt_eps2 : 1 / (B : ℝ) < ε ^ 2 := by
        have he2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
        have hm : 1 < (B : ℝ) * (ε ^ 2) := (div_lt_iff₀ he2_pos).mp (lt_trans hM hMB)
        rw [div_lt_iff₀ hB_pos, mul_comm]
        exact hm
      exact lt_of_le_of_lt hle_invB hlt_eps2
    have hq_lt_eps : (PrimeVec.wordLen (dEVec B) : ℝ) / (8 * ((B : ℝ) ^ 2)) < ε := by
      by_contra hge
      have hle_q : ε ≤ (PrimeVec.wordLen (dEVec B) : ℝ) / (8 * ((B : ℝ) ^ 2)) :=
        le_of_not_gt hge
      have hsq_ge : ε ^ 2 ≤ ((PrimeVec.wordLen (dEVec B) : ℝ) / (8 * ((B : ℝ) ^ 2))) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hε) hle_q 2
      linarith [hquot_sq, hsq_ge]
    exact lt_of_le_of_lt herr hq_lt_eps
  have hsum := hdiff_zero.add tendsto_realLog_dE_one
  rw [zero_add] at hsum
  refine hsum.congr ?_
  intro B
  ring

/-- **Main Bridge Theorem (Theorem 5.6(i) — `dLog B` Hits `Real.log` Unconditionally)**:
For every `v : PrimeVec`, the purely rational discrete logarithm `(dLog B v : ℝ)` converges
strictly as `B → ∞` to `Real.log (v.toRat : ℝ)`. -/
theorem tendsto_dLog_realLog (v : PrimeVec) :
    Tendsto (fun B : ℕ => ((dLog B v : ℚ) : ℝ))
      atTop (nhds (Real.log ((v.toRat : ℚ) : ℝ))) := by
  have hquot :
      Tendsto (fun B : ℕ => ((wtLog B v : ℚ) : ℝ) / ((wtLog B (dEVec B) : ℚ) : ℝ))
        atTop (nhds (Real.log ((v.toRat : ℚ) : ℝ) / 1)) :=
    (tendsto_wtLog_realLog v).div tendsto_wtLog_dEVec_one one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr ?_
  intro B
  unfold dLog
  push_cast
  rfl

/-- **Sub-Pixel Kernel Expulsion Theorem** (Theorem 5.6(i)):
For every non-identity state `v ≠ 0` (`v.toRat ≠ 1`), there exists a finite threshold `B₀`
such that `dLog B v ≠ 0` (`v ∉ Ker(dLog B)`) for all `B ≥ B₀`. -/
theorem eventually_dLog_ne_zero {v : PrimeVec} (hv : v ≠ 0) :
    ∀ᶠ B in atTop, dLog B v ≠ 0 := by
  have hrat_ne1 : v.toRat ≠ 1 := by
    intro h1
    exact hv (PrimeVec.eq_zero_of_toRat_eq_one h1)
  have hreal_ne1 : ((v.toRat : ℚ) : ℝ) ≠ 1 := by exact_mod_cast hrat_ne1
  have hreal_pos : (0 : ℝ) < ((v.toRat : ℚ) : ℝ) := by exact_mod_cast PrimeVec.toRat_pos v
  have hlog_ne0 : Real.log ((v.toRat : ℚ) : ℝ) ≠ 0 := by
    intro h0
    have hexp := congrArg Real.exp h0
    rw [Real.exp_log hreal_pos, Real.exp_zero] at hexp
    exact hreal_ne1 hexp
  have hopen : IsOpen {x : ℝ | x ≠ 0} := isOpen_ne
  have hev := (tendsto_dLog_realLog v).eventually (hopen.mem_nhds hlog_ne0)
  filter_upwards [hev] with B hB
  intro h0
  apply hB
  rw [h0]
  norm_num

/-- **2D Synchronous Readout Convergence** (Theorem 5.6(iii)):
For every two-branch state `P = (x, w)`, both coordinates of `bdLog B P` converge in `ℝ` to
the classical logarithmic readout `( (1/2) ln(xw), (1/2) ln(x/w) )`. -/
theorem tendsto_bdLog_planar (P : PrimeVec.State) :
    Tendsto (fun B : ℕ => (((bdLog B P).1 : ℚ) : ℝ))
        atTop (nhds ((1 / 2 : ℝ) * Real.log (((P.x.toRat * P.w.toRat : ℚ) : ℝ)))) ∧
    Tendsto (fun B : ℕ => (((bdLog B P).2 : ℚ) : ℝ))
        atTop (nhds ((1 / 2 : ℝ) * Real.log (((P.x.toRat / P.w.toRat : ℚ) : ℝ)))) := by
  have hrad_rat : P.radial.toRat = P.x.toRat * P.w.toRat :=
    PrimeVec.toRat_add P.x P.w
  have hang_rat : P.x.toRat / P.w.toRat = P.angular.toRat :=
    (PrimeVec.toRat_sub P.x P.w).symm
  constructor
  · have hlim := (tendsto_dLog_realLog P.radial).const_mul (1 / 2 : ℝ)
    rw [hrad_rat] at hlim
    refine hlim.congr ?_
    intro B
    unfold bdLog
    push_cast
    rfl
  · have hlim := (tendsto_dLog_realLog P.angular).const_mul (1 / 2 : ℝ)
    rw [← hang_rat] at hlim
    refine hlim.congr ?_
    intro B
    unfold bdLog
    push_cast
    rfl

end Bridge

end ConstructiveContinuum
