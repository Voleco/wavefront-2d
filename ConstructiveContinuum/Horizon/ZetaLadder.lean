/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Horizon.TelescopingKernel
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive Rational Zeta Ladder and Uniform Dedekind Bounds (`ZetaLadder`)

File path: `ConstructiveContinuum/Horizon/ZetaLadder.lean`

This file formalizes Theorem 6.3 of the manuscript strictly inside `ℚ` (100% computable via
`#eval`, completely free of `Real`, `π`, and `Classical.choice`):
1. **Computable Rational Approximants**: `zetaApprox3 B m` (`Z_{B,m}^(3)`) and
   `zetaApprox5 B m` (`Z_{B,m}^(5)`), recruiting truncated `ζ(2)` weights `H_{s-1}^(2)`.
2. **Exact Finite-Horizon Remainder Identities**: Exact algebraic decomposition of
   `H_N^(3)` and `H_N^(5)` for every finite `N ≥ B ≥ m` via single-pass `m`-induction.
3. **Uniform `N`-Independent Strict Dedekind Gaps**: Isolating the leading horizon shell
   `n = B + 1` gives strictly positive lower bounds on `±(H_N - zetaApproxFin)` independent of `N`,
   preserving strict `<` when passing to `N → ∞`.
4. **Exact Finite-`N` Diagonal Error Bounds (`O(B⁻³ choose(2B, B)⁻¹)`)**: Ready for direct
   limit transfer in `Bridge/RealZetaBridge.lean`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Horizon

open Valuation

/-! ### 0. Sign and Absolute-Value Helpers -/

theorem neg_one_pow_eq_or (m : ℕ) :
    ((-1 : ℚ) ^ m = 1) ∨ ((-1 : ℚ) ^ m = -1) := by
  induction m with
  | zero =>
    left
    simp
  | succ k ih =>
    rw [pow_succ]
    rcases ih with h | h <;> rw [h]
    · right; norm_num
    · left; norm_num

theorem abs_neg_one_pow_mul_of_nonneg (m : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    |((-1 : ℚ) ^ m) * x| = x := by
  rcases neg_one_pow_eq_or m with h | h
  · rw [h, one_mul, abs_of_nonneg hx]
  · have hneg : (-1 : ℚ) * x = -x := by ring
    rw [h, hneg, abs_neg, abs_of_nonneg hx]

/-! ### 1. Resolution of `ζ(3)`: Exact Finite-`N` Remainder and Dedekind Gaps -/

/-- Alternating squared-factorial coefficient for `ζ(3)` at order `r ≥ 1`:
`coeff3 r = (-1)^(r - 1) * ((r - 1)!)²`. -/
def coeff3 (r : ℕ) : ℚ :=
  ((-1 : ℚ) ^ (r - 1)) * (((Nat.factorial (r - 1) : ℕ) : ℚ) ^ 2)

/-- **Rational Approximant `Z_{B, m}^(3)`** (Theorem 6.3(i), Equation 16). -/
def zetaApprox3 (B m : ℕ) : ℚ :=
  harmonicZeta 3 B +
    intervalSum (fun r => coeff3 r * telescopingPot r B) 1 (m + 1)

theorem zetaApprox3_succ (B m : ℕ) :
    zetaApprox3 B (m + 1) =
      zetaApprox3 B m + coeff3 (m + 1) * telescopingPot (m + 1) B := by
  unfold zetaApprox3
  rw [intervalSum_succ_right (by omega), add_assoc]

/-- Finite-`N` exact telescoping companion of `zetaApprox3`. -/
def zetaApprox3Fin (B N m : ℕ) : ℚ :=
  harmonicZeta 3 B +
    intervalSum (fun r => coeff3 r * (telescopingPot r B - telescopingPot r N)) 1 (m + 1)

/-- Unsigned positive remainder kernel `((m!)²) / (n³ * P_m(n))` for `ζ(3)`. -/
def absRemKernel3 (m n : ℕ) : ℚ :=
  (((Nat.factorial m : ℕ) : ℚ) ^ 2) / (((n : ℚ) ^ 3) * centralFactProd m n)

/-- Signed remainder kernel `(-1)^m * absRemKernel3 m n` for `ζ(3)`. -/
def remKernel3 (m n : ℕ) : ℚ :=
  ((-1 : ℚ) ^ m) * absRemKernel3 m n

theorem absRemKernel3_pos {m n : ℕ} (hmn : m < n) : 0 < absRemKernel3 m n := by
  unfold absRemKernel3
  have hf_pos : (0 : ℚ) < ((Nat.factorial m : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < centralFactProd m n := centralFactProd_pos hmn
  positivity

/-- Single-step algebraic recurrence:
`remKernel3 k n = coeff3 (k + 1) / (n * P_{k+1}(n)) + remKernel3 (k + 1) n` for `k + 1 < n`. -/
theorem remKernel3_step {k n : ℕ} (hkn : k + 1 < n) :
    remKernel3 k n =
      coeff3 (k + 1) / ((n : ℚ) * centralFactProd (k + 1) n) + remKernel3 (k + 1) n := by
  unfold remKernel3 absRemKernel3 coeff3
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub, centralFactProd_succ, Nat.factorial_succ, pow_succ (-1 : ℚ) k]
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpk0 : centralFactProd k n ≠ 0 := centralFactProd_ne_zero (by omega)
  have hdiff_pos : 0 < (n : ℚ) ^ 2 - ((k + 1 : ℕ) : ℚ) ^ 2 := by
    have hlt : ((k + 1 : ℕ) : ℚ) < (n : ℚ) := by exact_mod_cast hkn
    have hnn : (0 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := by positivity
    nlinarith [hlt, hnn]
  set D : ℚ := (n : ℚ) ^ 2 - ((k + 1 : ℕ) : ℚ) ^ 2 with hD_def
  have hD0 : D ≠ 0 := ne_of_gt hdiff_pos
  field_simp [hn0, hpk0, hD0]
  rw [hD_def]
  push_cast
  ring

/-- **Exact Finite-Horizon Remainder Identity for `ζ(3)`**:
For all `m ≤ B ≤ N`, `H_N^(3) - zetaApprox3Fin B N m = ∑_{n=B+1}^N remKernel3 m n`. -/
theorem harmonicZeta_three_sub_fin {B N m : ℕ} (hmB : m ≤ B) (hBN : B ≤ N) :
    harmonicZeta 3 N - zetaApprox3Fin B N m =
      intervalSum (remKernel3 m) (B + 1) (N + 1) := by
  induction m with
  | zero =>
    unfold zetaApprox3Fin
    rw [intervalSum_self, add_zero, harmonicZeta_sub_eq_intervalSum hBN]
    unfold intervalSum remKernel3 absRemKernel3
    apply Finset.sum_congr rfl
    intro j _
    simp [centralFactProd_zero]
  | succ k ih =>
    have hprev := ih (by omega)
    unfold zetaApprox3Fin at hprev ⊢
    rw [intervalSum_succ_right (by omega)]
    have hstep_sum :
        intervalSum (remKernel3 k) (B + 1) (N + 1) =
          coeff3 (k + 1) * (telescopingPot (k + 1) B - telescopingPot (k + 1) N) +
            intervalSum (remKernel3 (k + 1)) (B + 1) (N + 1) := by
      rw [← intervalSum_inv_centralFactProd (by omega) hmB hBN,
          ← intervalSum_mul_const, ← intervalSum_add_distrib]
      unfold intervalSum
      apply Finset.sum_congr rfl
      intro j _
      dsimp only
      rw [mul_one_div]
      exact remKernel3_step (by omega)
    linarith [hprev, hstep_sum]

/-- Boundary tail relation between `zetaApprox3 B m` and `zetaApprox3Fin B N m`. -/
theorem zetaApprox3_sub_fin (B N m : ℕ) :
    zetaApprox3 B m - zetaApprox3Fin B N m =
      intervalSum (fun r => coeff3 r * telescopingPot r N) 1 (m + 1) := by
  unfold zetaApprox3 zetaApprox3Fin
  have hsub := (intervalSum_sub_eq 1 (m + 1)
    (fun r => coeff3 r * telescopingPot r B)
    (fun r => coeff3 r * (telescopingPot r B - telescopingPot r N))).symm
  have hsimp :
      intervalSum (fun r => coeff3 r * telescopingPot r B -
          coeff3 r * (telescopingPot r B - telescopingPot r N)) 1 (m + 1) =
        intervalSum (fun r => coeff3 r * telescopingPot r N) 1 (m + 1) := by
    unfold intervalSum
    apply Finset.sum_congr rfl
    intro j _
    ring
  linarith [hsub, hsimp]

/-- **Purely Rational Dedekind Step Gap for `ζ(3)`**:
`Z_{B, 2k+1}^(3) - Z_{B, 2k}^(3) = ((2k)!)² * T_{2k+1}(B) > 0` for `2k + 1 ≤ B`. -/
theorem zetaApprox3_odd_sub_even (B k : ℕ) :
    zetaApprox3 B (2 * k + 1) - zetaApprox3 B (2 * k) =
      (((Nat.factorial (2 * k) : ℕ) : ℚ) ^ 2) * telescopingPot (2 * k + 1) B := by
  rw [zetaApprox3_succ B (2 * k)]
  unfold coeff3
  have hsub : 2 * k + 1 - 1 = 2 * k := by omega
  have heven : (-1 : ℚ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  rw [hsub, heven, one_mul]
  ring

theorem zetaApprox3_even_lt_odd {B k : ℕ} (hkB : 2 * k + 1 ≤ B) :
    zetaApprox3 B (2 * k) < zetaApprox3 B (2 * k + 1) := by
  have hgap := zetaApprox3_odd_sub_even B k
  have hf_pos : (0 : ℚ) < ((Nat.factorial (2 * k) : ℕ) : ℚ) ^ 2 := by
    have hfp : (0 : ℚ) < ((Nat.factorial (2 * k) : ℕ) : ℚ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have ht_pos : 0 < telescopingPot (2 * k + 1) B := telescopingPot_pos (by omega) hkB
  have hprod : 0 < (((Nat.factorial (2 * k) : ℕ) : ℚ) ^ 2) * telescopingPot (2 * k + 1) B :=
    mul_pos hf_pos ht_pos
  linarith [hgap, hprod]

/-- **Uniform `N`-Independent Lower Dedekind Gap for `ζ(3)` (`m = 2k`)**:
For `2k ≤ B < N`, `0 < absRemKernel3 (2k) (B + 1) ≤ H_N^(3) - zetaApprox3Fin B N (2k)`. -/
theorem zeta3_fin_lower_gap {B k N : ℕ} (hkB : 2 * k ≤ B) (hBN : B < N) :
    absRemKernel3 (2 * k) (B + 1) ≤ harmonicZeta 3 N - zetaApprox3Fin B N (2 * k) := by
  rw [harmonicZeta_three_sub_fin hkB (Nat.le_of_lt hBN)]
  have heven : (-1 : ℚ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  have hkern : remKernel3 (2 * k) = absRemKernel3 (2 * k) := by
    funext n
    unfold remKernel3
    rw [heven, one_mul]
  rw [hkern, intervalSum_succ_left (by omega)]
  have htail : 0 ≤ intervalSum (absRemKernel3 (2 * k)) (B + 2) (N + 1) :=
    intervalSum_nonneg fun n hn _ => le_of_lt (absRemKernel3_pos (by omega))
  linarith [htail]

/-- **Uniform `N`-Independent Upper Dedekind Gap for `ζ(3)` (`m = 2k + 1`)**:
For `2k + 1 ≤ B < N`,
`0 < absRemKernel3 (2k + 1) (B + 1) ≤ zetaApprox3Fin B N (2k + 1) - H_N^(3)`. -/
theorem zeta3_fin_upper_gap {B k N : ℕ} (hkB : 2 * k + 1 ≤ B) (hBN : B < N) :
    absRemKernel3 (2 * k + 1) (B + 1) ≤ zetaApprox3Fin B N (2 * k + 1) - harmonicZeta 3 N := by
  have hfin := harmonicZeta_three_sub_fin hkB (Nat.le_of_lt hBN)
  have hodd : (-1 : ℚ) ^ (2 * k + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  have hpull : intervalSum (remKernel3 (2 * k + 1)) (B + 1) (N + 1) =
      (-1 : ℚ) * intervalSum (absRemKernel3 (2 * k + 1)) (B + 1) (N + 1) := by
    unfold remKernel3
    rw [hodd]
    exact intervalSum_mul_const (B + 1) (N + 1) (-1 : ℚ) (absRemKernel3 (2 * k + 1))
  rw [hpull, intervalSum_succ_left (by omega)] at hfin
  have htail : 0 ≤ intervalSum (absRemKernel3 (2 * k + 1)) (B + 2) (N + 1) :=
    intervalSum_nonneg fun n hn _ => le_of_lt (absRemKernel3_pos (by omega))
  linarith [hfin, htail]

/-- **Diagonal Finite-Horizon Error Bound for `ζ(3)`**:
For `1 ≤ B < N`,
`|H_N^(3) - zetaApprox3Fin B N B| < 1 / (2 * B³ * choose(2B, B))`. -/
theorem abs_harmonicZeta_three_sub_fin_lt {B N : ℕ} (hB : 1 ≤ B) (hBN : B < N) :
    |harmonicZeta 3 N - zetaApprox3Fin B N B| <
      1 / (2 * ((B : ℚ) ^ 3) * ((Nat.choose (2 * B) B : ℕ) : ℚ)) := by
  rw [harmonicZeta_three_sub_fin (Nat.le_refl B) (Nat.le_of_lt hBN)]
  have hpull : intervalSum (remKernel3 B) (B + 1) (N + 1) =
      ((-1 : ℚ) ^ B) * intervalSum (absRemKernel3 B) (B + 1) (N + 1) := by
    unfold remKernel3
    exact intervalSum_mul_const (B + 1) (N + 1) ((-1 : ℚ) ^ B) (absRemKernel3 B)
  have hsum_nonneg : 0 ≤ intervalSum (absRemKernel3 B) (B + 1) (N + 1) :=
    intervalSum_nonneg fun n hn _ => le_of_lt (absRemKernel3_pos (by omega))
  rw [hpull, abs_neg_one_pow_mul_of_nonneg B hsum_nonneg]
  have hlt_sum :
      intervalSum (absRemKernel3 B) (B + 1) (N + 1) <
        intervalSum
          (fun n => (((Nat.factorial B : ℕ) : ℚ) ^ 2) / ((B : ℚ) ^ 2) *
            (1 / ((n : ℚ) * centralFactProd B n)))
          (B + 1) (N + 1) := by
    apply intervalSum_lt_intervalSum (by omega)
    intro n hn _
    unfold absRemKernel3
    have hB_pos : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr hB
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
    have hBn : (B : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : B < n)
    have hf_pos : (0 : ℚ) < ((Nat.factorial B : ℕ) : ℚ) ^ 2 := by
      have hfp : (0 : ℚ) < ((Nat.factorial B : ℕ) : ℚ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos B)
      positivity
    have hp_pos : 0 < centralFactProd B n := centralFactProd_pos (by omega)
    rw [mul_one_div, div_div,
        div_lt_div_iff₀ (by positivity) (by positivity)]
    have hsq_lt : (B : ℚ) ^ 2 < (n : ℚ) ^ 2 := by nlinarith [hB_pos, hBn]
    have hmul_lt : (B : ℚ) ^ 2 * ((n : ℚ) * centralFactProd B n) <
        (n : ℚ) ^ 3 * centralFactProd B n := by
      calc
        (B : ℚ) ^ 2 * ((n : ℚ) * centralFactProd B n)
          < (n : ℚ) ^ 2 * ((n : ℚ) * centralFactProd B n) :=
          mul_lt_mul_of_pos_right hsq_lt (mul_pos hn_pos hp_pos)
        _ = (n : ℚ) ^ 3 * centralFactProd B n := by ring
    exact mul_lt_mul_of_pos_left hmul_lt hf_pos
  rw [intervalSum_mul_const,
      intervalSum_inv_centralFactProd hB (Nat.le_refl B) (Nat.le_of_lt hBN)] at hlt_sum
  have htN_pos : 0 < telescopingPot B N := telescopingPot_pos hB (by omega)
  have hcoeff_pos : (0 : ℚ) < (((Nat.factorial B : ℕ) : ℚ) ^ 2) / ((B : ℚ) ^ 2) := by
    have hfp : (0 : ℚ) < ((Nat.factorial B : ℕ) : ℚ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos B)
    have hBp : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr hB
    positivity
  have hdrop : (((Nat.factorial B : ℕ) : ℚ) ^ 2) / ((B : ℚ) ^ 2) *
        (telescopingPot B B - telescopingPot B N) <
      (((Nat.factorial B : ℕ) : ℚ) ^ 2) / ((B : ℚ) ^ 2) * telescopingPot B B :=
    mul_lt_mul_of_pos_left (by linarith [htN_pos]) hcoeff_pos
  have hdiag : (((Nat.factorial B : ℕ) : ℚ) ^ 2) / ((B : ℚ) ^ 2) * telescopingPot B B =
      1 / (2 * ((B : ℚ) ^ 3) * ((Nat.choose (2 * B) B : ℕ) : ℚ)) := by
    calc
      (((Nat.factorial B : ℕ) : ℚ) ^ 2) / ((B : ℚ) ^ 2) * telescopingPot B B
        = ((((Nat.factorial B : ℕ) : ℚ) ^ 2) * telescopingPot B B) / ((B : ℚ) ^ 2) :=
          div_mul_eq_mul_div _ _ _
      _ = (1 / (2 * (B : ℚ) * ((Nat.choose (2 * B) B : ℕ) : ℚ))) / ((B : ℚ) ^ 2) := by
          rw [factorial_sq_mul_telescopingPot_self hB]
      _ = 1 / (2 * ((B : ℚ) ^ 3) * ((Nat.choose (2 * B) B : ℕ) : ℚ)) := by
          rw [div_div]
          congr 1
          ring
  linarith [hlt_sum, hdrop, hdiag]

/-! ### 2. Dimensional Ladder Resolution of `ζ(5)` (Theorem 6.3(ii)) -/

/-- Alternating `ζ(2)`-weighted coefficient for `ζ(5)` at order `s ≥ 2`:
`coeff5 s = (-1)^s * ((s - 1)!)² * H_{s-1}^(2)`. -/
def coeff5 (s : ℕ) : ℚ :=
  ((-1 : ℚ) ^ s) * (((Nat.factorial (s - 1) : ℕ) : ℚ) ^ 2) * harmonicZeta 2 (s - 1)

/-- **Rational Approximant `Z_{B, m}^(5)`** (Theorem 6.3(ii), Equation 17). -/
def zetaApprox5 (B m : ℕ) : ℚ :=
  harmonicZeta 5 B +
    intervalSum (fun s => coeff5 s * telescopingPot s B) 2 (m + 1)

theorem zetaApprox5_succ {m : ℕ} (hm : 1 ≤ m) (B : ℕ) :
    zetaApprox5 B (m + 1) =
      zetaApprox5 B m + coeff5 (m + 1) * telescopingPot (m + 1) B := by
  unfold zetaApprox5
  rw [intervalSum_succ_right (by omega), add_assoc]

/-- Finite-`N` exact telescoping companion of `zetaApprox5`. -/
def zetaApprox5Fin (B N m : ℕ) : ℚ :=
  harmonicZeta 5 B +
    intervalSum (fun s => coeff5 s * (telescopingPot s B - telescopingPot s N)) 2 (m + 1)

/-- Unsigned positive remainder kernel `(m!)² * (n² H_m^(2) - 1) / (n⁵ * P_m(n))` for `ζ(5)`. -/
def absRemKernel5 (m n : ℕ) : ℚ :=
  (((Nat.factorial m : ℕ) : ℚ) ^ 2) * (((n : ℚ) ^ 2) * harmonicZeta 2 m - 1) /
    (((n : ℚ) ^ 5) * centralFactProd m n)

/-- Signed remainder kernel `(-1)^(m - 1) * absRemKernel5 m n` (Equation 18). -/
def remKernel5 (m n : ℕ) : ℚ :=
  ((-1 : ℚ) ^ (m - 1)) * absRemKernel5 m n

theorem absRemKernel5_pos {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) : 0 < absRemKernel5 m n := by
  unfold absRemKernel5
  have hf_pos : (0 : ℚ) < ((Nat.factorial m : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hn_ge2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hH_ge1 : (1 : ℚ) ≤ harmonicZeta 2 m := by
    rw [← harmonicZeta_one 2]
    exact harmonicZeta_mono hm
  have hnum_pos : (0 : ℚ) < ((n : ℚ) ^ 2) * harmonicZeta 2 m - 1 := by
    have hn2_ge4 : (4 : ℚ) ≤ (n : ℚ) ^ 2 := by nlinarith [hn_ge2]
    nlinarith [hn2_ge4, hH_ge1]
  have hn_pos : (0 : ℚ) < (n : ℚ) := by linarith [hn_ge2]
  have hp_pos : 0 < centralFactProd m n := centralFactProd_pos hmn
  positivity

/-- **Key Factorization Lemma for Single-Pass `ζ(5)` Induction**:
For `m ≥ 1` and `m + 1 < n`,
`remKernel5 m n = coeff5 (m + 1) / (n * P_{m+1}(n)) + remKernel5 (m + 1) n`. -/
theorem remKernel5_step {m n : ℕ} (hm : 1 ≤ m) (hmn : m + 1 < n) :
    remKernel5 m n =
      coeff5 (m + 1) / ((n : ℚ) * centralFactProd (m + 1) n) + remKernel5 (m + 1) n := by
  unfold remKernel5 absRemKernel5 coeff5
  have hs1 : m + 1 - 1 = m := by omega
  have hpow : (-1 : ℚ) ^ m = (-1 : ℚ) ^ (m - 1) * (-1 : ℚ) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    exact pow_succ (-1 : ℚ) (m - 1)
  have hpow1 : (-1 : ℚ) ^ (m + 1) = (-1 : ℚ) ^ (m - 1) := by
    rw [pow_succ, hpow]
    ring
  rw [hs1, hpow1, hpow, centralFactProd_succ, Nat.factorial_succ, harmonicZeta_succ]
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hps0 : centralFactProd m n ≠ 0 := centralFactProd_ne_zero (by omega)
  have hdiff_pos : 0 < (n : ℚ) ^ 2 - ((m + 1 : ℕ) : ℚ) ^ 2 := by
    have hlt : ((m + 1 : ℕ) : ℚ) < (n : ℚ) := by exact_mod_cast hmn
    have hnn : (0 : ℚ) ≤ ((m + 1 : ℕ) : ℚ) := by positivity
    nlinarith [hlt, hnn]
  set D : ℚ := (n : ℚ) ^ 2 - ((m + 1 : ℕ) : ℚ) ^ 2 with hD_def
  set M1 : ℚ := ((m + 1 : ℕ) : ℚ) with hM1_def
  have hD0 : D ≠ 0 := ne_of_gt hdiff_pos
  have hM1_0 : M1 ≠ 0 := by rw [hM1_def]; positivity
  field_simp [hn0, hps0, hM1_0, hD0]
  rw [hD_def, hM1_def]
  push_cast
  ring

/-- Base case `m = 1` of the `ζ(5)` kernel: `remKernel5 1 n = 1 / n⁵` for `n > 1`. -/
theorem remKernel5_one {n : ℕ} (hn : 1 < n) :
    remKernel5 1 n = 1 / ((n : ℚ) ^ 5) := by
  unfold remKernel5 absRemKernel5
  rw [harmonicZeta_one, centralFactProd_succ, centralFactProd_zero]
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff_pos : 0 < (n : ℚ) ^ 2 - 1 := by
    have hge2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    nlinarith [hge2]
  have hdiff0 : (n : ℚ) ^ 2 - 1 ≠ 0 := ne_of_gt hdiff_pos
  simp only [Nat.sub_self, pow_zero, Nat.factorial_one, Nat.cast_one, one_pow,
    one_mul, Nat.zero_add, mul_one]
  field_simp [hn0, hdiff0]

/-- **Exact Finite-Horizon Remainder Identity for `ζ(5)`** (Equation 18, Finite-`N` Form):
For all `1 ≤ m ≤ B ≤ N`, `H_N^(5) - zetaApprox5Fin B N m = ∑_{n=B+1}^N remKernel5 m n`. -/
theorem harmonicZeta_five_sub_fin {B N m : ℕ} (hm : 1 ≤ m) (hmB : m ≤ B) (hBN : B ≤ N) :
    harmonicZeta 5 N - zetaApprox5Fin B N m =
      intervalSum (remKernel5 m) (B + 1) (N + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero =>
    rw [Nat.add_zero]
    unfold zetaApprox5Fin
    rw [intervalSum_self, add_zero, harmonicZeta_sub_eq_intervalSum hBN]
    unfold intervalSum
    apply Finset.sum_congr rfl
    intro j _
    exact (remKernel5_one (by omega)).symm
  | succ k ih =>
    let s : ℕ := 1 + k
    have hs1 : 1 ≤ s := by dsimp only [s]; omega
    have hsB : s ≤ B := by dsimp only [s]; omega
    have hprev := ih hsB
    change harmonicZeta 5 N - zetaApprox5Fin B N s =
      intervalSum (remKernel5 s) (B + 1) (N + 1) at hprev
    change harmonicZeta 5 N - zetaApprox5Fin B N (s + 1) =
      intervalSum (remKernel5 (s + 1)) (B + 1) (N + 1)
    unfold zetaApprox5Fin at hprev ⊢
    rw [intervalSum_succ_right (by dsimp only [s]; omega)]
    have hstep_sum :
        intervalSum (remKernel5 s) (B + 1) (N + 1) =
          coeff5 (s + 1) * (telescopingPot (s + 1) B - telescopingPot (s + 1) N) +
            intervalSum (remKernel5 (s + 1)) (B + 1) (N + 1) := by
      have hs1B : s + 1 ≤ B := by dsimp only [s]; omega
      rw [← intervalSum_inv_centralFactProd (by omega) hs1B hBN,
          ← intervalSum_mul_const, ← intervalSum_add_distrib]
      unfold intervalSum
      apply Finset.sum_congr rfl
      intro j _
      dsimp only
      rw [mul_one_div]
      exact remKernel5_step hs1 (by dsimp only [s] at hmB ⊢; omega)
    linarith [hprev, hstep_sum]

/-- Boundary tail relation between `zetaApprox5 B m` and `zetaApprox5Fin B N m`. -/
theorem zetaApprox5_sub_fin (B N m : ℕ) :
    zetaApprox5 B m - zetaApprox5Fin B N m =
      intervalSum (fun s => coeff5 s * telescopingPot s N) 2 (m + 1) := by
  unfold zetaApprox5 zetaApprox5Fin
  have hsub := (intervalSum_sub_eq 2 (m + 1)
    (fun s => coeff5 s * telescopingPot s B)
    (fun s => coeff5 s * (telescopingPot s B - telescopingPot s N))).symm
  have hsimp :
      intervalSum (fun s => coeff5 s * telescopingPot s B -
          coeff5 s * (telescopingPot s B - telescopingPot s N)) 2 (m + 1) =
        intervalSum (fun s => coeff5 s * telescopingPot s N) 2 (m + 1) := by
    unfold intervalSum
    apply Finset.sum_congr rfl
    intro j _
    ring
  linarith [hsub, hsimp]

/-- **Strict Gap of Rational Dedekind Bounds for `ζ(5)`**:
For `k ≥ 1` with `2k + 1 ≤ B`, `Z_{B, 2k+1}^(5) < Z_{B, 2k}^(5)`. -/
theorem zetaApprox5_even_sub_odd {k : ℕ} (hk : 1 ≤ k) (B : ℕ) :
    zetaApprox5 B (2 * k) - zetaApprox5 B (2 * k + 1) =
      (((Nat.factorial (2 * k) : ℕ) : ℚ) ^ 2) *
        harmonicZeta 2 (2 * k) * telescopingPot (2 * k + 1) B := by
  rw [zetaApprox5_succ (m := 2 * k) (by omega) B]
  unfold coeff5
  have hsub : 2 * k + 1 - 1 = 2 * k := by omega
  have heven : (-1 : ℚ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  have hodd : (-1 : ℚ) ^ (2 * k + 1) = -1 := by rw [pow_succ, heven]; norm_num
  rw [hsub, hodd]
  ring

theorem zetaApprox5_odd_lt_even {B k : ℕ} (hk : 1 ≤ k) (hkB : 2 * k + 1 ≤ B) :
    zetaApprox5 B (2 * k + 1) < zetaApprox5 B (2 * k) := by
  have hgap := zetaApprox5_even_sub_odd hk B
  have hf_pos : (0 : ℚ) < ((Nat.factorial (2 * k) : ℕ) : ℚ) ^ 2 := by
    have hfp : (0 : ℚ) < ((Nat.factorial (2 * k) : ℕ) : ℚ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hH_pos : 0 < harmonicZeta 2 (2 * k) := harmonicZeta_pos (by omega)
  have ht_pos : 0 < telescopingPot (2 * k + 1) B := telescopingPot_pos (by omega) hkB
  have hprod : 0 < (((Nat.factorial (2 * k) : ℕ) : ℚ) ^ 2) *
      harmonicZeta 2 (2 * k) * telescopingPot (2 * k + 1) B :=
    mul_pos (mul_pos hf_pos hH_pos) ht_pos
  linarith [hgap, hprod]

/-- **Uniform `N`-Independent Lower Dedekind Gap for `ζ(5)` (`m = 2k + 1`)**:
For `2k + 1 ≤ B < N`,
`0 < absRemKernel5 (2k + 1) (B + 1) ≤ H_N^(5) - zetaApprox5Fin B N (2k + 1)`. -/
theorem zeta5_fin_lower_gap {B k N : ℕ} (hkB : 2 * k + 1 ≤ B) (hBN : B < N) :
    absRemKernel5 (2 * k + 1) (B + 1) ≤ harmonicZeta 5 N - zetaApprox5Fin B N (2 * k + 1) := by
  rw [harmonicZeta_five_sub_fin (by omega) hkB (Nat.le_of_lt hBN)]
  have hsub : 2 * k + 1 - 1 = 2 * k := by omega
  have heven : (-1 : ℚ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  have hkern : remKernel5 (2 * k + 1) = absRemKernel5 (2 * k + 1) := by
    funext n
    unfold remKernel5
    rw [hsub, heven, one_mul]
  rw [hkern, intervalSum_succ_left (by omega)]
  have htail : 0 ≤ intervalSum (absRemKernel5 (2 * k + 1)) (B + 2) (N + 1) :=
    intervalSum_nonneg fun n hn _ => le_of_lt (absRemKernel5_pos (by omega) (by omega))
  linarith [htail]

/-- **Uniform `N`-Independent Upper Dedekind Gap for `ζ(5)` (`m = 2k`, `k ≥ 1`)**:
For `1 ≤ k` and `2k ≤ B < N`,
`0 < absRemKernel5 (2k) (B + 1) ≤ zetaApprox5Fin B N (2k) - H_N^(5)`. -/
theorem zeta5_fin_upper_gap {B k N : ℕ} (hk : 1 ≤ k) (hkB : 2 * k ≤ B) (hBN : B < N) :
    absRemKernel5 (2 * k) (B + 1) ≤ zetaApprox5Fin B N (2 * k) - harmonicZeta 5 N := by
  have hfin := harmonicZeta_five_sub_fin (by omega) hkB (Nat.le_of_lt hBN)
  have hsub : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  have hodd : (-1 : ℚ) ^ (2 * k - 1) = -1 := by
    rw [hsub, pow_succ, pow_mul]
    norm_num
  have hpull : intervalSum (remKernel5 (2 * k)) (B + 1) (N + 1) =
      (-1 : ℚ) * intervalSum (absRemKernel5 (2 * k)) (B + 1) (N + 1) := by
    unfold remKernel5
    rw [hodd]
    exact intervalSum_mul_const (B + 1) (N + 1) (-1 : ℚ) (absRemKernel5 (2 * k))
  rw [hpull, intervalSum_succ_left (by omega)] at hfin
  have htail : 0 ≤ intervalSum (absRemKernel5 (2 * k)) (B + 2) (N + 1) :=
    intervalSum_nonneg fun n hn _ => le_of_lt (absRemKernel5_pos (by omega) (by omega))
  linarith [hfin, htail]

/-- **Diagonal Finite-Horizon Error Bound for `ζ(5)`**:
For `1 ≤ B < N`,
`|H_N^(5) - zetaApprox5Fin B N B| < H_B^(2) / (2 * B³ * choose(2B, B))`
(and strictly `< 1 / (B³ * choose(2B, B))` purely rationally via `H_B^(2) < 2`). -/
theorem abs_harmonicZeta_five_sub_fin_lt {B N : ℕ} (hB : 1 ≤ B) (hBN : B < N) :
    |harmonicZeta 5 N - zetaApprox5Fin B N B| <
      harmonicZeta 2 B / (2 * ((B : ℚ) ^ 3) * ((Nat.choose (2 * B) B : ℕ) : ℚ)) := by
  rw [harmonicZeta_five_sub_fin hB (Nat.le_refl B) (Nat.le_of_lt hBN)]
  have hpull : intervalSum (remKernel5 B) (B + 1) (N + 1) =
      ((-1 : ℚ) ^ (B - 1)) * intervalSum (absRemKernel5 B) (B + 1) (N + 1) := by
    unfold remKernel5
    exact intervalSum_mul_const (B + 1) (N + 1) ((-1 : ℚ) ^ (B - 1)) (absRemKernel5 B)
  have hsum_nonneg : 0 ≤ intervalSum (absRemKernel5 B) (B + 1) (N + 1) :=
    intervalSum_nonneg fun n hn _ => le_of_lt (absRemKernel5_pos hB (by omega))
  rw [hpull, abs_neg_one_pow_mul_of_nonneg (B - 1) hsum_nonneg]
  let C : ℚ := (((Nat.factorial B : ℕ) : ℚ) ^ 2) * harmonicZeta 2 B / ((B : ℚ) ^ 2)
  have hB_pos : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr hB
  have hH_pos : 0 < harmonicZeta 2 B := harmonicZeta_pos hB
  have hf_pos : (0 : ℚ) < ((Nat.factorial B : ℕ) : ℚ) ^ 2 := by
    have hfp : (0 : ℚ) < ((Nat.factorial B : ℕ) : ℚ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos B)
    positivity
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hlt_sum :
      intervalSum (absRemKernel5 B) (B + 1) (N + 1) <
        intervalSum (fun n => C * (1 / ((n : ℚ) * centralFactProd B n))) (B + 1) (N + 1) := by
    apply intervalSum_lt_intervalSum (by omega)
    intro n hn _
    unfold absRemKernel5
    dsimp only [C]
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
    have hBn : (B : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : B < n)
    have hp_pos : 0 < centralFactProd B n := centralFactProd_pos (by omega)
    rw [mul_one_div, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hn2_pos : (0 : ℚ) < (n : ℚ) ^ 2 := sq_pos_of_pos hn_pos
    have hB2_lt_n2 : (B : ℚ) ^ 2 < (n : ℚ) ^ 2 := by nlinarith [hB_pos, hBn]
    have hcore : ((n : ℚ) ^ 2 * harmonicZeta 2 B - 1) * ((B : ℚ) ^ 2 * (n : ℚ)) <
        harmonicZeta 2 B * ((n : ℚ) ^ 5) := by
      have h1 : ((n : ℚ) ^ 2 * harmonicZeta 2 B - 1) * ((B : ℚ) ^ 2 * (n : ℚ)) <
          ((n : ℚ) ^ 2 * harmonicZeta 2 B) * ((B : ℚ) ^ 2 * (n : ℚ)) := by
        have hBn_pos : (0 : ℚ) < (B : ℚ) ^ 2 * (n : ℚ) := by positivity
        linarith [hBn_pos]
      have h2 : ((n : ℚ) ^ 2 * harmonicZeta 2 B) * ((B : ℚ) ^ 2 * (n : ℚ)) <
          ((n : ℚ) ^ 2 * harmonicZeta 2 B) * ((n : ℚ) ^ 2 * (n : ℚ)) := by
        have hfac : (0 : ℚ) < (n : ℚ) ^ 2 * harmonicZeta 2 B := by positivity
        exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hB2_lt_n2 hn_pos) hfac
      have hid : ((n : ℚ) ^ 2 * harmonicZeta 2 B) * ((n : ℚ) ^ 2 * (n : ℚ)) =
          harmonicZeta 2 B * ((n : ℚ) ^ 5) := by ring
      linarith [h1, h2, hid]
    have hm1 := mul_lt_mul_of_pos_left hcore hf_pos
    have hm2 := mul_lt_mul_of_pos_right hm1 hp_pos
    have hlhs : (((Nat.factorial B : ℕ) : ℚ) ^ 2) *
          (((n : ℚ) ^ 2) * harmonicZeta 2 B - 1) *
          ((B : ℚ) ^ 2 * ((n : ℚ) * centralFactProd B n)) =
        (((Nat.factorial B : ℕ) : ℚ) ^ 2) *
          ((((n : ℚ) ^ 2 * harmonicZeta 2 B - 1) * ((B : ℚ) ^ 2 * (n : ℚ)))) *
          centralFactProd B n := by ring
    have hrhs : (((Nat.factorial B : ℕ) : ℚ) ^ 2) * harmonicZeta 2 B *
          (((n : ℚ) ^ 5) * centralFactProd B n) =
        (((Nat.factorial B : ℕ) : ℚ) ^ 2) *
          (harmonicZeta 2 B * ((n : ℚ) ^ 5)) * centralFactProd B n := by ring
    linarith [hm2, hlhs, hrhs]
  rw [intervalSum_mul_const,
      intervalSum_inv_centralFactProd hB (Nat.le_refl B) (Nat.le_of_lt hBN)] at hlt_sum
  have htN_pos : 0 < telescopingPot B N := telescopingPot_pos hB (by omega)
  have hdrop : C * (telescopingPot B B - telescopingPot B N) < C * telescopingPot B B :=
    mul_lt_mul_of_pos_left (by linarith [htN_pos]) hC_pos
  have hdiag : C * telescopingPot B B =
      harmonicZeta 2 B / (2 * ((B : ℚ) ^ 3) * ((Nat.choose (2 * B) B : ℕ) : ℚ)) := by
    dsimp only [C]
    calc
      (((Nat.factorial B : ℕ) : ℚ) ^ 2) * harmonicZeta 2 B / ((B : ℚ) ^ 2) * telescopingPot B B
        = harmonicZeta 2 B *
            (((((Nat.factorial B : ℕ) : ℚ) ^ 2) * telescopingPot B B) / ((B : ℚ) ^ 2)) := by
          ring
      _ = harmonicZeta 2 B *
            ((1 / (2 * (B : ℚ) * ((Nat.choose (2 * B) B : ℕ) : ℚ))) / ((B : ℚ) ^ 2)) := by
          rw [factorial_sq_mul_telescopingPot_self hB]
      _ = harmonicZeta 2 B / (2 * ((B : ℚ) ^ 3) * ((Nat.choose (2 * B) B : ℕ) : ℚ)) := by
          rw [div_div, mul_one_div]
          congr 1
          ring
  linarith [hlt_sum, hdrop, hdiag]

/-- Purely rational (`π`-free) corollary: using `H_B^(2) < 2`,
`|H_N^(5) - zetaApprox5Fin B N B| < 1 / (B³ * choose(2B, B))` for all `1 ≤ B < N`. -/
theorem abs_harmonicZeta_five_sub_fin_lt_rational {B N : ℕ} (hB : 1 ≤ B) (hBN : B < N) :
    |harmonicZeta 5 N - zetaApprox5Fin B N B| <
      1 / (((B : ℚ) ^ 3) * ((Nat.choose (2 * B) B : ℕ) : ℚ)) := by
  have hmain := abs_harmonicZeta_five_sub_fin_lt hB hBN
  have hH2 : harmonicZeta 2 B < 2 := harmonicZeta_two_lt_two B
  have hB_pos : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr hB
  have hc_pos : (0 : ℚ) < ((Nat.choose (2 * B) B : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hden_pos : (0 : ℚ) < 2 * ((B : ℚ) ^ 3) * ((Nat.choose (2 * B) B : ℕ) : ℚ) := by
    positivity
  have hdiv_lt : harmonicZeta 2 B / (2 * ((B : ℚ) ^ 3) * ((Nat.choose (2 * B) B : ℕ) : ℚ)) <
      2 / (2 * ((B : ℚ) ^ 3) * ((Nat.choose (2 * B) B : ℕ) : ℚ)) :=
    div_lt_div_of_pos_right hH2 hden_pos
  have htwo_cancel : 2 / (2 * ((B : ℚ) ^ 3) * ((Nat.choose (2 * B) B : ℕ) : ℚ)) =
      1 / (((B : ℚ) ^ 3) * ((Nat.choose (2 * B) B : ℕ) : ℚ)) := by
    have hB0 : (B : ℚ) ≠ 0 := ne_of_gt hB_pos
    have hc0 : ((Nat.choose (2 * B) B : ℕ) : ℚ) ≠ 0 := ne_of_gt hc_pos
    field_simp [hB0, hc0]
  linarith [hmain, hdiv_lt, htwo_cancel]

end Horizon

end ConstructiveContinuum
