/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Valuation.HarmonicLog
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Central Factorial Kernels and Rational Telescoping Potentials (`TelescopingKernel`)

File path: `ConstructiveContinuum/Horizon/TelescopingKernel.lean`

This file formalizes Lemma 6.2 of the manuscript strictly over `ℚ` (100% computable, free of
`Real` and `Classical.choice`), providing the algebraic engine for `ZetaLadder.lean` and
`DiscreteGamma.lean`:
1. **Horizon-Truncated Zeta Sums (`harmonicZeta k B`)**: `H_B^(k) = ∑_{n=1}^B 1 / n^k ∈ ℚ`,
   horizon tail splitting `H_N^(k) - H_B^(k)`, and the purely rational upper bound `H_B^(2) < 2`.
2. **Central Factorial Kernel (`centralFactProd r n`)**: `∏_{j=1}^r (n² - j²)` and its exact
   factorization into symmetric consecutive integers `(n - r) ⋯ (n + r)`.
3. **Rational Telescoping Potential (`telescopingPot r n`)** (`T_r(n)`):
   * Exact step difference: `T_r(n - 1) - T_r(n) = 1 / (n * ∏_{j=1}^r (n² - j²))`;
   * Exact finite-horizon telescoping over `[B + 1, N + 1)`: `= T_r(B) - T_r(N)`;
   * Diagonal binomial identity: `(B!)² * T_B(B) = 1 / (2 * B * B.centralBinom)`;
   * Purely rational tail decay: `0 < T_r(N) ≤ 1 / (2 * r * (N - r + 1)^(2r))`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Horizon

open Valuation

/-! ### 1. Horizon-Truncated Zeta Sums `harmonicZeta` (`H_B^(k)`) -/

/-- Horizon-truncated rational Zeta sum `H_B^(k) = ∑_{n=1}^B 1 / n^k ∈ ℚ` (`0` at `B = 0`). -/
def harmonicZeta (k B : ℕ) : ℚ :=
  intervalSum (fun n => 1 / ((n : ℚ) ^ k)) 1 (B + 1)

@[simp]
theorem harmonicZeta_zero (k : ℕ) : harmonicZeta k 0 = 0 := by
  unfold harmonicZeta
  exact intervalSum_self _ 1

theorem harmonicZeta_one (k : ℕ) : harmonicZeta k 1 = 1 := by
  unfold harmonicZeta
  rw [intervalSum_succ_right (Nat.le_refl 1), intervalSum_self]
  simp

theorem harmonicZeta_succ (k B : ℕ) :
    harmonicZeta k (B + 1) = harmonicZeta k B + 1 / (((B + 1 : ℕ) : ℚ) ^ k) := by
  unfold harmonicZeta
  exact intervalSum_succ_right (by omega) _

theorem harmonicZeta_pos {k B : ℕ} (hB : 0 < B) : 0 < harmonicZeta k B := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hB
  clear hB
  induction m with
  | zero =>
    simp [harmonicZeta_one]
  | succ d ih =>
    rw [show 1 + (d + 1) = (1 + d) + 1 by omega, harmonicZeta_succ]
    have hterm : (0 : ℚ) < 1 / (((1 + d + 1 : ℕ) : ℚ) ^ k) := by positivity
    linarith [ih]

theorem harmonicZeta_mono {k B₁ B₂ : ℕ} (h : B₁ ≤ B₂) :
    harmonicZeta k B₁ ≤ harmonicZeta k B₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, harmonicZeta_succ]
    have hterm : (0 : ℚ) ≤ 1 / (((B₁ + m + 1 : ℕ) : ℚ) ^ k) := by positivity
    linarith [ih (by omega)]

/-- Finite out-of-horizon Zeta remainder over `n ∈ [B + 1, N + 1)`:
`H_N^(k) - H_B^(k) = ∑_{n=B+1}^N 1 / n^k` for `B ≤ N`. -/
theorem harmonicZeta_sub_eq_intervalSum {k B N : ℕ} (hBN : B ≤ N) :
    harmonicZeta k N - harmonicZeta k B =
      intervalSum (fun n => 1 / ((n : ℚ) ^ k)) (B + 1) (N + 1) := by
  unfold harmonicZeta
  have hsplit := intervalSum_add_adjacent (by omega : 1 ≤ B + 1) (by omega : B + 1 ≤ N + 1)
    (fun n => 1 / ((n : ℚ) ^ k))
  linarith [hsplit]

/-- Purely rational (π-free) upper bound on truncated `ζ(2)`:
`H_B^(2) ≤ 2 - 1 / B < 2` for every `B ≥ 1`. -/
theorem harmonicZeta_two_le_two_sub_inv {B : ℕ} (hB : 1 ≤ B) :
    harmonicZeta 2 B ≤ 2 - 1 / (B : ℚ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hB
  clear hB
  induction d with
  | zero =>
    rw [Nat.add_zero, harmonicZeta_one]
    norm_num
  | succ m ih =>
    let n : ℕ := 1 + m
    change harmonicZeta 2 (n + 1) ≤ 2 - 1 / ((n + 1 : ℕ) : ℚ)
    rw [harmonicZeta_succ]
    have hn_pos : (0 : ℚ) < (n : ℚ) := by dsimp only [n]; positivity
    have hn1_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by positivity
    have hcast : ((n + 1 : ℕ) : ℚ) = (n : ℚ) + 1 := by push_cast; ring
    have hstep : 1 / (((n + 1 : ℕ) : ℚ) ^ 2) ≤ 1 / (n : ℚ) - 1 / ((n + 1 : ℕ) : ℚ) := by
      have hdiff : 1 / (n : ℚ) - 1 / ((n + 1 : ℕ) : ℚ) =
          1 / ((n : ℚ) * ((n + 1 : ℕ) : ℚ)) := by
        rw [hcast]
        have hn0 : (n : ℚ) ≠ 0 := ne_of_gt hn_pos
        have hn10 : (n : ℚ) + 1 ≠ 0 := by linarith [hn_pos]
        field_simp [hn0, hn10]
        ring
      rw [hdiff, div_le_div_iff₀ (sq_pos_of_pos hn1_pos) (mul_pos hn_pos hn1_pos)]
      rw [hcast]
      nlinarith [hn_pos]
    linarith [ih, hstep]

theorem harmonicZeta_two_lt_two (B : ℕ) : harmonicZeta 2 B < 2 := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · rw [harmonicZeta_zero]
    norm_num
  · have hle := harmonicZeta_two_le_two_sub_inv hB
    have hinv : (0 : ℚ) < 1 / (B : ℚ) := by positivity
    linarith [hle, hinv]

/-! ### 2. Central Factorial Product and Symmetric Falling Product -/

/-- Central factorial product `P_r(n) = ∏_{j=1}^r (n² - j²) ∈ ℚ`. -/
def centralFactProd (r n : ℕ) : ℚ :=
  (Finset.range r).prod fun j => (n : ℚ) ^ 2 - ((j + 1 : ℕ) : ℚ) ^ 2

@[simp]
theorem centralFactProd_zero (n : ℕ) : centralFactProd 0 n = 1 := by
  simp [centralFactProd]

theorem centralFactProd_succ (r n : ℕ) :
    centralFactProd (r + 1) n =
      centralFactProd r n * ((n : ℚ) ^ 2 - ((r + 1 : ℕ) : ℚ) ^ 2) := by
  unfold centralFactProd
  exact Finset.prod_range_succ _ r

theorem centralFactProd_pos {r n : ℕ} (hrn : r < n) : 0 < centralFactProd r n := by
  induction r with
  | zero => simp [centralFactProd_zero]
  | succ k ih =>
    rw [centralFactProd_succ]
    have hprev : 0 < centralFactProd k n := ih (by omega)
    have hk_lt : ((k + 1 : ℕ) : ℚ) < (n : ℚ) := by exact_mod_cast hrn
    have hk_nonneg : (0 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := by positivity
    have hdiff : 0 < (n : ℚ) ^ 2 - ((k + 1 : ℕ) : ℚ) ^ 2 := by
      nlinarith [hk_lt, hk_nonneg]
    exact mul_pos hprev hdiff

theorem centralFactProd_ne_zero {r n : ℕ} (hrn : r < n) : centralFactProd r n ≠ 0 :=
  ne_of_gt (centralFactProd_pos hrn)

/-- Symmetric consecutive product `∏_{i=0}^{2r-1} (n - r + 1 + i) = (n - r + 1) ⋯ (n + r) ∈ ℚ`
for `n ≥ r`. -/
def symmConsecProd (r n : ℕ) : ℚ :=
  (Finset.range (2 * r)).prod fun i => (n : ℚ) - (r : ℚ) + 1 + (i : ℚ)

@[simp]
theorem symmConsecProd_zero (n : ℕ) : symmConsecProd 0 n = 1 := by
  simp [symmConsecProd]

/-- Recursive expansion adding one outer pair to `(n - r) * symmConsecProd r n`:
`((n - (r + 1)) * ((n - r) * symmConsecProd r n) = (n - (r + 1)) * symmConsecProd (r + 1) n`
Wait: more directly, `(n - r) * symmConsecProd r n` spans the `2r + 1` factors from `n - r`
to `n + r`, which equals `n * centralFactProd r n`! -/
theorem sub_mul_symmConsecProd_eq_centralFactProd (r n : ℕ) :
    ((n : ℚ) - (r : ℚ)) * symmConsecProd r n = (n : ℚ) * centralFactProd r n := by
  induction r with
  | zero =>
    simp [symmConsecProd_zero, centralFactProd_zero]
  | succ k ih =>
    -- Relate `symmConsecProd (k + 1) n` to `(n - k) * symmConsecProd k n * (n + k + 1)`
    have hstep : symmConsecProd (k + 1) n =
        ((n : ℚ) - (k : ℚ)) * symmConsecProd k n * ((n : ℚ) + ((k + 1 : ℕ) : ℚ)) := by
      unfold symmConsecProd
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2k, Finset.prod_range_succ]
      -- Peel off the `i = 0` term from `Finset.range (2 * k + 1)`
      have hhead : (Finset.range (2 * k + 1)).prod
            (fun i => (n : ℚ) - ((k + 1 : ℕ) : ℚ) + 1 + (i : ℚ)) =
          ((n : ℚ) - (k : ℚ)) *
            (Finset.range (2 * k)).prod (fun i => (n : ℚ) - (k : ℚ) + 1 + (i : ℚ)) := by
        rw [Finset.prod_range_succ']
        have h0 : (n : ℚ) - ((k + 1 : ℕ) : ℚ) + 1 + ((0 : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := by
          push_cast; ring
        have hshift : (Finset.range (2 * k)).prod
              (fun i => (n : ℚ) - ((k + 1 : ℕ) : ℚ) + 1 + ((i + 1 : ℕ) : ℚ)) =
            (Finset.range (2 * k)).prod (fun i => (n : ℚ) - (k : ℚ) + 1 + (i : ℚ)) := by
          apply Finset.prod_congr rfl
          intro i _
          push_cast
          ring
        rw [h0, hshift, mul_comm]
      rw [hhead]
      have hlast : (n : ℚ) - ((k + 1 : ℕ) : ℚ) + 1 + ((2 * k + 1 : ℕ) : ℚ) =
          (n : ℚ) + ((k + 1 : ℕ) : ℚ) := by
        push_cast; ring
      rw [hlast]
    rw [hstep, centralFactProd_succ]
    calc
      ((n : ℚ) - ((k + 1 : ℕ) : ℚ)) *
          (((n : ℚ) - (k : ℚ)) * symmConsecProd k n * ((n : ℚ) + ((k + 1 : ℕ) : ℚ)))
        = (((n : ℚ) - (k : ℚ)) * symmConsecProd k n) *
            (((n : ℚ) - ((k + 1 : ℕ) : ℚ)) * ((n : ℚ) + ((k + 1 : ℕ) : ℚ))) := by ring
      _ = ((n : ℚ) * centralFactProd k n) *
            ((n : ℚ) ^ 2 - ((k + 1 : ℕ) : ℚ) ^ 2) := by
            rw [ih]
            ring
      _ = (n : ℚ) * (centralFactProd k n * ((n : ℚ) ^ 2 - ((k + 1 : ℕ) : ℚ) ^ 2)) := by ring

/-- Shifting `n ↦ n - 1` on `symmConsecProd` shifts the product window by one step:
`(n + r) * symmConsecProd r (n - 1) = (n - r) * symmConsecProd r n` for `n ≥ 1`. -/
theorem symmConsecProd_shift {r n : ℕ} (hn : 1 ≤ n) :
    ((n : ℚ) + (r : ℚ)) * symmConsecProd r (n - 1) =
      ((n : ℚ) - (r : ℚ)) * symmConsecProd r n := by
  have hn_cast : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := Nat.cast_sub hn
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [symmConsecProd_zero]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    have hlen : 2 * (1 + k) = (2 * k + 1) + 1 := by omega
    unfold symmConsecProd
    rw [hlen]
    -- Expand `LHS` at the top (`prod_range_succ`) and `RHS` at the bottom (`prod_range_succ'`)
    have hlhs : (Finset.range ((2 * k + 1) + 1)).prod
          (fun i => ((n - 1 : ℕ) : ℚ) - ((1 + k : ℕ) : ℚ) + 1 + (i : ℚ)) =
        ((n : ℚ) - ((1 + k : ℕ) : ℚ)) *
          (Finset.range (2 * k + 1)).prod
            (fun i => (n : ℚ) - ((1 + k : ℕ) : ℚ) + 1 + (i : ℚ)) := by
      rw [Finset.prod_range_succ']
      have h0 : ((n - 1 : ℕ) : ℚ) - ((1 + k : ℕ) : ℚ) + 1 + ((0 : ℕ) : ℚ) =
          (n : ℚ) - ((1 + k : ℕ) : ℚ) := by
        rw [hn_cast]; push_cast; ring
      have hmid : (Finset.range (2 * k + 1)).prod
            (fun i => ((n - 1 : ℕ) : ℚ) - ((1 + k : ℕ) : ℚ) + 1 + ((i + 1 : ℕ) : ℚ)) =
          (Finset.range (2 * k + 1)).prod
            (fun i => (n : ℚ) - ((1 + k : ℕ) : ℚ) + 1 + (i : ℚ)) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [hn_cast]; push_cast; ring
      rw [h0, hmid, mul_comm]
    have hrhs : (Finset.range ((2 * k + 1) + 1)).prod
          (fun i => (n : ℚ) - ((1 + k : ℕ) : ℚ) + 1 + (i : ℚ)) =
        (Finset.range (2 * k + 1)).prod
            (fun i => (n : ℚ) - ((1 + k : ℕ) : ℚ) + 1 + (i : ℚ)) *
          ((n : ℚ) + ((1 + k : ℕ) : ℚ)) := by
      rw [Finset.prod_range_succ]
      congr 1
      push_cast; ring
    rw [hlhs, hrhs]
    ring

theorem symmConsecProd_pos {r n : ℕ} (hrn : r ≤ n) : 0 < symmConsecProd r n := by
  unfold symmConsecProd
  apply Finset.prod_pos
  intro i _
  have hle : (r : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hrn
  have hi : (0 : ℚ) ≤ (i : ℚ) := Nat.cast_nonneg i
  linarith [hle, hi]

theorem symmConsecProd_ne_zero {r n : ℕ} (hrn : r ≤ n) : symmConsecProd r n ≠ 0 :=
  ne_of_gt (symmConsecProd_pos hrn)

/-- Exact evaluation at the diagonal `n = r`:
`symmConsecProd r r = 1 * 2 * ⋯ * (2r) = (2r)!`. -/
theorem symmConsecProd_self (r : ℕ) :
    symmConsecProd r r = ((Nat.factorial (2 * r) : ℕ) : ℚ) := by
  unfold symmConsecProd
  have hsimp : (Finset.range (2 * r)).prod (fun i => (r : ℚ) - (r : ℚ) + 1 + (i : ℚ)) =
      (Finset.range (2 * r)).prod (fun i => ((i + 1 : ℕ) : ℚ)) := by
    apply Finset.prod_congr rfl
    intro i _
    push_cast; ring
  rw [hsimp]
  generalize 2 * r = m
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

/-! ### 3. Rational Telescoping Potential `telescopingPot` (`T_r(n)`, Lemma 6.2) -/

/-- **Rational Telescoping Potential `T_r(n)`** (Lemma 6.2 of the manuscript):
`T_r(n) = 1 / (2r * (n - r + 1)(n - r + 2) ⋯ (n + r)) ∈ ℚ` (`0` if `r = 0`). -/
def telescopingPot (r n : ℕ) : ℚ :=
  1 / (2 * (r : ℚ) * symmConsecProd r n)

theorem telescopingPot_pos {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    0 < telescopingPot r n := by
  unfold telescopingPot
  have hr_q : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr
  have hprod : 0 < symmConsecProd r n := symmConsecProd_pos hrn
  positivity

/-- **Lemma 6.2(a) (Exact Step Difference Identity)**:
For `r ≥ 1` and `n > r`,
`T_r(n - 1) - T_r(n) = 1 / (n * ∏_{j=1}^r (n² - j²))`. -/
theorem telescopingPot_sub_step {r n : ℕ} (hr : 1 ≤ r) (hrn : r < n) :
    telescopingPot r (n - 1) - telescopingPot r n =
      1 / ((n : ℚ) * centralFactProd r n) := by
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc0 : centralFactProd r n ≠ 0 := centralFactProd_ne_zero hrn
  have hp_prev : symmConsecProd r (n - 1) ≠ 0 := symmConsecProd_ne_zero (by omega)
  have hp_curr : symmConsecProd r n ≠ 0 := symmConsecProd_ne_zero (by omega)
  have hshift := symmConsecProd_shift (r := r) (n := n) (by omega)
  have hcent := sub_mul_symmConsecProd_eq_centralFactProd r n
  unfold telescopingPot
  rw [div_sub_div _ _ (mul_ne_zero (mul_ne_zero two_ne_zero hr0) hp_prev)
        (mul_ne_zero (mul_ne_zero two_ne_zero hr0) hp_curr)]
  rw [eq_div_iff (mul_ne_zero hn0 hc0)]
  -- Cross-multiply and cancel using `hshift` and `hcent`
  have hnum : (1 * (2 * (r : ℚ) * symmConsecProd r n) -
        2 * (r : ℚ) * symmConsecProd r (n - 1) * 1) * ((n : ℚ) + (r : ℚ)) =
      2 * (r : ℚ) * symmConsecProd r n * (2 * (r : ℚ)) := by
    calc
      (1 * (2 * (r : ℚ) * symmConsecProd r n) -
          2 * (r : ℚ) * symmConsecProd r (n - 1) * 1) * ((n : ℚ) + (r : ℚ))
        = 2 * (r : ℚ) * (symmConsecProd r n * ((n : ℚ) + (r : ℚ)) -
            ((n : ℚ) + (r : ℚ)) * symmConsecProd r (n - 1)) := by ring
      _ = 2 * (r : ℚ) * (symmConsecProd r n * ((n : ℚ) + (r : ℚ)) -
            ((n : ℚ) - (r : ℚ)) * symmConsecProd r n) := by rw [hshift]
      _ = 2 * (r : ℚ) * symmConsecProd r n * (2 * (r : ℚ)) := by ring
  have hnr_pos : (0 : ℚ) < (n : ℚ) + (r : ℚ) := by positivity
  have hnr0 : (n : ℚ) + (r : ℚ) ≠ 0 := ne_of_gt hnr_pos
  apply mul_right_cancel₀ hnr0
  rw [div_mul_eq_mul_div, mul_right_comm _ _ ((n : ℚ) + (r : ℚ)),
      mul_comm ((n : ℚ) * centralFactProd r n), ← mul_assoc, hnum]
  have hden_eq : 2 * (r : ℚ) * symmConsecProd r (n - 1) *
        (2 * (r : ℚ) * symmConsecProd r n) * ((n : ℚ) + (r : ℚ)) =
      (2 * (r : ℚ) * symmConsecProd r n * (2 * (r : ℚ))) *
        (((n : ℚ) - (r : ℚ)) * symmConsecProd r n) := by
    calc
      2 * (r : ℚ) * symmConsecProd r (n - 1) *
          (2 * (r : ℚ) * symmConsecProd r n) * ((n : ℚ) + (r : ℚ))
        = (2 * (r : ℚ) * symmConsecProd r n * (2 * (r : ℚ))) *
            (((n : ℚ) + (r : ℚ)) * symmConsecProd r (n - 1)) := by ring
      _ = (2 * (r : ℚ) * symmConsecProd r n * (2 * (r : ℚ))) *
            (((n : ℚ) - (r : ℚ)) * symmConsecProd r n) := by rw [hshift]
  rw [← hcent]
  have hfac0 : 2 * (r : ℚ) * symmConsecProd r n * (2 * (r : ℚ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hr0) hp_curr)
      (mul_ne_zero two_ne_zero hr0)
  have hden0 : 2 * (r : ℚ) * symmConsecProd r (n - 1) *
      (2 * (r : ℚ) * symmConsecProd r n) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hr0) hp_prev)
      (mul_ne_zero (mul_ne_zero two_ne_zero hr0) hp_curr)
  rw [eq_comm]
  rw [div_mul_eq_mul_div, div_eq_iff hden0]
  calc
    1 * ((n : ℚ) + (r : ℚ)) *
        (2 * (r : ℚ) * symmConsecProd r (n - 1) * (2 * (r : ℚ) * symmConsecProd r n))
      = 2 * (r : ℚ) * symmConsecProd r (n - 1) *
          (2 * (r : ℚ) * symmConsecProd r n) * ((n : ℚ) + (r : ℚ)) := by ring
    _ = (2 * (r : ℚ) * symmConsecProd r n * (2 * (r : ℚ))) *
          (((n : ℚ) - (r : ℚ)) * symmConsecProd r n) := hden_eq
    _ = 2 * (r : ℚ) * symmConsecProd r n * (2 * (r : ℚ)) *
          (((n : ℚ) - (r : ℚ)) * symmConsecProd r n) := rfl

/-- **Lemma 6.2(b) (Exact Finite-Horizon Telescoping Sum)**:
For `1 ≤ r ≤ B ≤ N`,
`∑_{n=B+1}^N 1 / (n * ∏_{j=1}^r (n² - j²)) = T_r(B) - T_r(N)`. -/
theorem intervalSum_inv_centralFactProd {r B N : ℕ} (hr : 1 ≤ r) (hrB : r ≤ B) (hBN : B ≤ N) :
    intervalSum (fun n => 1 / ((n : ℚ) * centralFactProd r n)) (B + 1) (N + 1) =
      telescopingPot r B - telescopingPot r N := by
  have hcongr :
      intervalSum (fun n => 1 / ((n : ℚ) * centralFactProd r n)) (B + 1) (N + 1) =
        intervalSum (fun n => telescopingPot r (n - 1) - telescopingPot r n) (B + 1) (N + 1) := by
    unfold intervalSum
    apply Finset.sum_congr rfl
    intro j _
    exact (telescopingPot_sub_step hr (by omega)).symm
  rw [hcongr]
  -- Shift index `k = n - 1` so `k` runs over `[B, N)`
  have hshift :
      intervalSum (fun n => telescopingPot r (n - 1) - telescopingPot r n) (B + 1) (N + 1) =
        intervalSum (fun k => telescopingPot r k - telescopingPot r (k + 1)) B N := by
    rw [← intervalSum_shift_one (fun k => telescopingPot r k - telescopingPot r (k + 1)) B N]
    unfold intervalSum
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    have hsub : B + 1 + j - 1 = B + j := by omega
    have hadd : B + j + 1 = B + 1 + j := by omega
    rw [hsub, hadd]
  rw [hshift, intervalSum_sub_telescope hBN (telescopingPot r)]

/-- **Diagonal Binomial Identity**:
For every `B ≥ 1`, `(B!)² * T_B(B) = 1 / (2 * B * choose(2B, B))`. -/
theorem factorial_sq_mul_telescopingPot_self {B : ℕ} (hB : 1 ≤ B) :
    (((Nat.factorial B : ℕ) : ℚ) ^ 2) * telescopingPot B B =
      1 / (2 * (B : ℚ) * ((Nat.choose (2 * B) B : ℕ) : ℚ)) := by
  have hchoose_nat : Nat.choose (2 * B) B * (Nat.factorial B * Nat.factorial B) =
      Nat.factorial (2 * B) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left B (by omega : 0 < 2))
    have hsub : 2 * B - B = B := by omega
    rwa [hsub] at h
  have hchoose_q : ((Nat.choose (2 * B) B : ℕ) : ℚ) * (((Nat.factorial B : ℕ) : ℚ) ^ 2) =
      ((Nat.factorial (2 * B) : ℕ) : ℚ) := by
    have h := congrArg (fun m : ℕ => (m : ℚ)) hchoose_nat
    push_cast at h
    linarith [h, sq ((Nat.factorial B : ℕ) : ℚ)]
  unfold telescopingPot
  rw [symmConsecProd_self B]
  have hb0 : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf0 : ((Nat.factorial B : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero B)
  have h2f0 : ((Nat.factorial (2 * B) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * B))
  have hc0 : ((Nat.choose (2 * B) B : ℕ) : ℚ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hchoose_q
    exact h2f0 hchoose_q.symm
  rw [← hchoose_q]
  field_simp [hb0, hf0, hc0]

/-- **Purely Rational Tail Decay Bound on `T_r(N)`**:
For `1 ≤ r ≤ N`, every factor in `symmConsecProd r N` is at least `N - r + 1`, so
`T_r(N) ≤ 1 / (2 * r * (N - r + 1)^(2r))`. -/
theorem telescopingPot_le_pow_bound {r N : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N) :
    telescopingPot r N ≤
      1 / (2 * (r : ℚ) * (((N - r + 1 : ℕ) : ℚ) ^ (2 * r))) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr
  have hbase_pos : (0 : ℚ) < ((N - r + 1 : ℕ) : ℚ) := by positivity
  have hprod_ge : (((N - r + 1 : ℕ) : ℚ) ^ (2 * r)) ≤ symmConsecProd r N := by
    unfold symmConsecProd
    have hconst : (((N - r + 1 : ℕ) : ℚ) ^ (2 * r)) =
        (Finset.range (2 * r)).prod (fun _ => ((N - r + 1 : ℕ) : ℚ)) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hconst]
    apply Finset.prod_le_prod
    · intro _ _
      exact le_of_lt hbase_pos
    · intro i _
      have hsub : ((N - r + 1 : ℕ) : ℚ) = (N : ℚ) - (r : ℚ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hrN, Nat.cast_one]
      have hi : (0 : ℚ) ≤ (i : ℚ) := Nat.cast_nonneg i
      linarith [hsub, hi]
  unfold telescopingPot
  have hden1_pos : (0 : ℚ) < 2 * (r : ℚ) * (((N - r + 1 : ℕ) : ℚ) ^ (2 * r)) := by positivity
  have hden2_pos : (0 : ℚ) < 2 * (r : ℚ) * symmConsecProd r N :=
    mul_pos (mul_pos two_pos hr_pos) (symmConsecProd_pos hrN)
  rw [one_div_le_one_div hden2_pos hden1_pos]
  exact mul_le_mul_of_nonneg_left hprod_ge (by positivity)

end Horizon

end ConstructiveContinuum