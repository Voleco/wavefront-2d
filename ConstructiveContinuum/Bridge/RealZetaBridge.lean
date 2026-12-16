/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Horizon.ZetaLadder
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Bridge to Classical Real Zeta Values `ζ(3)` and `ζ(5)` (`RealZetaBridge`)

File path: `ConstructiveContinuum/Bridge/RealZetaBridge.lean`

**Architectural Isolation Notice**: This file lives inside `Bridge/` and intentionally imports
Mathlib's classical `Real` and infinite series `tsum` (`∑'`) to certify that the purely rational,
computable approximants `zetaApprox3` and `zetaApprox5` from `Horizon/ZetaLadder.lean`
unconditionally trap the external classical constants `ζ(3)` and `ζ(5)`:

1. **Convergence of Truncated Sums**: `(harmonicZeta k N : ℝ) → realZeta k = ∑' n : ℕ, 1/(n+1)^k`
   for all `k ≥ 2`, with `realZeta 2 = π² / 6`.
2. **Strict Rational Dedekind Bounds for `ζ(3)`** (Theorem 6.3(i)):
   `(zetaApprox3 B (2*k) : ℝ) < realZeta 3 < (zetaApprox3 B (2*k + 1) : ℝ)` and
   `|realZeta 3 - zetaApprox3 B B| < 1 / (2 * B³ * choose(2B, B))`.
3. **Strict Rational Dedekind Bounds for `ζ(5)`** (Theorem 6.3(ii)):
   `(zetaApprox5 B (2*k + 1) : ℝ) < realZeta 5 < (zetaApprox5 B (2*k) : ℝ)` and
   `|realZeta 5 - zetaApprox5 B B| < π² / (12 * B³ * choose(2B, B))`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Bridge

open Filter Topology
open _root_.ConstructiveContinuum.Valuation
open _root_.ConstructiveContinuum.Horizon

/-! ### 0. Self-Contained Limit Order & Finite-Sum Helpers -/

/-- Lower-bound counterpart to `le_of_tendsto`: if `f N → L` and eventually `c ≤ f N`,
then `c ≤ L`. -/
theorem const_le_of_tendsto {f : ℕ → ℝ} {L c : ℝ}
    (hf : Tendsto f atTop (nhds L)) (h : ∀ᶠ N in atTop, c ≤ f N) : c ≤ L := by
  have hsub : Tendsto (fun N => c - f N) atTop (nhds (c - L)) :=
    tendsto_const_nhds.sub hf
  have hle0 : c - L ≤ 0 := by
    refine le_of_tendsto hsub ?_
    filter_upwards [h] with N hN
    linarith
  linarith [hle0]

/-- Self-contained scalar multiplication limit `c * f N → 0` when `f N → 0`. -/
theorem tendsto_const_mul_zero (c : ℝ) {f : ℕ → ℝ}
    (hf : Tendsto f atTop (nhds 0)) :
    Tendsto (fun N => c * f N) atTop (nhds 0) := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul]
    exact tendsto_const_nhds
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    rw [Metric.tendsto_atTop] at hf ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hf (ε / |c|) (div_pos hε hc_pos)
    refine ⟨N₀, fun N hN => ?_⟩
    have hdist := hN₀ N hN
    rw [Real.dist_eq, sub_zero] at hdist ⊢
    rw [abs_mul]
    have hmul := mul_lt_mul_of_pos_left hdist hc_pos
    rwa [mul_div_cancel₀ ε (ne_of_gt hc_pos)] at hmul

/-- Self-contained finite-range sum of sequences tending to `0`. -/
theorem tendsto_range_sum_zero (d : ℕ) (g : ℕ → ℕ → ℝ)
    (hg : ∀ j < d, Tendsto (fun N => g j N) atTop (nhds 0)) :
    Tendsto (fun N => (Finset.range d).sum (fun j => g j N)) atTop (nhds 0) := by
  induction d with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact tendsto_const_nhds
  | succ k ih =>
    have hfun : (fun N => (Finset.range (k + 1)).sum (fun j => g j N)) =
        (fun N => (Finset.range k).sum (fun j => g j N) + g k N) := by
      funext N
      exact Finset.sum_range_succ (fun j => g j N) k
    rw [hfun, show (0 : ℝ) = 0 + 0 by ring]
    exact (ih fun j hj => hg j (by omega)).add (hg k (by omega))

/-! ### 1. Classical Real Zeta Series `realZeta` and Convergence of `harmonicZeta` -/

/-- Classical real infinite series `ζ_ℝ(k) = ∑_{n=0}^∞ 1 / (n + 1)^k = ∑_{m=1}^∞ 1 / m^k`. -/
noncomputable def realZeta (k : ℕ) : ℝ :=
  ∑' n : ℕ, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ k)

/-- Partial sum alignment: casting `harmonicZeta k N` to `ℝ` equals the `Finset.range N` partial
sum of `1 / (n + 1)^k`. -/
theorem cast_harmonicZeta_eq_sum_range (k N : ℕ) :
    ((harmonicZeta k N : ℚ) : ℝ) =
      (Finset.range N).sum (fun n => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ k)) := by
  unfold harmonicZeta intervalSum
  have hsub : N + 1 - 1 = N := by omega
  rw [hsub]
  push_cast
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  ring

/-- Self-contained summability of `1 / (n + 1)^k` for `k ≥ 2`, proved directly from the rational
upper bound `harmonicZeta 2 N < 2`. -/
theorem summable_zeta_term {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ k)) := by
  refine summable_of_sum_range_le (c := (2 : ℝ)) (fun n => by positivity) (fun N => ?_)
  have hle_two :
      (Finset.range N).sum (fun n => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ k)) ≤
        (Finset.range N).sum (fun n => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2)) := by
    apply Finset.sum_le_sum
    intro n _
    have hn1_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hpow_le : (((n + 1 : ℕ) : ℝ) ^ 2) ≤ (((n + 1 : ℕ) : ℝ) ^ k) :=
      pow_le_pow_right₀ hn1_ge1 hk
    rw [div_le_div_iff₀ (pow_pos hn1_pos k) (pow_pos hn1_pos 2), one_mul, one_mul]
    exact hpow_le
  rw [← cast_harmonicZeta_eq_sum_range 2 N] at hle_two
  have hlt2 : ((harmonicZeta 2 N : ℚ) : ℝ) < (2 : ℝ) := by
    exact_mod_cast harmonicZeta_two_lt_two N
  linarith [hle_two, hlt2]

/-- Convergence of truncated rational Zeta sums: `(harmonicZeta k N : ℝ) → realZeta k`
as `N → ∞` for every `k ≥ 2`. -/
theorem tendsto_harmonicZeta {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun N : ℕ => ((harmonicZeta k N : ℚ) : ℝ)) atTop (nhds (realZeta k)) := by
  have hfun : (fun N : ℕ => ((harmonicZeta k N : ℚ) : ℝ)) =
      (fun N : ℕ => (Finset.range N).sum (fun n => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ k))) := by
    funext N
    exact cast_harmonicZeta_eq_sum_range k N
  rw [hfun]
  exact (summable_zeta_term hk).hasSum.tendsto_sum_nat

/-- Euler's Basel identity `realZeta 2 = π² / 6`, bridged from Mathlib's `hasSum_zeta_two`. -/
theorem realZeta_two_eq : realZeta 2 = Real.pi ^ 2 / 6 := by
  have hbasel : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) (Real.pi ^ 2 / 6) :=
    hasSum_zeta_two
  have hshift := (hasSum_nat_add_iff' 1).mpr hbasel
  unfold realZeta
  rw [hshift.tsum_eq, Finset.sum_range_one]
  norm_num

/-- Strict inequality `(harmonicZeta 2 B : ℝ) < π² / 6` for every finite budget `B : ℕ`. -/
theorem cast_harmonicZeta_two_lt_pi_sq_div_six (B : ℕ) :
    ((harmonicZeta 2 B : ℚ) : ℝ) < Real.pi ^ 2 / 6 := by
  have hstep : harmonicZeta 2 B < harmonicZeta 2 (B + 1) := by
    rw [harmonicZeta_succ]
    have hpos : (0 : ℚ) < 1 / (((B + 1 : ℕ) : ℚ) ^ 2) := by positivity
    linarith
  have hstep_r : ((harmonicZeta 2 B : ℚ) : ℝ) < ((harmonicZeta 2 (B + 1) : ℚ) : ℝ) := by
    exact_mod_cast hstep
  have hle_lim : ((harmonicZeta 2 (B + 1) : ℚ) : ℝ) ≤ realZeta 2 := by
    refine const_le_of_tendsto (tendsto_harmonicZeta (by omega : 2 ≤ 2)) ?_
    filter_upwards [Filter.eventually_ge_atTop (B + 1)] with N hN
    exact_mod_cast harmonicZeta_mono hN
  rw [← realZeta_two_eq]
  exact lt_of_lt_of_le hstep_r hle_lim

/-! ### 2. Boundary Potential Decay `T_r(N) → 0` and Convergence of `zetaApproxFin` -/

/-- As `N → ∞`, the rational telescoping potential `(telescopingPot r N : ℝ)` decays to `0`
for every `r ≥ 1`. -/
theorem tendsto_telescopingPot_zero {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun N : ℕ => ((telescopingPot r N : ℚ) : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  refine ⟨M + r, fun N hN => ?_⟩
  have hrN : r ≤ N := by omega
  have hpos_q : 0 < telescopingPot r N := telescopingPot_pos hr hrN
  have hpos_r : (0 : ℝ) < ((telescopingPot r N : ℚ) : ℝ) := by exact_mod_cast hpos_q
  let m : ℕ := N - r + 1
  have hm_ge1 : 1 ≤ m := by dsimp only [m]; omega
  have hpow_q : telescopingPot r N ≤ 1 / (2 * (r : ℚ) * ((m : ℚ) ^ (2 * r))) :=
    telescopingPot_le_pow_bound hr hrN
  have hpow_r : ((telescopingPot r N : ℚ) : ℝ) ≤
      1 / (2 * (r : ℝ) * ((m : ℝ) ^ (2 * r))) := by
    have h1 : ((telescopingPot r N : ℚ) : ℝ) ≤
        ((1 / (2 * (r : ℚ) * ((m : ℚ) ^ (2 * r))) : ℚ) : ℝ) := by
      exact_mod_cast hpow_q
    push_cast at h1
    exact h1
  have hm_ge1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith [hm_ge1_r]
  have hexp_ge1 : 1 ≤ 2 * r := by omega
  have hden_ge : (m : ℝ) ≤ 2 * (r : ℝ) * ((m : ℝ) ^ (2 * r)) := by
    have hp_ge : ((m : ℝ) ^ 1) ≤ ((m : ℝ) ^ (2 * r)) :=
      pow_le_pow_right₀ hm_ge1_r hexp_ge1
    rw [pow_one] at hp_ge
    have h2r : (2 : ℝ) ≤ 2 * (r : ℝ) := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    nlinarith [hp_ge, h2r, hm_pos]
  have hinv_le : 1 / (2 * (r : ℝ) * ((m : ℝ) ^ (2 * r))) ≤ 1 / (m : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hm_pos, one_mul, one_mul]
    exact hden_ge
  have hM_lt : 1 / ε < (m : ℝ) := by
    have hMm : M < m := by dsimp only [m]; omega
    have hMm_r : (M : ℝ) < (m : ℝ) := by exact_mod_cast hMm
    linarith [hM, hMm_r]
  have hlt_eps : 1 / (m : ℝ) < ε := by
    have h1 : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hM_lt
    rw [div_lt_iff₀ hm_pos, mul_comm]
    exact h1
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos_r]
  linarith [hpow_r, hinv_le, hlt_eps]

/-- Finite weighted sums of `telescopingPot s N` over `s ∈ [a, b)` (`a ≥ 1`) converge to `0`. -/
theorem tendsto_intervalSum_telescopingPot_zero {a b : ℕ} (ha : 1 ≤ a) (c : ℕ → ℚ) :
    Tendsto
      (fun N : ℕ => ((intervalSum (fun s => c s * telescopingPot s N) a b : ℚ) : ℝ))
      atTop (nhds 0) := by
  have hrewrite :
      (fun N : ℕ => ((intervalSum (fun s => c s * telescopingPot s N) a b : ℚ) : ℝ)) =
        (fun N : ℕ => (Finset.range (b - a)).sum
          (fun j => (c (a + j) : ℝ) * ((telescopingPot (a + j) N : ℚ) : ℝ))) := by
    funext N
    unfold intervalSum
    push_cast
    rfl
  rw [hrewrite]
  apply tendsto_range_sum_zero (b - a)
  intro j _
  exact tendsto_const_mul_zero (c (a + j) : ℝ)
    (tendsto_telescopingPot_zero (r := a + j) (by omega))

theorem tendsto_zetaApprox3Fin (B m : ℕ) :
    Tendsto (fun N : ℕ => ((zetaApprox3Fin B N m : ℚ) : ℝ))
      atTop (nhds ((zetaApprox3 B m : ℚ) : ℝ)) := by
  have hrel : (fun N : ℕ => ((zetaApprox3Fin B N m : ℚ) : ℝ)) =
      (fun N : ℕ => ((zetaApprox3 B m : ℚ) : ℝ) -
        ((intervalSum (fun r => coeff3 r * telescopingPot r N) 1 (m + 1) : ℚ) : ℝ)) := by
    funext N
    have hq := zetaApprox3_sub_fin B N m
    have hr : ((zetaApprox3 B m - zetaApprox3Fin B N m : ℚ) : ℝ) =
        ((intervalSum (fun r => coeff3 r * telescopingPot r N) 1 (m + 1) : ℚ) : ℝ) := by
      exact_mod_cast hq
    push_cast at hr
    linarith [hr]
  rw [hrel]
  simpa using tendsto_const_nhds.sub
    (tendsto_intervalSum_telescopingPot_zero (Nat.le_refl 1) coeff3)

theorem tendsto_zetaApprox5Fin (B m : ℕ) :
    Tendsto (fun N : ℕ => ((zetaApprox5Fin B N m : ℚ) : ℝ))
      atTop (nhds ((zetaApprox5 B m : ℚ) : ℝ)) := by
  have hrel : (fun N : ℕ => ((zetaApprox5Fin B N m : ℚ) : ℝ)) =
      (fun N : ℕ => ((zetaApprox5 B m : ℚ) : ℝ) -
        ((intervalSum (fun s => coeff5 s * telescopingPot s N) 2 (m + 1) : ℚ) : ℝ)) := by
    funext N
    have hq := zetaApprox5_sub_fin B N m
    have hr : ((zetaApprox5 B m - zetaApprox5Fin B N m : ℚ) : ℝ) =
        ((intervalSum (fun s => coeff5 s * telescopingPot s N) 2 (m + 1) : ℚ) : ℝ) := by
      exact_mod_cast hq
    push_cast at hr
    linarith [hr]
  rw [hrel]
  simpa using tendsto_const_nhds.sub
    (tendsto_intervalSum_telescopingPot_zero (by omega : 1 ≤ 2) coeff5)

/-! ### 3. Unconditional Bounds for Classical `ζ(3)` (Theorem 6.3(i)) -/

/-- **Strict Lower Dedekind Bound for `ζ(3)`**:
For `2k ≤ B`, `(zetaApprox3 B (2k) : ℝ) < realZeta 3`. -/
theorem zetaApprox3_even_lt_realZeta {B k : ℕ} (hkB : 2 * k ≤ B) :
    ((zetaApprox3 B (2 * k) : ℚ) : ℝ) < realZeta 3 := by
  have hdiff_lim :
      Tendsto (fun N : ℕ => ((harmonicZeta 3 N : ℚ) : ℝ) -
          ((zetaApprox3Fin B N (2 * k) : ℚ) : ℝ))
        atTop (nhds (realZeta 3 - ((zetaApprox3 B (2 * k) : ℚ) : ℝ))) :=
    (tendsto_harmonicZeta (by omega : 2 ≤ 3)).sub (tendsto_zetaApprox3Fin B (2 * k))
  have hgap_ge : ((absRemKernel3 (2 * k) (B + 1) : ℚ) : ℝ) ≤
      realZeta 3 - ((zetaApprox3 B (2 * k) : ℚ) : ℝ) := by
    refine const_le_of_tendsto hdiff_lim ?_
    filter_upwards [Filter.eventually_gt_atTop B] with N hN
    have hq := zeta3_fin_lower_gap hkB hN
    have hr : ((absRemKernel3 (2 * k) (B + 1) : ℚ) : ℝ) ≤
        ((harmonicZeta 3 N - zetaApprox3Fin B N (2 * k) : ℚ) : ℝ) := by
      exact_mod_cast hq
    push_cast at hr
    exact hr
  have hpos : (0 : ℝ) < ((absRemKernel3 (2 * k) (B + 1) : ℚ) : ℝ) := by
    exact_mod_cast absRemKernel3_pos (m := 2 * k) (n := B + 1) (by omega)
  linarith [hgap_ge, hpos]

/-- **Strict Upper Dedekind Bound for `ζ(3)`**:
For `2k + 1 ≤ B`, `realZeta 3 < (zetaApprox3 B (2k + 1) : ℝ)`. -/
theorem realZeta_lt_zetaApprox3_odd {B k : ℕ} (hkB : 2 * k + 1 ≤ B) :
    realZeta 3 < ((zetaApprox3 B (2 * k + 1) : ℚ) : ℝ) := by
  have hdiff_lim :
      Tendsto (fun N : ℕ => ((zetaApprox3Fin B N (2 * k + 1) : ℚ) : ℝ) -
          ((harmonicZeta 3 N : ℚ) : ℝ))
        atTop (nhds (((zetaApprox3 B (2 * k + 1) : ℚ) : ℝ) - realZeta 3)) :=
    (tendsto_zetaApprox3Fin B (2 * k + 1)).sub (tendsto_harmonicZeta (by omega : 2 ≤ 3))
  have hgap_ge : ((absRemKernel3 (2 * k + 1) (B + 1) : ℚ) : ℝ) ≤
      ((zetaApprox3 B (2 * k + 1) : ℚ) : ℝ) - realZeta 3 := by
    refine const_le_of_tendsto hdiff_lim ?_
    filter_upwards [Filter.eventually_gt_atTop B] with N hN
    have hq := zeta3_fin_upper_gap hkB hN
    have hr : ((absRemKernel3 (2 * k + 1) (B + 1) : ℚ) : ℝ) ≤
        ((zetaApprox3Fin B N (2 * k + 1) - harmonicZeta 3 N : ℚ) : ℝ) := by
      exact_mod_cast hq
    push_cast at hr
    exact hr
  have hpos : (0 : ℝ) < ((absRemKernel3 (2 * k + 1) (B + 1) : ℚ) : ℝ) := by
    exact_mod_cast absRemKernel3_pos (m := 2 * k + 1) (n := B + 1) (by omega)
  linarith [hgap_ge, hpos]

/-- Sharpened finite-`N` rational bound for `ζ(3)` keeping factor `(B + 1)²` in the denominator
so that passing to `N → ∞` preserves strict `<` against `2 * B³ * choose(2B, B)`. -/
theorem abs_harmonicZeta_three_sub_fin_sharp {B N : ℕ} (hB : 1 ≤ B) (hBN : B ≤ N) :
    |harmonicZeta 3 N - zetaApprox3Fin B N B| ≤
      1 / (2 * (B : ℚ) * (((B + 1 : ℕ) : ℚ) ^ 2) * ((Nat.choose (2 * B) B : ℕ) : ℚ)) := by
  rw [harmonicZeta_three_sub_fin (Nat.le_refl B) hBN]
  have hpull : intervalSum (remKernel3 B) (B + 1) (N + 1) =
      ((-1 : ℚ) ^ B) * intervalSum (absRemKernel3 B) (B + 1) (N + 1) := by
    unfold remKernel3
    exact intervalSum_mul_const (B + 1) (N + 1) ((-1 : ℚ) ^ B) (absRemKernel3 B)
  have hsum_nonneg : 0 ≤ intervalSum (absRemKernel3 B) (B + 1) (N + 1) :=
    intervalSum_nonneg fun n hn _ => le_of_lt (absRemKernel3_pos (by omega))
  rw [hpull, abs_neg_one_pow_mul_of_nonneg B hsum_nonneg]
  let C : ℚ := (((Nat.factorial B : ℕ) : ℚ) ^ 2) / (((B + 1 : ℕ) : ℚ) ^ 2)
  have hle_sum :
      intervalSum (absRemKernel3 B) (B + 1) (N + 1) ≤
        intervalSum (fun n => C * (1 / ((n : ℚ) * centralFactProd B n))) (B + 1) (N + 1) := by
    apply intervalSum_le_intervalSum
    intro n hn _
    unfold absRemKernel3
    dsimp only [C]
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
    have hB1_pos : (0 : ℚ) < ((B + 1 : ℕ) : ℚ) := by positivity
    have hB1_le_n : ((B + 1 : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hf_nonneg : (0 : ℚ) ≤ ((Nat.factorial B : ℕ) : ℚ) ^ 2 := sq_nonneg _
    have hp_pos : 0 < centralFactProd B n := centralFactProd_pos (by omega)
    rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq_le : (((B + 1 : ℕ) : ℚ) ^ 2) ≤ (n : ℚ) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hB1_pos) hB1_le_n 2
    have hmul_le : (((B + 1 : ℕ) : ℚ) ^ 2) * ((n : ℚ) * centralFactProd B n) ≤
        (n : ℚ) ^ 3 * centralFactProd B n := by
      calc
        (((B + 1 : ℕ) : ℚ) ^ 2) * ((n : ℚ) * centralFactProd B n)
          ≤ (n : ℚ) ^ 2 * ((n : ℚ) * centralFactProd B n) :=
          mul_le_mul_of_nonneg_right hsq_le (le_of_lt (mul_pos hn_pos hp_pos))
        _ = (n : ℚ) ^ 3 * centralFactProd B n := by ring
    exact mul_le_mul_of_nonneg_left hmul_le hf_nonneg
  rw [intervalSum_mul_const, intervalSum_inv_centralFactProd hB (Nat.le_refl B) hBN] at hle_sum
  have htN_pos : 0 < telescopingPot B N := telescopingPot_pos hB hBN
  have hC_nonneg : 0 ≤ C := by dsimp only [C]; positivity
  have hdrop : C * (telescopingPot B B - telescopingPot B N) ≤ C * telescopingPot B B :=
    mul_le_mul_of_nonneg_left (by linarith [htN_pos]) hC_nonneg
  have hdiag : C * telescopingPot B B =
      1 / (2 * (B : ℚ) * (((B + 1 : ℕ) : ℚ) ^ 2) * ((Nat.choose (2 * B) B : ℕ) : ℚ)) := by
    dsimp only [C]
    calc
      (((Nat.factorial B : ℕ) : ℚ) ^ 2) / (((B + 1 : ℕ) : ℚ) ^ 2) * telescopingPot B B
        = ((((Nat.factorial B : ℕ) : ℚ) ^ 2) * telescopingPot B B) /
            (((B + 1 : ℕ) : ℚ) ^ 2) := div_mul_eq_mul_div _ _ _
      _ = (1 / (2 * (B : ℚ) * ((Nat.choose (2 * B) B : ℕ) : ℚ))) /
            (((B + 1 : ℕ) : ℚ) ^ 2) := by
          rw [factorial_sq_mul_telescopingPot_self hB]
      _ = 1 / (2 * (B : ℚ) * (((B + 1 : ℕ) : ℚ) ^ 2) * ((Nat.choose (2 * B) B : ℕ) : ℚ)) := by
          rw [div_div]
          congr 1
          ring
  linarith [hle_sum, hdrop, hdiag]

/-- **Theorem 6.3(i) (Full Unconditional Bridge for `ζ(3)`)**:
For every budget `B ≥ 1` and `2k + 1 ≤ B`, `zetaApprox3` strictly brackets `realZeta 3` and
achieves strict diagonal exponential error `< 1 / (2 * B³ * choose(2B, B))`. -/
theorem realZeta_three_bounds {B k : ℕ} (hkB : 2 * k + 1 ≤ B) :
    ((zetaApprox3 B (2 * k) : ℚ) : ℝ) < realZeta 3 ∧
    realZeta 3 < ((zetaApprox3 B (2 * k + 1) : ℚ) : ℝ) ∧
    |realZeta 3 - ((zetaApprox3 B B : ℚ) : ℝ)| <
      1 / (2 * ((B : ℝ) ^ 3) * ((Nat.choose (2 * B) B : ℕ) : ℝ)) := by
  have hB : 1 ≤ B := by omega
  refine ⟨zetaApprox3_even_lt_realZeta (by omega),
          realZeta_lt_zetaApprox3_odd hkB, ?_⟩
  have habs_lim :
      Tendsto (fun N : ℕ => |((harmonicZeta 3 N : ℚ) : ℝ) -
          ((zetaApprox3Fin B N B : ℚ) : ℝ)|)
        atTop (nhds |realZeta 3 - ((zetaApprox3 B B : ℚ) : ℝ)|) :=
    ((tendsto_harmonicZeta (by omega : 2 ≤ 3)).sub (tendsto_zetaApprox3Fin B B)).abs
  have hsharp_le :
      |realZeta 3 - ((zetaApprox3 B B : ℚ) : ℝ)| ≤
        1 / (2 * (B : ℝ) * (((B : ℝ) + 1) ^ 2) * ((Nat.choose (2 * B) B : ℕ) : ℝ)) := by
    refine le_of_tendsto habs_lim ?_
    filter_upwards [Filter.eventually_ge_atTop B] with N hN
    have hq := abs_harmonicZeta_three_sub_fin_sharp hB hN
    have hr : |((harmonicZeta 3 N - zetaApprox3Fin B N B : ℚ) : ℝ)| ≤
        ((1 / (2 * (B : ℚ) * (((B + 1 : ℕ) : ℚ) ^ 2) *
          ((Nat.choose (2 * B) B : ℕ) : ℚ)) : ℚ) : ℝ) := by
      exact_mod_cast hq
    push_cast at hr
    exact hr
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hc_pos : (0 : ℝ) < ((Nat.choose (2 * B) B : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hB_lt_B1 : (B : ℝ) ^ 2 < ((B : ℝ) + 1) ^ 2 := by nlinarith [hB_pos]
  have hstrict :
      1 / (2 * (B : ℝ) * (((B : ℝ) + 1) ^ 2) * ((Nat.choose (2 * B) B : ℕ) : ℝ)) <
        1 / (2 * ((B : ℝ) ^ 3) * ((Nat.choose (2 * B) B : ℕ) : ℝ)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
    have hfac : (0 : ℝ) < 2 * (B : ℝ) * ((Nat.choose (2 * B) B : ℕ) : ℝ) := by positivity
    have hmul := mul_lt_mul_of_pos_left hB_lt_B1 hfac
    have hid1 : 2 * (B : ℝ) * ((Nat.choose (2 * B) B : ℕ) : ℝ) * ((B : ℝ) ^ 2) =
        2 * ((B : ℝ) ^ 3) * ((Nat.choose (2 * B) B : ℕ) : ℝ) := by ring
    have hid2 : 2 * (B : ℝ) * ((Nat.choose (2 * B) B : ℕ) : ℝ) * (((B : ℝ) + 1) ^ 2) =
        2 * (B : ℝ) * (((B : ℝ) + 1) ^ 2) * ((Nat.choose (2 * B) B : ℕ) : ℝ) := by ring
    linarith [hmul, hid1, hid2]
  exact lt_of_le_of_lt hsharp_le hstrict

/-! ### 4. Unconditional Bounds for Classical `ζ(5)` (Theorem 6.3(ii)) -/

/-- **Strict Lower Dedekind Bound for `ζ(5)`**:
For `2k + 1 ≤ B`, `(zetaApprox5 B (2k + 1) : ℝ) < realZeta 5`. -/
theorem zetaApprox5_odd_lt_realZeta {B k : ℕ} (hkB : 2 * k + 1 ≤ B) :
    ((zetaApprox5 B (2 * k + 1) : ℚ) : ℝ) < realZeta 5 := by
  have hdiff_lim :
      Tendsto (fun N : ℕ => ((harmonicZeta 5 N : ℚ) : ℝ) -
          ((zetaApprox5Fin B N (2 * k + 1) : ℚ) : ℝ))
        atTop (nhds (realZeta 5 - ((zetaApprox5 B (2 * k + 1) : ℚ) : ℝ))) :=
    (tendsto_harmonicZeta (by omega : 2 ≤ 5)).sub (tendsto_zetaApprox5Fin B (2 * k + 1))
  have hgap_ge : ((absRemKernel5 (2 * k + 1) (B + 1) : ℚ) : ℝ) ≤
      realZeta 5 - ((zetaApprox5 B (2 * k + 1) : ℚ) : ℝ) := by
    refine const_le_of_tendsto hdiff_lim ?_
    filter_upwards [Filter.eventually_gt_atTop B] with N hN
    have hq := zeta5_fin_lower_gap hkB hN
    have hr : ((absRemKernel5 (2 * k + 1) (B + 1) : ℚ) : ℝ) ≤
        ((harmonicZeta 5 N - zetaApprox5Fin B N (2 * k + 1) : ℚ) : ℝ) := by
      exact_mod_cast hq
    push_cast at hr
    exact hr
  have hpos : (0 : ℝ) < ((absRemKernel5 (2 * k + 1) (B + 1) : ℚ) : ℝ) := by
    exact_mod_cast absRemKernel5_pos (m := 2 * k + 1) (n := B + 1) (by omega) (by omega)
  linarith [hgap_ge, hpos]

/-- **Strict Upper Dedekind Bound for `ζ(5)`**:
For `1 ≤ k` and `2k ≤ B`, `realZeta 5 < (zetaApprox5 B (2k) : ℝ)`. -/
theorem realZeta_lt_zetaApprox5_even {B k : ℕ} (hk : 1 ≤ k) (hkB : 2 * k ≤ B) :
    realZeta 5 < ((zetaApprox5 B (2 * k) : ℚ) : ℝ) := by
  have hdiff_lim :
      Tendsto (fun N : ℕ => ((zetaApprox5Fin B N (2 * k) : ℚ) : ℝ) -
          ((harmonicZeta 5 N : ℚ) : ℝ))
        atTop (nhds (((zetaApprox5 B (2 * k) : ℚ) : ℝ) - realZeta 5)) :=
    (tendsto_zetaApprox5Fin B (2 * k)).sub (tendsto_harmonicZeta (by omega : 2 ≤ 5))
  have hgap_ge : ((absRemKernel5 (2 * k) (B + 1) : ℚ) : ℝ) ≤
      ((zetaApprox5 B (2 * k) : ℚ) : ℝ) - realZeta 5 := by
    refine const_le_of_tendsto hdiff_lim ?_
    filter_upwards [Filter.eventually_gt_atTop B] with N hN
    have hq := zeta5_fin_upper_gap hk hkB hN
    have hr : ((absRemKernel5 (2 * k) (B + 1) : ℚ) : ℝ) ≤
        ((zetaApprox5Fin B N (2 * k) - harmonicZeta 5 N : ℚ) : ℝ) := by
      exact_mod_cast hq
    push_cast at hr
    exact hr
  have hpos : (0 : ℝ) < ((absRemKernel5 (2 * k) (B + 1) : ℚ) : ℝ) := by
    exact_mod_cast absRemKernel5_pos (m := 2 * k) (n := B + 1) (by omega) (by omega)
  linarith [hgap_ge, hpos]

/-- **Theorem 6.3(ii) (Full Unconditional Bridge for `ζ(5)`)**:
For every budget `B ≥ 3` and `k ≥ 1` with `2k + 1 ≤ B`, `zetaApprox5` strictly brackets
`realZeta 5` and achieves strict diagonal error `< π² / (12 * B³ * choose(2B, B))`. -/
theorem realZeta_five_bounds {B k : ℕ} (hk : 1 ≤ k) (hkB : 2 * k + 1 ≤ B) :
    ((zetaApprox5 B (2 * k + 1) : ℚ) : ℝ) < realZeta 5 ∧
    realZeta 5 < ((zetaApprox5 B (2 * k) : ℚ) : ℝ) ∧
    |realZeta 5 - ((zetaApprox5 B B : ℚ) : ℝ)| <
      Real.pi ^ 2 / (12 * ((B : ℝ) ^ 3) * ((Nat.choose (2 * B) B : ℕ) : ℝ)) := by
  have hB : 1 ≤ B := by omega
  refine ⟨zetaApprox5_odd_lt_realZeta hkB,
          realZeta_lt_zetaApprox5_even hk (by omega), ?_⟩
  have habs_lim :
      Tendsto (fun N : ℕ => |((harmonicZeta 5 N : ℚ) : ℝ) -
          ((zetaApprox5Fin B N B : ℚ) : ℝ)|)
        atTop (nhds |realZeta 5 - ((zetaApprox5 B B : ℚ) : ℝ)|) :=
    ((tendsto_harmonicZeta (by omega : 2 ≤ 5)).sub (tendsto_zetaApprox5Fin B B)).abs
  have hle_HB :
      |realZeta 5 - ((zetaApprox5 B B : ℚ) : ℝ)| ≤
        ((harmonicZeta 2 B : ℚ) : ℝ) /
          (2 * ((B : ℝ) ^ 3) * ((Nat.choose (2 * B) B : ℕ) : ℝ)) := by
    refine le_of_tendsto habs_lim ?_
    filter_upwards [Filter.eventually_gt_atTop B] with N hN
    have hq := le_of_lt (abs_harmonicZeta_five_sub_fin_lt hB hN)
    have hr : |((harmonicZeta 5 N - zetaApprox5Fin B N B : ℚ) : ℝ)| ≤
        ((harmonicZeta 2 B /
          (2 * ((B : ℚ) ^ 3) * ((Nat.choose (2 * B) B : ℕ) : ℚ)) : ℚ) : ℝ) := by
      exact_mod_cast hq
    push_cast at hr
    exact hr
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hc_pos : (0 : ℝ) < ((Nat.choose (2 * B) B : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hden_pos : (0 : ℝ) < 2 * ((B : ℝ) ^ 3) * ((Nat.choose (2 * B) B : ℕ) : ℝ) := by
    positivity
  have hHB_lt := cast_harmonicZeta_two_lt_pi_sq_div_six B
  have hdiv_lt :
      ((harmonicZeta 2 B : ℚ) : ℝ) /
          (2 * ((B : ℝ) ^ 3) * ((Nat.choose (2 * B) B : ℕ) : ℝ)) <
        (Real.pi ^ 2 / 6) /
          (2 * ((B : ℝ) ^ 3) * ((Nat.choose (2 * B) B : ℕ) : ℝ)) :=
    div_lt_div_of_pos_right hHB_lt hden_pos
  have hpi_eq :
      (Real.pi ^ 2 / 6) / (2 * ((B : ℝ) ^ 3) * ((Nat.choose (2 * B) B : ℕ) : ℝ)) =
        Real.pi ^ 2 / (12 * ((B : ℝ) ^ 3) * ((Nat.choose (2 * B) B : ℕ) : ℝ)) := by
    rw [div_div]
    congr 1
    ring
  linarith [hle_HB, hdiv_lt, hpi_eq]

end Bridge

end ConstructiveContinuum
