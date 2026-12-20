/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Valuation.JustIntonationOctave
public import ConstructiveContinuum.Valuation.ChebyshevPole
public import ConstructiveContinuum.Horizon.CatalanSpinorWavefront
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Prime Poles, Complete-Beta Exit Unwinding, and Just-Octave Confluence

File path: `ConstructiveContinuum/Horizon/PrimePoleUnwinding.lean`

This module unifies `JustIntonationOctave`, `ChebyshevPole`, and `CatalanSpinorWavefront`
strictly within computable integer and rational arithmetic (zero `Real`, zero `Float`,
zero `noncomputable`):

1. **Discrete Complete-Beta Partial Fractions & Boundary Cut Fluxes**:
   Proves `∑_{k=0}^d (-1)^k C(d, k) / (a + k) = d! / (a (a + 1) ⋯ (a + d))` for `a > 0`,
   deriving closed boundary formulas `E_{2N}(W_+) = 0`, `E_{2N-1}(W_+) = 2 / (N - 1)`, and
   `E_{2N}(W_step) = E_{N+1}(W_step) = 1 / C(N, 2)` for all `N ≥ 2`.
2. **Exit Two-Beat Complete-Beta Unwinding & Dual-Slot Stealth**:
   * At odd prime birth `2N - 1 = p`, proves `ν_p(W_+) = 2 / (N - 1)`;
   * For every odd prime `p ≥ 5`, proves at **both** exit beats `N = p - 1` and `N = p` that
     `ν_p(W_step) = 1 / C(N, 2)` with zero integer winding (`w_true = 0`);
   * At exit `N = p` (`p ≠ 2`), proves **dual-register stealth** of `W_+`:
     `ν_p(W_+) = 0` and `¬ (p ∣ P(W_+).den)`.
3. **Odd Prime-Power Creation Pole & Unconditional Non-Zero Certificate (`2N - 1 = p^k`)**:
   Whenever `2N - 1 = p^k` (`p ≠ 2`, `k ≥ 1`), proves `HasExactPole p k P(W_step)`
   (`p^k ∣ P.den ∧ ¬ (p^(k+1) ∣ P.den)`), `¬ (p^k ∣ ν_q.den)` (specializing at `k = 1` to
   `¬ (p ∣ ν_q.den)`), and `P(W_step) - (u / v) A(W_step) ≠ 0` whenever `¬ (p^k ∣ v)`
   (in particular for all `1 ≤ v < p^k`).
4. **Confluence with Just-Intonation Basis `ℬ_oct` & Dyadic Carry Drift (`Δ₂^{oct}`)**:
   Proves 100% zero odd-prime crosstalk `justOctaveExp = primeExp` (`p ≥ 3`), lossless `p = 2`
   reconstruction, `lcmUpto` denominator lock, and the exact pure-octave carry identity
   `Δ₂^{oct}(W, m) = E_{2^{m+1}}(W) - ∑_{n=2^m+1}^{2^{m+1}-1} carry_m(n) E_n(W)`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Horizon

open Valuation

/-! ### 1. Discrete Complete-Beta Identity & Closed Boundary Cut Fluxes -/

private theorem sum_range_zero_head (g : ℕ → ℚ) (n : ℕ) :
    (Finset.range (n + 1)).sum g = g 0 + (Finset.range n).sum (fun j => g (j + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

private theorem sum_range_rev_rat (f : ℕ → ℚ) (m : ℕ) :
    (Finset.range m).sum (fun j => f (m - 1 - j)) = (Finset.range m).sum f := by
  induction m with
  | zero => simp
  | succ d ih =>
    rw [sum_range_zero_head, Finset.sum_range_succ]
    have h0 : d + 1 - 1 - 0 = d := by omega
    have hbody : (Finset.range d).sum (fun j => f (d + 1 - 1 - (j + 1))) =
        (Finset.range d).sum (fun j => f (d - 1 - j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      omega
    rw [h0, hbody, ih, add_comm]

/-- Rising factorial product `∏_{i=0}^{m-1} (a + i) = a (a + 1) ⋯ (a + m - 1)` over `ℚ`. -/
def pochhammerQ (a : ℚ) (m : ℕ) : ℚ :=
  (Finset.range m).prod fun i => a + (i : ℚ)

@[simp]
theorem pochhammerQ_zero (a : ℚ) : pochhammerQ a 0 = 1 := by
  simp [pochhammerQ]

theorem pochhammerQ_one (a : ℚ) : pochhammerQ a 1 = a := by
  unfold pochhammerQ
  rw [Finset.prod_range_succ, Finset.prod_range_zero]
  simp

theorem pochhammerQ_succ_right (a : ℚ) (m : ℕ) :
    pochhammerQ a (m + 1) = pochhammerQ a m * (a + (m : ℚ)) := by
  unfold pochhammerQ
  exact Finset.prod_range_succ _ m

theorem pochhammerQ_succ_left (a : ℚ) (m : ℕ) :
    pochhammerQ a (m + 1) = a * pochhammerQ (a + 1) m := by
  induction m with
  | zero =>
    rw [pochhammerQ_one, pochhammerQ_zero, mul_one]
  | succ k ih =>
    rw [pochhammerQ_succ_right a (k + 1), ih, pochhammerQ_succ_right (a + 1) k]
    push_cast
    ring

theorem pochhammerQ_pos {a : ℚ} (ha : 0 < a) (m : ℕ) : 0 < pochhammerQ a m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pochhammerQ_succ_right]
    have hk_nn : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    exact mul_pos ih (by linarith)

theorem pochhammerQ_ne_zero {a : ℚ} (ha : 0 < a) (m : ℕ) : pochhammerQ a m ≠ 0 :=
  ne_of_gt (pochhammerQ_pos ha m)

theorem pochhammerQ_one_eq_factorial (d : ℕ) :
    pochhammerQ 1 (d + 1) = ((Nat.factorial (d + 1) : ℕ) : ℚ) := by
  induction d with
  | zero =>
    rw [pochhammerQ_one]
    norm_num
  | succ k ih =>
    rw [pochhammerQ_succ_right, ih, Nat.factorial_succ (k + 1)]
    push_cast
    ring

theorem pochhammerQ_two_eq_factorial (d : ℕ) :
    pochhammerQ 2 (d + 1) =
      ((d + 2 : ℕ) : ℚ) * ((d + 1 : ℕ) : ℚ) * ((Nat.factorial d : ℕ) : ℚ) := by
  have h1 := pochhammerQ_succ_left 1 (d + 1)
  norm_num at h1
  rw [← h1, pochhammerQ_one_eq_factorial (d + 1),
      Nat.factorial_succ (d + 1), Nat.factorial_succ d]
  push_cast
  ring

/-- Alternating reciprocal binomial sum `B_d(a) = ∑_{k=0}^d (-1)^k C(d, k) / (a + k)`. -/
def betaAltSum (d : ℕ) (a : ℚ) : ℚ :=
  (Finset.range (d + 1)).sum fun k =>
    ((-1 : ℚ) ^ k) * (Nat.choose d k : ℚ) / (a + (k : ℚ))

theorem betaAltSum_succ (m : ℕ) (a : ℚ) :
    betaAltSum (m + 1) a = betaAltSum m a - betaAltSum m (a + 1) := by
  unfold betaAltSum
  rw [sum_range_zero_head _ (m + 1)]
  have hterm :
      (Finset.range (m + 1)).sum
          (fun j =>
            ((-1 : ℚ) ^ (j + 1)) * (Nat.choose (m + 1) (j + 1) : ℚ) /
              (a + ((j + 1 : ℕ) : ℚ))) =
        (Finset.range (m + 1)).sum
            (fun j =>
              ((-1 : ℚ) ^ (j + 1)) * (Nat.choose m (j + 1) : ℚ) /
                (a + ((j + 1 : ℕ) : ℚ))) -
          (Finset.range (m + 1)).sum
            (fun j =>
              ((-1 : ℚ) ^ j) * (Nat.choose m j : ℚ) / ((a + 1) + (j : ℚ))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc : Nat.choose (m + 1) (j + 1) = Nat.choose m j + Nat.choose m (j + 1) :=
      Nat.choose_succ_succ m j
    have hden : (a + 1) + (j : ℚ) = a + ((j + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [hc, hden, pow_succ]
    push_cast
    ring
  have hhead :
      ((-1 : ℚ) ^ 0) * (Nat.choose (m + 1) 0 : ℚ) / (a + ((0 : ℕ) : ℚ)) +
          (Finset.range (m + 1)).sum
            (fun j =>
              ((-1 : ℚ) ^ (j + 1)) * (Nat.choose m (j + 1) : ℚ) /
                (a + ((j + 1 : ℕ) : ℚ))) =
        (Finset.range (m + 1)).sum
          (fun k => ((-1 : ℚ) ^ k) * (Nat.choose m k : ℚ) / (a + (k : ℚ))) := by
    rw [Finset.sum_range_succ
      (fun j => ((-1 : ℚ) ^ (j + 1)) * (Nat.choose m (j + 1) : ℚ) / (a + ((j + 1 : ℕ) : ℚ))) m]
    have hlast0 : Nat.choose m (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hlast0]
    simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]
    rw [sum_range_zero_head
      (fun k => ((-1 : ℚ) ^ k) * (Nat.choose m k : ℚ) / (a + (k : ℚ))) m]
    simp
  linarith [hterm, hhead]

/-- **Discrete Complete-Beta Partial-Fraction Identity**:
For every `d : ℕ` and `a > 0` in `ℚ`,
`∑_{k=0}^d (-1)^k C(d, k) / (a + k) = d! / (a (a + 1) ⋯ (a + d))`. -/
theorem complete_beta_partial_frac :
    (d : ℕ) → {a : ℚ} → (ha : 0 < a) →
    betaAltSum d a = ((Nat.factorial d : ℕ) : ℚ) / pochhammerQ a (d + 1)
  | 0, a, _ => by
    unfold betaAltSum
    rw [Finset.sum_range_one, pochhammerQ_one]
    simp
  | m + 1, a, ha => by
    rw [betaAltSum_succ m a,
        complete_beta_partial_frac m ha,
        complete_beta_partial_frac m (by linarith : 0 < a + 1)]
    let P1 := pochhammerQ a (m + 1)
    let P2 := pochhammerQ (a + 1) (m + 1)
    have hP1 : P1 ≠ 0 := pochhammerQ_ne_zero ha (m + 1)
    have hP2 : P2 ≠ 0 := pochhammerQ_ne_zero (by linarith) (m + 1)
    have ham0 : a + ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hr_right : pochhammerQ a (m + 2) = P1 * (a + ((m + 1 : ℕ) : ℚ)) :=
      pochhammerQ_succ_right a (m + 1)
    have hrel : a * P2 = P1 * (a + ((m + 1 : ℕ) : ℚ)) := by
      rw [← pochhammerQ_succ_left a (m + 1), hr_right]
    rw [hr_right, div_sub_div _ _ hP1 hP2,
        div_eq_div_iff (mul_ne_zero hP1 hP2) (mul_ne_zero hP1 ham0)]
    calc
      (((Nat.factorial m : ℕ) : ℚ) * P2 - P1 * ((Nat.factorial m : ℕ) : ℚ)) *
          (P1 * (a + ((m + 1 : ℕ) : ℚ))) =
        ((Nat.factorial m : ℕ) : ℚ) * P1 *
          (P2 * (a + ((m + 1 : ℕ) : ℚ)) - (P1 * (a + ((m + 1 : ℕ) : ℚ)))) := by ring
      _ = ((Nat.factorial m : ℕ) : ℚ) * P1 *
          (P2 * (a + ((m + 1 : ℕ) : ℚ)) - a * P2) := by rw [← hrel]
      _ = ((Nat.factorial (m + 1) : ℕ) : ℚ) * (P1 * P2) := by
        rw [Nat.factorial_succ]
        push_cast
        ring

private theorem two_mul_choose_two : (N : ℕ) → 2 * Nat.choose N 2 = N * (N - 1)
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    have hpas : Nat.choose (k + 2) 2 = Nat.choose (k + 1) 1 + Nat.choose (k + 1) 2 :=
      Nat.choose_succ_succ (k + 1) 1
    have ih := two_mul_choose_two (k + 1)
    have hsub1 : (k + 1) - 1 = k := by omega
    have hsub2 : (k + 2) - 1 = k + 1 := by omega
    rw [hsub1] at ih
    rw [hpas, Nat.choose_one_right, hsub2, mul_add, ih]
    ring

private theorem binomWaveU_twoN {N : ℕ} (hN : 1 ≤ N) : binomWaveU N (2 * N) = 0 := by
  unfold binomWaveU binomWave
  exact ite_eq_right (by omega)

private theorem binomWaveV_twoN {N : ℕ} (hN : 1 ≤ N) : binomWaveV N (2 * N) = 0 := by
  unfold binomWaveV binomWave
  exact ite_eq_right (by omega)

private theorem binomWaveV_twoN_sub_one {N : ℕ} (hN : 2 ≤ N) :
    binomWaveV N (2 * N - 1) = 0 := by
  unfold binomWaveV binomWave
  exact ite_eq_right (by omega)

private theorem binomWaveU_twoN_sub_one {N : ℕ} (hN : 1 ≤ N) :
    binomWaveU N (2 * N - 1) = (-1 : ℤ) ^ (N - 1) := by
  unfold binomWaveU binomWave
  rw [ite_eq_left (by omega)]
  have hsub : 2 * N - 1 - N = N - 1 := by omega
  rw [hsub, Nat.choose_self, Nat.cast_one, mul_one]

private theorem binomWaveV_at_N_add {N j : ℕ} (_hN : 2 ≤ N) (hj : j ≤ N - 2) :
    binomWaveV N (N + j) = ((-1 : ℤ) ^ j) * (Nat.choose (N - 2) j : ℤ) := by
  unfold binomWaveV binomWave
  rw [ite_eq_left (by omega)]
  have hsub : N + j - N = j := by omega
  rw [hsub]

private theorem intervalSum_edge_beta {N s : ℕ} (hN : 2 ≤ N) (hs : 1 ≤ s) :
    intervalSum
        (fun w =>
          (-2 * ((((-1 : ℤ) ^ (N - 1)) * binomWaveV N w : ℤ) : ℚ)) /
            ((((2 * N - 2 + s) - w : ℕ) : ℚ)))
        N (2 * N - 1) =
      2 * betaAltSum (N - 2) (s : ℚ) := by
  let d := N - 2
  unfold intervalSum betaAltSum
  have hlen : 2 * N - 1 - N = d + 1 := by omega
  rw [hlen,
      ← sum_range_rev_rat
        (fun j =>
          (-2 * ((((-1 : ℤ) ^ (N - 1)) * binomWaveV N (N + j) : ℤ) : ℚ)) /
            ((((2 * N - 2 + s) - (N + j) : ℕ) : ℚ)))
        (d + 1),
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  let j := d - k
  have hj_idx : d + 1 - 1 - k = j := by omega
  have hj_le : j ≤ N - 2 := by omega
  have hden_nat : (2 * N - 2 + s) - (N + j) = s + k := by omega
  have hpow : ((-1 : ℚ) ^ (N - 1)) * ((-1 : ℚ) ^ j) = -((-1 : ℚ) ^ k) := by
    have hexp : N - 1 = j + k + 1 := by omega
    rw [hexp, pow_add, pow_add, pow_one]
    have hsq : ((-1 : ℚ) ^ j) * ((-1 : ℚ) ^ j) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      ((-1 : ℚ) ^ j * (-1 : ℚ) ^ k * (-1 : ℚ)) * (-1 : ℚ) ^ j =
          -((-1 : ℚ) ^ j * (-1 : ℚ) ^ j) * (-1 : ℚ) ^ k := by ring
      _ = -((-1 : ℚ) ^ k) := by rw [hsq]; ring
  rw [hj_idx, hden_nat, binomWaveV_at_N_add hN hj_le]
  have hsym : Nat.choose (N - 2) j = Nat.choose d k := by
    change Nat.choose d (d - k) = Nat.choose d k
    exact Nat.choose_symm hk_le
  rw [hsym]
  push_cast
  calc
    -2 * ((-1 : ℚ) ^ (N - 1) * ((-1 : ℚ) ^ j * (Nat.choose d k : ℚ))) /
        ((s : ℚ) + (k : ℚ)) =
      -2 * (((-1 : ℚ) ^ (N - 1) * (-1 : ℚ) ^ j) * (Nat.choose d k : ℚ)) /
        ((s : ℚ) + (k : ℚ)) := by ring
    _ = -2 * (-((-1 : ℚ) ^ k) * (Nat.choose d k : ℚ)) / ((s : ℚ) + (k : ℚ)) := by
      rw [hpow]
    _ = 2 * ((-1 : ℚ) ^ k * (Nat.choose d k : ℚ) / ((s : ℚ) + (k : ℚ))) := by ring

/-- Top-boundary cut flux of `W_+` vanishes identically: `E_{2N}(W_+) = 0` for `N ≥ 1`. -/
theorem cutFlux_commStateWPlus_twoN {N : ℕ} (hN : 1 ≤ N) :
    cutFlux (commStateWPlus N) N (2 * N) (2 * N) = 0 := by
  unfold cutFlux
  rw [ite_eq_left (by omega)]
  apply intervalSum_eq_zero
  intro w _ _
  rw [intervalSum_succ_right (b := 2 * N) (Nat.le_refl _), intervalSum_self, zero_add]
  have hw0 : commStateWPlus N (2 * N) w = 0 := by
    unfold commStateWPlus commKernel
    rw [binomWaveU_twoN hN, binomWaveV_twoN hN]
    ring
  rw [hw0]
  simp

/-- **Creation-Boundary Cut Flux of `W_+`**:
For every `N ≥ 2`, `E_{2N - 1}(W_+) = 2 / (N - 1)`. -/
theorem cutFlux_commStateWPlus_twoN_sub_one {N : ℕ} (hN : 2 ≤ N) :
    cutFlux (commStateWPlus N) N (2 * N) (2 * N - 1) = 2 / (((N - 1 : ℕ) : ℚ)) := by
  unfold cutFlux
  rw [ite_eq_left (by omega)]
  have hinner :
      intervalSum
          (fun w =>
            intervalSum
              (fun x => (-2 * (commStateWPlus N x w : ℚ)) / (((x - w : ℕ) : ℚ)))
              (2 * N - 1) (2 * N + 1))
          N (2 * N - 1) =
        intervalSum
          (fun w =>
            (-2 * ((((-1 : ℤ) ^ (N - 1)) * binomWaveV N w : ℤ) : ℚ)) /
              ((((2 * N - 2 + 1) - w : ℕ) : ℚ)))
          N (2 * N - 1) := by
    refine intervalSum_congr_local fun w _ _ => ?_
    rw [intervalSum_succ_right (b := 2 * N) (by omega),
        intervalSum_succ_left (by omega : 2 * N - 1 < 2 * N)]
    have h2N : 2 * N - 1 + 1 = 2 * N := by omega
    rw [h2N, intervalSum_self, add_zero]
    have hw_top : commStateWPlus N (2 * N) w = 0 := by
      unfold commStateWPlus commKernel
      rw [binomWaveU_twoN (by omega), binomWaveV_twoN (by omega)]
      ring
    have hw_sub : commStateWPlus N (2 * N - 1) w = ((-1 : ℤ) ^ (N - 1)) * binomWaveV N w := by
      unfold commStateWPlus commKernel
      rw [binomWaveU_twoN_sub_one (by omega), binomWaveV_twoN_sub_one hN]
      ring
    have hidx : 2 * N - 2 + 1 = 2 * N - 1 := by omega
    rw [hw_top, hw_sub, hidx]
    simp
  rw [hinner, intervalSum_edge_beta hN (Nat.le_refl 1)]
  have hbeta := complete_beta_partial_frac (N - 2) (a := (1 : ℚ)) one_pos
  have h1cast : ((1 : ℕ) : ℚ) = 1 := rfl
  rw [h1cast, hbeta, pochhammerQ_one_eq_factorial (N - 2)]
  have hsucc : N - 2 + 1 = N - 1 := by omega
  have hfac : Nat.factorial (N - 2 + 1) = (N - 1) * Nat.factorial (N - 2) := by
    rw [Nat.factorial_succ, hsucc]
  have hf0 : ((Nat.factorial (N - 2) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn10 : (((N - 1 : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hfac]
  push_cast
  field_simp [hf0, hn10]

/-- **Top-Boundary Complete-Beta Cut Flux of `W_step`**:
For every `N ≥ 2`, `E_{2N}(W_step) = 1 / C(N, 2)`. -/
theorem cutFlux_stepStateW_twoN {N : ℕ} (hN : 2 ≤ N) :
    cutFlux (stepStateW N) N (2 * N) (2 * N) = 1 / ((Nat.choose N 2 : ℕ) : ℚ) := by
  unfold cutFlux
  rw [ite_eq_left (by omega)]
  have hpeel_w :
      intervalSum
          (fun w =>
            intervalSum
              (fun x => (-2 * (stepStateW N x w : ℚ)) / (((x - w : ℕ) : ℚ)))
              (2 * N) (2 * N + 1))
          N (2 * N) =
        intervalSum
          (fun w =>
            (-2 * ((((-1 : ℤ) ^ (N - 1)) * binomWaveV N w : ℤ) : ℚ)) /
              ((((2 * N - 2 + 2) - w : ℕ) : ℚ)))
          N (2 * N - 1) := by
    have hhi : 2 * N = (2 * N - 1) + 1 := by omega
    conv_lhs => rw [hhi]
    rw [intervalSum_succ_right (b := 2 * N - 1) (by omega), ← hhi]
    have hlast0 :
        intervalSum
            (fun x => (-2 * (stepStateW N x (2 * N - 1) : ℚ)) / (((x - (2 * N - 1) : ℕ) : ℚ)))
            (2 * N) (2 * N + 1) = 0 := by
      rw [intervalSum_succ_right (b := 2 * N) (Nat.le_refl _), intervalSum_self, zero_add]
      have hst0 : stepStateW N (2 * N) (2 * N - 1) = 0 := by
        unfold stepStateW stepAntisym
        rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        have hsub : 2 * N - 1 = 2 * N - 1 := rfl
        have hb1 : bivectorWMinus N (2 * N - 1) (2 * N - 1) = 0 :=
          anticommKernel_diag _ _ _
        have hb2 : bivectorWMinus N (2 * N) (2 * N - 1 - 1) = 0 :=
          supportedOn_bivectorWMinus (by omega) (2 * N) (2 * N - 1 - 1)
            (Or.inr (Or.inl (by omega)))
        rw [hb1, hb2]
        omega
      rw [hst0]
      simp
    rw [hlast0, add_zero]
    refine intervalSum_congr_local fun w _ _ => ?_
    rw [intervalSum_succ_right (b := 2 * N) (Nat.le_refl _), intervalSum_self, zero_add]
    have hst : stepStateW N (2 * N) w = ((-1 : ℤ) ^ (N - 1)) * binomWaveV N w := by
      unfold stepStateW stepAntisym
      rw [ite_eq_left (by omega : 0 < 2 * N), ite_eq_left (by omega : 0 < w)]
      have hb2 : bivectorWMinus N (2 * N) (w - 1) = 0 :=
        supportedOn_bivectorWMinus (by omega) (2 * N) (w - 1) (Or.inr (Or.inl (by omega)))
      have hb1 : bivectorWMinus N (2 * N - 1) w = ((-1 : ℤ) ^ (N - 1)) * binomWaveV N w := by
        unfold bivectorWMinus anticommKernel
        rw [binomWaveU_twoN_sub_one (by omega), binomWaveV_twoN_sub_one hN]
        ring
      rw [hb1, hb2, sub_zero]
    have hidx : 2 * N - 2 + 2 = 2 * N := by omega
    rw [hst, hidx]
  rw [hpeel_w, intervalSum_edge_beta hN (by decide : 1 ≤ 2)]
  have hbeta := complete_beta_partial_frac (N - 2) (a := (2 : ℚ)) two_pos
  have h2cast : ((2 : ℕ) : ℚ) = 2 := rfl
  rw [h2cast, hbeta, pochhammerQ_two_eq_factorial (N - 2)]
  have hd1 : N - 2 + 1 = N - 1 := by omega
  have hd2 : N - 2 + 2 = N := by omega
  rw [hd1, hd2]
  have hf0 : ((Nat.factorial (N - 2) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hch_nat := two_mul_choose_two N
  have hch_pos : 0 < Nat.choose N 2 := by
    have hmul_pos : 0 < N * (N - 1) := Nat.mul_pos (by omega) (by omega)
    rw [← hch_nat] at hmul_pos
    omega
  have hch_q : 2 * ((Nat.choose N 2 : ℕ) : ℚ) = (N : ℚ) * (((N - 1 : ℕ) : ℚ)) := by
    exact_mod_cast hch_nat
  have hch0 : ((Nat.choose N 2 : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hch_pos)
  have hprod0 : (N : ℚ) * (((N - 1 : ℕ) : ℚ)) ≠ 0 := by
    rw [← hch_q]; positivity
  have hstep1 :
      2 * (((Nat.factorial (N - 2) : ℕ) : ℚ) /
          ((N : ℚ) * (((N - 1 : ℕ) : ℚ)) * ((Nat.factorial (N - 2) : ℕ) : ℚ))) =
        2 / ((N : ℚ) * (((N - 1 : ℕ) : ℚ))) := by
    field_simp [hf0, hprod0]
  rw [hstep1, div_eq_div_iff hprod0 hch0, ← hch_q]
  ring

/-- **Bottom-Boundary Complete-Beta Cut Flux of `W_step`** (by palindrome duality):
For every `N ≥ 2`, `E_{N + 1}(W_step) = 1 / C(N, 2)`. -/
theorem cutFlux_stepStateW_N_add_one {N : ℕ} (hN : 2 ≤ N) :
    cutFlux (stepStateW N) N (2 * N) (N + 1) = 1 / ((Nat.choose N 2 : ℕ) : ℚ) := by
  have hpal := cutFlux_stepStateW_palindrome (N := N) (k := 2 * N) hN (by omega) (by omega)
  have hidx : 3 * N + 1 - 2 * N = N + 1 := by omega
  rw [hidx] at hpal
  rw [← hpal, cutFlux_stepStateW_twoN hN]

/-! ### 2. Exit Two-Beat Complete-Beta Unwinding & `W_+` Dual-Register Stealth -/

/-- For `n ≥ 1`, if a prime `p` does not divide `n`, then `ofPosNat n p = 0`. -/
theorem ofPosNat_apply_eq_zero_of_not_dvd {n : ℕ} (hn : 1 ≤ n) {p : Primes}
    (hnot : ¬ (p.val ∣ n)) : ofPosNat n p = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : 2 ≤ n
    · have hp_min : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
      have hdvd_min : n.minFac ∣ n := Nat.minFac_dvd n
      have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hdvd_min
      have hq_lt : n / n.minFac < n := Nat.div_lt_self hn hp_min.one_lt
      have hq_pos : 1 ≤ n / n.minFac := by
        rcases Nat.eq_zero_or_pos (n / n.minFac) with h0 | hpos
        · rw [h0, Nat.mul_zero] at hmul; omega
        · exact hpos
      have hne_p : p ≠ ⟨n.minFac, hp_min⟩ := by
        intro heq
        apply hnot
        have hval : p.val = n.minFac := congrArg Subtype.val heq
        rw [hval]
        exact hdvd_min
      have hnot_q : ¬ (p.val ∣ n / n.minFac) := by
        intro hdvd_q
        apply hnot
        have hdvd_n : n / n.minFac ∣ n := ⟨n.minFac, by rw [Nat.mul_comm, hmul]⟩
        exact dvd_trans hdvd_q hdvd_n
      rw [ofPosNat_step h2, PrimeVec.add_apply, PrimeVec.single_apply, ite_eq_right hne_p,
          ih (n / n.minFac) hq_lt hq_pos hnot_q, zero_add]
    · rw [ofPosNat_eq_zero_of_le_one (by omega), PrimeVec.zero_apply]

theorem ofPosNat_two_mul_odd_prime {p : Primes} (hp : p ≠ Primes.p2) :
    ofPosNat (2 * p.val) p = 1 := by
  have h2 : (2 : ℕ) = Primes.p2.val := rfl
  rw [ofPosNat_mul (by decide : 0 < 2) p.prop.pos, h2,
      ofPosNat_prime Primes.p2, ofPosNat_prime p,
      PrimeVec.add_apply, PrimeVec.single_apply, ite_eq_right hp,
      PrimeVec.single_eq_same, zero_add]

private theorem not_dvd_of_between_two_mul {d n : ℕ} (hlo : d < n) (hhi : n < 2 * d) :
    ¬ (d ∣ n) := by
  rintro ⟨c, rfl⟩
  rcases c with _ | _ | c'
  · omega
  · omega
  · have hge : 2 * d ≤ d * (c' + 1 + 1) := by
      calc
        2 * d = d * 2 := Nat.mul_comm 2 d
        _ ≤ d * (c' + 1 + 1) := Nat.mul_le_mul_left d (by omega)
    omega

private theorem intervalSum_eq_single {a b k₀ : ℕ} (hak : a ≤ k₀) (hkb : k₀ < b) {f : ℕ → ℚ}
    (hzero : ∀ k, a ≤ k → k < b → k ≠ k₀ → f k = 0) :
    intervalSum f a b = f k₀ := by
  have h1 := (intervalSum_add_adjacent hak (Nat.le_of_lt hkb) f).symm
  have h2 := intervalSum_succ_left hkb f
  have hz1 : intervalSum f a k₀ = 0 :=
    intervalSum_eq_zero fun k hk1 hk2 => hzero k hk1 (by omega) (by omega)
  have hz2 : intervalSum f (k₀ + 1) b = 0 :=
    intervalSum_eq_zero fun k hk1 hk2 => hzero k (by omega) hk2 (by omega)
  rw [h1, h2, hz1, hz2, zero_add, add_zero]

/-- **Creation-Beat Prime Flux of `W_+` (`2N - 1 = p`)**:
Whenever `2N - 1 = p` (`N ≥ 2`), `ν_p(W_+) = 2 / (N - 1)`. -/
theorem primeExp_commStateWPlus_birth {N : ℕ} {p : Primes}
    (hN : 2 ≤ N) (hbirth : 2 * N - 1 = p.val) :
    primeExp (commStateWPlus N) N (2 * N) p = 2 / (((N - 1 : ℕ) : ℚ)) := by
  unfold primeExp
  rw [intervalSum_eq_single (k₀ := 2 * N - 1) (by omega) (by omega)]
  · have hvp : ofPosNat (2 * N - 1) p = 1 := by
      rw [hbirth, ofPosNat_prime p, PrimeVec.single_eq_same]
    rw [hvp, Int.cast_one, one_mul, cutFlux_commStateWPlus_twoN_sub_one hN]
  · intro n hn1 hn2 hne
    have hnot : ¬ (p.val ∣ n) := by
      rw [← hbirth]
      by_cases hlt : n < 2 * N - 1
      · intro hdvd
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      · exact not_dvd_of_between_two_mul (by omega) (by omega)
    rw [ofPosNat_apply_eq_zero_of_not_dvd (by omega) hnot, Int.cast_zero, zero_mul]

/-- **Exit Beat 1 (`N = p - 1`) Complete-Beta Formula**:
For every prime `p ≥ 3`, at `N = p - 1`, `ν_p(W_step) = 1 / C(p - 1, 2)`. -/
theorem primeExp_stepStateW_exit_pred {p : Primes} (hp3 : 3 ≤ p.val) :
    primeExp (stepStateW (p.val - 1)) (p.val - 1) (2 * (p.val - 1)) p =
      1 / ((Nat.choose (p.val - 1) 2 : ℕ) : ℚ) := by
  let N := p.val - 1
  have hN : 2 ≤ N := by omega
  have hNp1 : N + 1 = p.val := by omega
  change primeExp (stepStateW N) N (2 * N) p = 1 / ((Nat.choose N 2 : ℕ) : ℚ)
  unfold primeExp
  rw [intervalSum_eq_single (k₀ := N + 1) (Nat.le_refl _) (by omega)]
  · have hvp : ofPosNat (N + 1) p = 1 := by
      rw [hNp1, ofPosNat_prime p, PrimeVec.single_eq_same]
    rw [hvp, Int.cast_one, one_mul, cutFlux_stepStateW_N_add_one hN]
  · intro n hn1 hn2 hne
    have hnot : ¬ (p.val ∣ n) :=
      not_dvd_of_between_two_mul (by omega) (by omega)
    rw [ofPosNat_apply_eq_zero_of_not_dvd (by omega) hnot, Int.cast_zero, zero_mul]

/-- **Exit Beat 2 (`N = p`) Complete-Beta Formula**:
For every odd prime `p ≠ 2`, at `N = p`, `ν_p(W_step) = 1 / C(p, 2)`. -/
theorem primeExp_stepStateW_exit_self {p : Primes} (hp : p ≠ Primes.p2) :
    primeExp (stepStateW p.val) p.val (2 * p.val) p =
      1 / ((Nat.choose p.val 2 : ℕ) : ℚ) := by
  have hp2 := p.prop.two_le
  unfold primeExp
  rw [intervalSum_eq_single (k₀ := 2 * p.val) (by omega) (by omega)]
  · rw [ofPosNat_two_mul_odd_prime hp, Int.cast_one, one_mul, cutFlux_stepStateW_twoN hp2]
  · intro n hn1 hn2 hne
    have hnot : ¬ (p.val ∣ n) :=
      not_dvd_of_between_two_mul (by omega) (by omega)
    rw [ofPosNat_apply_eq_zero_of_not_dvd (by omega) hnot, Int.cast_zero, zero_mul]

/-- **Exit Two-Beat Automatic Complete-Beta Unwinding Theorem (`p ≥ 5`)**:
For every prime `p ≥ 5`, at **both** exit beats `N = p - 1` and `N = p`,
`ν_p(W_step) = 1 / C(N, 2)` and the true integer winding count vanishes identically
under both `balancedWinding` and `intrinsicWinding`. -/
theorem exit_two_beat_complete_beta_unwinding {p : Primes} (hp5 : 5 ≤ p.val) :
    (primeExp (stepStateW (p.val - 1)) (p.val - 1) (2 * (p.val - 1)) p =
        1 / ((Nat.choose (p.val - 1) 2 : ℕ) : ℚ) ∧
      (balancedWinding
        (primeExp (stepStateW (p.val - 1)) (p.val - 1) (2 * (p.val - 1)) p)).1 = 0 ∧
      (intrinsicWinding
        (primeExp (stepStateW (p.val - 1)) (p.val - 1) (2 * (p.val - 1)) p)).1 = 0) ∧
    (primeExp (stepStateW p.val) p.val (2 * p.val) p =
        1 / ((Nat.choose p.val 2 : ℕ) : ℚ) ∧
      (balancedWinding (primeExp (stepStateW p.val) p.val (2 * p.val) p)).1 = 0 ∧
      (intrinsicWinding (primeExp (stepStateW p.val) p.val (2 * p.val) p)).1 = 0) := by
  have hp_ne2 : p ≠ Primes.p2 := by
    intro heq
    have hv : p.val = 2 := congrArg Subtype.val heq
    omega
  have h1 := primeExp_stepStateW_exit_pred (p := p) (by omega)
  have h2 := primeExp_stepStateW_exit_self hp_ne2
  have hch_bounds : ∀ M : ℕ, 4 ≤ M →
      (0 : ℚ) < 1 / ((Nat.choose M 2 : ℕ) : ℚ) ∧
        1 / ((Nat.choose M 2 : ℕ) : ℚ) ≤ (1 / 2 : ℚ) := by
    intro M hM4
    have h2ch := two_mul_choose_two M
    have hge6 : 6 ≤ Nat.choose M 2 := by
      have hmul : 12 ≤ M * (M - 1) := by
        have hm1 : 3 ≤ M - 1 := by omega
        nlinarith [hM4, hm1]
      omega
    have hch_q : (6 : ℚ) ≤ ((Nat.choose M 2 : ℕ) : ℚ) := by exact_mod_cast hge6
    have hpos : (0 : ℚ) < 1 / ((Nat.choose M 2 : ℕ) : ℚ) := by positivity
    have hle_half : 1 / ((Nat.choose M 2 : ℕ) : ℚ) ≤ (1 / 2 : ℚ) := by
      have hden_pos : (0 : ℚ) < ((Nat.choose M 2 : ℕ) : ℚ) := by linarith
      rw [div_le_div_iff₀ hden_pos two_pos]
      linarith
    exact ⟨hpos, hle_half⟩
  obtain ⟨hb1_pos, hb1_hi⟩ := hch_bounds (p.val - 1) (by omega)
  obtain ⟨hb2_pos, hb2_hi⟩ := hch_bounds p.val (by omega)
  refine ⟨⟨h1, ?_, ?_⟩, ⟨h2, ?_, ?_⟩⟩
  · rw [h1]
    exact (balancedWinding_fst_eq_zero (by linarith) hb1_hi).1
  · rw [h1]
    exact (intrinsicWinding_fst_eq_zero (le_of_lt hb1_pos) (by linarith)).1
  · rw [h2]
    exact (balancedWinding_fst_eq_zero (by linarith) hb2_hi).1
  · rw [h2]
    exact (intrinsicWinding_fst_eq_zero (le_of_lt hb2_pos) (by linarith)).1

private theorem hasBoundedPole_int_mul {q M : ℕ} (c : ℤ) {y : ℚ}
    (hy : HasBoundedPole q M y) : HasBoundedPole q M ((c : ℚ) * y) := by
  rcases hy with ⟨a, b, hb_pos, hb_cop, rfl⟩
  refine ⟨c * a, b, hb_pos, hb_cop, ?_⟩
  push_cast
  ring

private theorem hasBoundedPole_harmonicH_of_lt (p : Primes) {k x : ℕ}
    (hk : 1 ≤ k) (hx : x < p.val ^ k) :
    HasBoundedPole p.val k (harmonicH x) := by
  unfold harmonicH
  apply hasBoundedPole_intervalSum
  intro m hm1 hm2
  apply hasBoundedPole_inv_of_not_dvd p hk (by omega)
  intro hdvd
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

private theorem not_dvd_den_of_hasBoundedPole_one (p : Primes) {x : ℚ}
    (hx : HasBoundedPole p.val 1 x) : ¬ (p.val ∣ x.den) := by
  rcases hx with ⟨a, b, hb_pos, hb_cop, hx_eq⟩
  have hpow1 : p.val ^ (1 - 1) * b = b := by simp
  rw [hpow1] at hx_eq
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb_pos)
  have hmul : (b : ℚ) * x = (a : ℚ) := by
    rw [hx_eq, mul_div_cancel₀ _ hb0]
  have hden_b : x.den ∣ b := den_dvd_of_mul_eq_int hmul
  intro hdvd
  exact (p.prop.coprime_iff_not_dvd.mp hb_cop.symm) (dvd_trans hdvd hden_b)

/-- **Dual-Register Complete Stealth of `W_+` at Exit Beat `N = p`**:
For every prime `p`, evaluating `W_+` on `[p, 2p]` achieves complete dual-register stealth
at `p`: `ν_p(W_+) = 0` and `¬ (p ∣ P(W_+).den)`. -/
theorem commStateWPlus_exit_stealth (p : Primes) :
    primeExp (commStateWPlus p.val) p.val (2 * p.val) p = 0 ∧
      ¬ (p.val ∣ (addSlot (commStateWPlus p.val) p.val (2 * p.val)).den) := by
  have hp2 : 2 ≤ p.val := p.prop.two_le
  refine ⟨?_, ?_⟩
  · unfold primeExp
    apply intervalSum_eq_zero
    intro n hn1 hn2
    by_cases htop : n = 2 * p.val
    · subst htop
      rw [cutFlux_commStateWPlus_twoN (by omega), mul_zero]
    · have hnot : ¬ (p.val ∣ n) :=
        not_dvd_of_between_two_mul (by omega) (by omega)
      rw [ofPosNat_apply_eq_zero_of_not_dvd (by omega) hnot, Int.cast_zero, zero_mul]
  · apply not_dvd_den_of_hasBoundedPole_one p
    let remH : ℕ → ℚ := fun x => harmonicH x - 1 / (p.val : ℚ)
    have hrem_bnd : ∀ x, p.val ≤ x → x ≤ 2 * p.val - 2 →
        HasBoundedPole p.val 1 (remH x) := by
      intro x hx1 hx2
      have hsplit1 := intervalSum_add_adjacent
        (a := 1) (b := p.val) (c := x + 1) (by omega) (by omega) (fun k => 1 / (k : ℚ))
      have hsplit2 := intervalSum_succ_left (a := p.val) (b := x + 1) (by omega)
        (fun k => 1 / (k : ℚ))
      have heq_rem :
          remH x =
            harmonicH (p.val - 1) +
              intervalSum (fun k => 1 / (k : ℚ)) (p.val + 1) (x + 1) := by
        dsimp [remH]
        unfold harmonicH
        have hp_pred : p.val - 1 + 1 = p.val := by omega
        rw [hp_pred, ← hsplit1, hsplit2]
        ring
      rw [heq_rem]
      apply hasBoundedPole_add
      · exact hasBoundedPole_harmonicH_of_lt p (Nat.le_refl 1) (by simp; omega)
      · apply hasBoundedPole_intervalSum
        intro m hm1 hm2
        apply hasBoundedPole_inv_of_not_dvd p (Nat.le_refl 1) (by omega)
        rw [pow_one]
        exact not_dvd_of_between_two_mul (by omega) (by omega)
    have hadd_decomp :
        addSlot (commStateWPlus p.val) p.val (2 * p.val) =
          (catalanNat (p.val - 1) : ℚ) +
            intervalSum
              (fun x => (diagCharge (commStateWPlus p.val) x : ℚ) * remH x)
              p.val (2 * p.val - 1) := by
      unfold addSlot
      have hp_last1 : diagCharge (commStateWPlus p.val) (2 * p.val) = 0 :=
        diagCharge_commStateWPlus_eq_zero_of_gt (by omega)
      have hp_last2 : diagCharge (commStateWPlus p.val) (2 * p.val - 1) = 0 :=
        diagCharge_commStateWPlus_eq_zero_of_gt (by omega)
      rw [intervalSum_succ_right (b := 2 * p.val) (by omega), hp_last1,
          Int.cast_zero, zero_mul, add_zero]
      have hhi : 2 * p.val = (2 * p.val - 1) + 1 := by omega
      conv_lhs => rw [hhi]
      rw [intervalSum_succ_right (b := 2 * p.val - 1) (by omega), hp_last2,
          Int.cast_zero, zero_mul, add_zero]
      have hsum_split :
          intervalSum
              (fun x => (diagCharge (commStateWPlus p.val) x : ℚ) * harmonicH x)
              p.val (2 * p.val - 1) =
            intervalSum
                (fun x => (diagCharge (commStateWPlus p.val) x : ℚ))
                p.val (2 * p.val - 1) * (1 / (p.val : ℚ)) +
              intervalSum
                (fun x => (diagCharge (commStateWPlus p.val) x : ℚ) * remH x)
                p.val (2 * p.val - 1) := by
        have hmul_c :
            intervalSum
                (fun x => (diagCharge (commStateWPlus p.val) x : ℚ))
                p.val (2 * p.val - 1) * (1 / (p.val : ℚ)) =
              intervalSum
                (fun x => (diagCharge (commStateWPlus p.val) x : ℚ) * (1 / (p.val : ℚ)))
                p.val (2 * p.val - 1) := by
          rw [mul_comm, ← intervalSum_mul_const]
          refine intervalSum_congr_local fun x _ _ => by ring
        rw [hmul_c, ← intervalSum_add_distrib]
        refine intervalSum_congr_local fun x _ _ => ?_
        dsimp [remH]; ring
      have hsum_A :
          intervalSum
              (fun x => (diagCharge (commStateWPlus p.val) x : ℚ))
              p.val (2 * p.val - 1) =
            (gammaCharge (commStateWPlus p.val) p.val (2 * p.val) : ℚ) := by
        unfold gammaCharge
        rw [cast_intIntervalSum,
            intervalSum_succ_right (b := 2 * p.val) (by omega), hp_last1,
            Int.cast_zero, add_zero]
        conv_rhs => rw [hhi]
        rw [intervalSum_succ_right (b := 2 * p.val - 1) (by omega), hp_last2,
            Int.cast_zero, add_zero]
      have hcat_nat := succ_mul_catalanNat (p.val - 1)
      have hc1 : (p.val - 1) + 1 = p.val := by omega
      have hc2 : 2 * (p.val - 1) = 2 * p.val - 2 := by omega
      rw [hc1, hc2] at hcat_nat
      have hcat_q :
          (gammaCharge (commStateWPlus p.val) p.val (2 * p.val) : ℚ) * (1 / (p.val : ℚ)) =
            (catalanNat (p.val - 1) : ℚ) := by
        rw [gammaCharge_commStateWPlus hp2]
        have hcast : ((Nat.choose (2 * p.val - 2) (p.val - 1) : ℤ) : ℚ) =
            (p.val : ℚ) * (catalanNat (p.val - 1) : ℚ) := by
          exact_mod_cast hcat_nat.symm
        have hp0 : (p.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hcast]
        field_simp [hp0]
      rw [hsum_split, hsum_A, hcat_q]
    rw [hadd_decomp]
    apply hasBoundedPole_add
    · refine ⟨(catalanNat (p.val - 1) : ℤ), 1, Nat.one_pos, Nat.coprime_one_left _, ?_⟩
      simp
    · apply hasBoundedPole_intervalSum
      intro x hx1 hx2
      exact hasBoundedPole_int_mul _ (hrem_bnd x hx1 (by omega))

/-! ### 3. Odd Prime-Power Creation Pole & Unconditional Non-Zero Certificate -/

private theorem hasExactPole_two_div_add_bounded {p : Primes} (hp : p ≠ Primes.p2)
    {k : ℕ} (hk : 1 ≤ k) {y : ℚ} (hy : HasBoundedPole p.val k y) :
    HasExactPole p.val k (2 / ((p.val ^ k : ℕ) : ℚ) + y) := by
  rcases hy with ⟨a, b, hb_pos, hb_cop, rfl⟩
  let r : ℤ := 2 * (b : ℤ) + (p.val : ℤ) * a
  refine ⟨r, b, hb_pos, ?_, hb_cop, ?_⟩
  · rw [Nat.coprime_comm, p.prop.coprime_iff_not_dvd]
    intro hdvd_nat
    have hdvd_int : (p.val : ℤ) ∣ r := Int.natCast_dvd.mpr hdvd_nat
    have hdvd_pa : (p.val : ℤ) ∣ (p.val : ℤ) * a := dvd_mul_right _ _
    have hdvd_2b_int : (p.val : ℤ) ∣ ((2 * b : ℕ) : ℤ) := by
      have hsub : ((2 * b : ℕ) : ℤ) = r - (p.val : ℤ) * a := by
        dsimp [r]; ring
      rw [hsub]
      exact dvd_sub hdvd_int hdvd_pa
    have hdvd_2b : p.val ∣ 2 * b := Int.natCast_dvd_natCast.mp hdvd_2b_int
    rcases p.prop.dvd_mul.mp hdvd_2b with hdvd2 | hdvdb
    · have hp_le2 : p.val ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
      have hp_ge2 := p.prop.two_le
      apply hp; ext; change p.val = 2; omega
    · exact (p.prop.coprime_iff_not_dvd.mp hb_cop.symm) hdvdb
  · have hpow : p.val ^ k = p.val ^ (k - 1) * p.val := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      exact Nat.pow_succ p.val (k - 1)
    have hp0 : (p.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt p.prop.pos)
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb_pos)
    dsimp [r]
    rw [hpow]
    push_cast
    field_simp [hp0, hb0]

/-- `HasExactPole p k x` forces `p^k ∣ x.den` and `¬ (p^(k + 1) ∣ x.den)` (exact valuation `-k`). -/
theorem prime_pow_dvd_den_of_hasExactPole (p : Primes) {k : ℕ} {x : ℚ}
    (hx : HasExactPole p.val k x) :
    p.val ^ k ∣ x.den ∧ ¬ (p.val ^ (k + 1) ∣ x.den) := by
  rcases hx with ⟨r, s, hs_pos, hr_cop, hs_cop, hx_eq⟩
  have hden0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hpks_pos : 0 < p.val ^ k * s := Nat.mul_pos (pow_pos p.prop.pos k) hs_pos
  have hpks0 : ((p.val ^ k * s : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpks_pos)
  have hnum_eq : (x.num : ℚ) = x * (x.den : ℚ) := by
    calc
      (x.num : ℚ) = ((x.num : ℚ) / (x.den : ℚ)) * (x.den : ℚ) :=
        (div_mul_cancel₀ (x.num : ℚ) hden0).symm
      _ = x * (x.den : ℚ) := by rw [Rat.num_div_den x]
  have hmul_r : ((p.val ^ k * s : ℕ) : ℚ) * x = (r : ℚ) := by
    rw [hx_eq, mul_div_cancel₀ _ hpks0]
  have hcast :
      ((p.val ^ k * s : ℕ) : ℚ) * (x.num : ℚ) = (r : ℚ) * (x.den : ℚ) := by
    calc
      ((p.val ^ k * s : ℕ) : ℚ) * (x.num : ℚ) =
          ((p.val ^ k * s : ℕ) : ℚ) * (x * (x.den : ℚ)) := by rw [hnum_eq]
      _ = (((p.val ^ k * s : ℕ) : ℚ) * x) * (x.den : ℚ) := by ring
      _ = (r : ℚ) * (x.den : ℚ) := by rw [hmul_r]
  have hint : ((p.val ^ k * s : ℕ) : ℤ) * x.num = r * (x.den : ℤ) := by
    exact_mod_cast hcast
  have habs := congrArg Int.natAbs hint
  rw [Int.natAbs_mul, Int.natAbs_mul] at habs
  change (p.val ^ k * s) * x.num.natAbs = r.natAbs * x.den at habs
  have hdvd_mul : p.val ^ k ∣ r.natAbs * x.den :=
    ⟨s * x.num.natAbs, by rw [← habs]; ring⟩
  have hcop_pow : Nat.Coprime (p.val ^ k) r.natAbs := (hr_cop.pow_right k).symm
  have hdvd_den : p.val ^ k ∣ x.den := hcop_pow.dvd_of_dvd_mul_left hdvd_mul
  refine ⟨hdvd_den, ?_⟩
  intro hdvd_succ
  have hden_dvd : x.den ∣ p.val ^ k * s := den_dvd_of_mul_eq_int hmul_r
  have hsucc_dvd : p.val ^ (k + 1) ∣ p.val ^ k * s := dvd_trans hdvd_succ hden_dvd
  rw [Nat.pow_succ] at hsucc_dvd
  obtain ⟨c, hc⟩ := hsucc_dvd
  have hps : p.val * c = s := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos p.prop.pos k)
    calc
      p.val ^ k * (p.val * c) = (p.val ^ k * p.val) * c := by ring
      _ = p.val ^ k * s := hc.symm
  exact (p.prop.coprime_iff_not_dvd.mp hs_cop.symm) ⟨c, hps.symm⟩

private theorem not_prime_pow_dvd_lcm (p : Primes) {k a b : ℕ}
    (hk : 1 ≤ k) (ha : 0 < a) (hb : 0 < b)
    (hna : ¬ (p.val ^ k ∣ a)) (hnb : ¬ (p.val ^ k ∣ b)) :
    ¬ (p.val ^ k ∣ Nat.lcm a b) := by
  obtain ⟨e₁, b₁, hb₁_pos, hb₁_cop, rfl⟩ := factor_prime_power_bound p ha
  obtain ⟨e₂, b₂, hb₂_pos, hb₂_cop, rfl⟩ := factor_prime_power_bound p hb
  have he₁_lt : e₁ < k := by
    by_cases hlt : e₁ < k
    · exact hlt
    · exfalso
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ e₁)
      exact hna ⟨p.val ^ d * b₁, by rw [pow_add]; ring⟩
  have he₂_lt : e₂ < k := by
    by_cases hlt : e₂ < k
    · exact hlt
    · exfalso
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ e₂)
      exact hnb ⟨p.val ^ d * b₂, by rw [pow_add]; ring⟩
  obtain ⟨d₁, hd₁⟩ := Nat.exists_eq_add_of_le (by omega : e₁ ≤ k - 1)
  obtain ⟨d₂, hd₂⟩ := Nat.exists_eq_add_of_le (by omega : e₂ ≤ k - 1)
  have hdvd1 : p.val ^ e₁ * b₁ ∣ p.val ^ (k - 1) * (b₁ * b₂) :=
    ⟨p.val ^ d₁ * b₂, by rw [hd₁, pow_add]; ring⟩
  have hdvd2 : p.val ^ e₂ * b₂ ∣ p.val ^ (k - 1) * (b₁ * b₂) :=
    ⟨p.val ^ d₂ * b₁, by rw [hd₂, pow_add]; ring⟩
  have hlcm_dvd : Nat.lcm (p.val ^ e₁ * b₁) (p.val ^ e₂ * b₂) ∣
      p.val ^ (k - 1) * (b₁ * b₂) := Nat.lcm_dvd hdvd1 hdvd2
  intro hdvd_lcm
  have hdvd_prod : p.val ^ k ∣ p.val ^ (k - 1) * (b₁ * b₂) := dvd_trans hdvd_lcm hlcm_dvd
  have hpow : p.val ^ k = p.val ^ (k - 1) * p.val := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    exact Nat.pow_succ p.val (k - 1)
  rw [hpow] at hdvd_prod
  obtain ⟨c, hc⟩ := hdvd_prod
  have hmul_eq : p.val * c = b₁ * b₂ := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos p.prop.pos (k - 1))
    calc
      p.val ^ (k - 1) * (p.val * c) = (p.val ^ (k - 1) * p.val) * c := by ring
      _ = p.val ^ (k - 1) * (b₁ * b₂) := hc.symm
  have hcop : Nat.Coprime (b₁ * b₂) p.val := hb₁_cop.mul_left hb₂_cop
  exact (p.prop.coprime_iff_not_dvd.mp hcop.symm) ⟨c, hmul_eq.symm⟩

/-- No prime power `p^k > M` (`k ≥ 1`) divides `lcmUpto M`. -/
theorem not_prime_pow_dvd_lcmUpto_of_gt {p : Primes} {k M : ℕ}
    (hk : 1 ≤ k) (hgt : M < p.val ^ k) :
    ¬ (p.val ^ k ∣ lcmUpto M) := by
  induction M with
  | zero =>
    intro h1
    have hle := Nat.le_of_dvd Nat.one_pos h1
    have hp2 : 2 ≤ p.val ^ k := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      have h1_le : 1 ≤ p.val ^ d := Nat.one_le_pow d p.val p.prop.pos
      have hp_ge2 := p.prop.two_le
      rw [Nat.add_comm 1 d, Nat.pow_succ]
      nlinarith
    omega
  | succ m ih =>
    unfold lcmUpto
    apply not_prime_pow_dvd_lcm p hk (lcmUpto_pos m) (by omega)
    · exact ih (by omega)
    · intro hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega

/-- **Exact Creation Pole Theorem at `2N - 1 = p^k`**:
Whenever `p` is an odd prime (`p ≠ 2`), `k ≥ 1`, and `2N - 1 = p^k`, the additive slot
`P(W_step)` carries an exact isolated `p^k` pole (`HasExactPole p k`). -/
theorem stepStateW_creation_hasExactPole {N k : ℕ} {p : Primes}
    (hp : p ≠ Primes.p2) (hk : 1 ≤ k) (hbirth : 2 * N - 1 = p.val ^ k) :
    HasExactPole p.val k (addSlot (stepStateW N) N (2 * N)) := by
  have hp3 : 3 ≤ p.val := by
    have hp2 := p.prop.two_le
    by_cases h3 : 3 ≤ p.val
    · exact h3
    · exfalso
      apply hp; ext; change p.val = 2; omega
  have hpk3 : 3 ≤ p.val ^ k := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h1_le : 1 ≤ p.val ^ d := Nat.one_le_pow d p.val p.prop.pos
    rw [Nat.add_comm 1 d, Nat.pow_succ]
    nlinarith
  have hN : 2 ≤ N := by omega
  have hdecomp :
      addSlot (stepStateW N) N (2 * N) =
        2 / ((p.val ^ k : ℕ) : ℚ) +
          (2 * harmonicH (2 * N - 2) +
            intervalSum
              (fun x => (diagCharge (stepStateW N) x : ℚ) * harmonicH x)
              N (2 * N - 1)) := by
    unfold addSlot
    rw [intervalSum_succ_right (b := 2 * N) (by omega),
        diagCharge_stepStateW_at_twoN (by omega), Int.cast_zero, zero_mul, add_zero]
    have hhi : 2 * N = (2 * N - 1) + 1 := by omega
    conv_lhs => rw [hhi]
    rw [intervalSum_succ_right (b := 2 * N - 1) (by omega),
        diagCharge_stepStateW_at_twoN_sub_one hN]
    have hH_succ : harmonicH (2 * N - 1) =
        harmonicH (2 * N - 2) + 1 / ((p.val ^ k : ℕ) : ℚ) := by
      have hs : 2 * N - 2 + 1 = 2 * N - 1 := by omega
      rw [← hs, harmonicH_succ, hs, hbirth]
    rw [hH_succ]
    push_cast
    ring
  rw [hdecomp]
  apply hasExactPole_two_div_add_bounded hp hk
  apply hasBoundedPole_add
  · exact hasBoundedPole_int_mul 2 (hasBoundedPole_harmonicH_of_lt p hk (by omega))
  · apply hasBoundedPole_intervalSum
    intro x _ hx2
    exact hasBoundedPole_int_mul _ (hasBoundedPole_harmonicH_of_lt p hk (by omega))

/-- **Odd Prime-Power Creation Pole & Unconditional Non-Zero Certificate (`2N - 1 = p^k`)**:
At `2N - 1 = p^k` (`p ≠ 2`, `k ≥ 1`):
1. `p^k ∣ P(W_step).den` and `¬ (p^(k + 1) ∣ P(W_step).den)` (`v_p(P_N) = -k`);
2. `¬ (p^k ∣ ν_q(W_step).den)` for every prime `q` (`v_p(ν_q) > -k`);
3. For every rational `u / v` with `v ≥ 1` and `¬ (p^k ∣ v)` (in particular for all
   `1 ≤ v < p^k`), `P(W_step) - (u / v) * A(W_step) ≠ 0`. -/
theorem prime_power_birth_pole_certificate {N k : ℕ} {p : Primes}
    (hp : p ≠ Primes.p2) (hk : 1 ≤ k) (hbirth : 2 * N - 1 = p.val ^ k) :
    (p.val ^ k ∣ (addSlot (stepStateW N) N (2 * N)).den ∧
      ¬ (p.val ^ (k + 1) ∣ (addSlot (stepStateW N) N (2 * N)).den)) ∧
    (∀ q : Primes, ¬ (p.val ^ k ∣ (primeExp (stepStateW N) N (2 * N) q).den)) ∧
    (∀ (u : ℤ) (v : ℕ), 1 ≤ v → ¬ (p.val ^ k ∣ v) →
      addSlot (stepStateW N) N (2 * N) -
        ((u : ℚ) / (v : ℚ)) * (gammaCharge (stepStateW N) N (2 * N) : ℚ) ≠ 0) := by
  have hp3 : 3 ≤ p.val := by
    have hp2 := p.prop.two_le
    by_cases h3 : 3 ≤ p.val
    · exact h3
    · exfalso; apply hp; ext; change p.val = 2; omega
  have hpk3 : 3 ≤ p.val ^ k := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h1_le : 1 ≤ p.val ^ d := Nat.one_le_pow d p.val p.prop.pos
    rw [Nat.add_comm 1 d, Nat.pow_succ]
    nlinarith
  obtain ⟨hdvd_P, hndvd_P⟩ :=
    prime_pow_dvd_den_of_hasExactPole p (stepStateW_creation_hasExactPole hp hk hbirth)
  refine ⟨⟨hdvd_P, hndvd_P⟩, ?_, ?_⟩
  · intro q hdvd_nu
    have hN_lt : N < p.val ^ k := by omega
    exact not_prime_pow_dvd_lcmUpto_of_gt hk hN_lt
      (dvd_trans hdvd_nu (primeExp_octave_den_dvd (stepStateW N) N q))
  · intro u v hv1 hnv hsub0
    have hv0 : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heq : addSlot (stepStateW N) N (2 * N) =
        ((u : ℚ) / (v : ℚ)) * (gammaCharge (stepStateW N) N (2 * N) : ℚ) :=
      sub_eq_zero.mp hsub0
    have hmul :
        (v : ℚ) * addSlot (stepStateW N) N (2 * N) =
          ((u * gammaCharge (stepStateW N) N (2 * N) : ℤ) : ℚ) := by
      rw [heq]
      push_cast
      field_simp [hv0]
    have hden_v : (addSlot (stepStateW N) N (2 * N)).den ∣ v :=
      den_dvd_of_mul_eq_int hmul
    exact hnv (dvd_trans hdvd_P hden_v)

/-- Specialization to odd prime birth (`k = 1`, `2N - 1 = p`): `p ∣ P_N.den`, `¬ (p ∣ ν_q.den)`,
and `P_N - (u / v) * A_N ≠ 0` for all `1 ≤ v < p`. -/
theorem odd_prime_birth_pole_certificate {N : ℕ} {p : Primes}
    (hp : p ≠ Primes.p2) (hbirth : 2 * N - 1 = p.val) :
    p.val ∣ (addSlot (stepStateW N) N (2 * N)).den ∧
      (∀ q : Primes, ¬ (p.val ∣ (primeExp (stepStateW N) N (2 * N) q).den)) ∧
      (∀ (u : ℤ) (v : ℕ), 1 ≤ v → v < p.val →
        addSlot (stepStateW N) N (2 * N) -
          ((u : ℚ) / (v : ℚ)) * (gammaCharge (stepStateW N) N (2 * N) : ℚ) ≠ 0) := by
  have hb1 : 2 * N - 1 = p.val ^ 1 := by rw [pow_one, hbirth]
  obtain ⟨⟨hdvd, _⟩, hnu, hne⟩ :=
    prime_power_birth_pole_certificate hp (Nat.le_refl 1) hb1
  rw [pow_one] at hdvd hnu hne
  refine ⟨hdvd, hnu, fun u v hv1 hvlt => hne u v hv1 fun hd => ?_⟩
  have hle := Nat.le_of_dvd hv1 hd
  omega

/-! ### 4. Confluence with Just-Intonation Basis `ℬ_oct` & Pure-Octave Carry Drift -/

/-- Multiplicative exponent readout in the Just-Intonation Octave Basis `ℬ_oct`:
`e_p^{oct}(W) = ∑_{n=lo+1}^{hi} (toJustOctaveVec (ofPosNat n) p) * E_cut(n) ∈ ℚ`. -/
def justOctaveExp (W : Kernel2D) (lo hi : ℕ) (p : Primes) : ℚ :=
  intervalSum
    (fun n => (toJustOctaveVec (ofPosNat n) p : ℚ) * cutFlux W lo hi n)
    (lo + 1) (hi + 1)

/-- **Zero Odd-Prime Crosstalk on Dual-Register States**:
For every odd prime `p ≠ 2`, `justOctaveExp W lo hi p = primeExp W lo hi p` identically. -/
theorem justOctaveExp_odd_eq_primeExp (W : Kernel2D) (lo hi : ℕ)
    {p : Primes} (hp : p ≠ Primes.p2) :
    justOctaveExp W lo hi p = primeExp W lo hi p := by
  unfold justOctaveExp primeExp
  refine intervalSum_congr_local fun n _ _ => ?_
  rw [toJustOctaveVec_odd_apply (ofPosNat n) hp]

/-- Exact dyadic coordinate expansion and lossless `PrimeVec` reconstruction at `p = 2`. -/
theorem justOctaveExp_p2_eq (W : Kernel2D) (lo hi : ℕ) :
    justOctaveExp W lo hi Primes.p2 =
      primeExp W lo hi Primes.p2 +
        intervalSum
          (fun n => (oddOctaveShift (ofPosNat n) : ℚ) * cutFlux W lo hi n)
          (lo + 1) (hi + 1) := by
  unfold justOctaveExp primeExp
  rw [← intervalSum_add_distrib]
  refine intervalSum_congr_local fun n _ _ => ?_
  rw [toJustOctaveVec_p2]
  unfold oddOctaveShift
  push_cast
  ring

theorem primeExp_p2_reconstruct (W : Kernel2D) (lo hi : ℕ) :
    primeExp W lo hi Primes.p2 =
      justOctaveExp W lo hi Primes.p2 -
        intervalSum
          (fun n => (oddOctaveShift (ofPosNat n) : ℚ) * cutFlux W lo hi n)
          (lo + 1) (hi + 1) := by
  linarith [justOctaveExp_p2_eq W lo hi]

/-- Half-horizon denominator lock in
`ℬ_oct`: `(justOctaveExp W lo hi p).den ∣ lcmUpto (hi - lo)`. -/
theorem justOctaveExp_den_dvd_lcmUpto (W : Kernel2D) (lo hi : ℕ) (p : Primes) :
    (justOctaveExp W lo hi p).den ∣ lcmUpto (hi - lo) := by
  let z : ℤ :=
    intIntervalSum
      (fun n => toJustOctaveVec (ofPosNat n) p * cutFluxScaled W lo hi n)
      (lo + 1) (hi + 1)
  have hmul : ((lcmUpto (hi - lo) : ℕ) : ℚ) * justOctaveExp W lo hi p = (z : ℚ) := by
    unfold justOctaveExp
    dsimp [z]
    rw [cast_intIntervalSum, ← intervalSum_mul_const]
    refine intervalSum_congr_local fun n _ _ => ?_
    have hcut := mul_lcmUpto_cutFlux W lo hi n
    push_cast
    calc
      ((lcmUpto (hi - lo) : ℕ) : ℚ) *
          ((toJustOctaveVec (ofPosNat n) p : ℚ) * cutFlux W lo hi n) =
        (toJustOctaveVec (ofPosNat n) p : ℚ) *
          (((lcmUpto (hi - lo) : ℕ) : ℚ) * cutFlux W lo hi n) := by ring
      _ = (toJustOctaveVec (ofPosNat n) p : ℚ) * (cutFluxScaled W lo hi n : ℚ) := by
        rw [hcut]
  exact den_dvd_of_mul_eq_int hmul

/-- Non-negative integer binary-carry / syntonic-comma deficit `m - deg₂^{oct}(n)` inside the
pure octave `[2^m, 2^{m+1})`. -/
def octaveCarryDeficit (m n : ℕ) : ℤ :=
  (m : ℤ) - octaveDyadicDeg (ofPosNat n)

theorem octaveCarryDeficit_nonneg {m n : ℕ} (hn : 1 ≤ n) (hlt : n < 2 ^ (m + 1)) :
    0 ≤ octaveCarryDeficit m n := by
  have hle := toJustOctaveVec_p2_le_of_lt_two_pow hn hlt
  rw [toJustOctaveVec_p2] at hle
  unfold octaveCarryDeficit
  omega

/-- Pure-octave dyadic skeleton drift
`Δ₂^{oct}(W, m) = e₂^{oct}(W) - m * A(W)` on `[2^m, 2^{m+1}]`. -/
def octaveDelta2 (W : Kernel2D) (m : ℕ) : ℚ :=
  justOctaveExp W (2 ^ m) (2 ^ (m + 1)) Primes.p2 -
    (m : ℚ) * (gammaCharge W (2 ^ m) (2 ^ (m + 1)) : ℚ)

/-- **Exact Pure-Octave Carry Drift Formula (`Δ₂^{oct} = E_{2^{m+1}} - ∑ carry_m(n) E_n`)**:
For any symmetric kernel `W` on `[2^m, 2^{m+1}]` with `totalMass = 0`,
`Δ₂^{oct}(W, m) = E_{2^{m+1}}(W) - ∑_{n = `
`2^m + 1}^{2^{m+1} - 1} octaveCarryDeficit m n * E_n(W)`. -/
theorem octaveDelta2_eq_top_sub_carries {W : Kernel2D} {m : ℕ}
    (hSym : IsSymmetric W) (hMass : totalMass W (2 ^ m) (2 ^ (m + 1)) = 0) :
    octaveDelta2 W m =
      cutFlux W (2 ^ m) (2 ^ (m + 1)) (2 ^ (m + 1)) -
        intervalSum
          (fun n => (octaveCarryDeficit m n : ℚ) * cutFlux W (2 ^ m) (2 ^ (m + 1)) n)
          (2 ^ m + 1) (2 ^ (m + 1)) := by
  have hm_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hsucc_pow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ring
  have hlo : 2 ^ m ≤ 2 ^ (m + 1) := by omega
  have hhom := homogeneity_conservation hSym hlo hMass
  unfold octaveDelta2 justOctaveExp
  rw [← hhom, ← intervalSum_mul_const, ← intervalSum_sub_eq]
  rw [intervalSum_succ_right (b := 2 ^ (m + 1)) (by omega)]
  have htop :
      (toJustOctaveVec (ofPosNat (2 ^ (m + 1))) Primes.p2 : ℚ) *
          cutFlux W (2 ^ m) (2 ^ (m + 1)) (2 ^ (m + 1)) -
        (m : ℚ) * cutFlux W (2 ^ m) (2 ^ (m + 1)) (2 ^ (m + 1)) =
      cutFlux W (2 ^ m) (2 ^ (m + 1)) (2 ^ (m + 1)) := by
    rw [toJustOctaveVec_p2, octaveDyadicDeg_ofPosNat_two_pow (m + 1)]
    push_cast
    ring
  have hrest :
      intervalSum
          (fun n =>
            (toJustOctaveVec (ofPosNat n) Primes.p2 : ℚ) *
                cutFlux W (2 ^ m) (2 ^ (m + 1)) n -
              (m : ℚ) * cutFlux W (2 ^ m) (2 ^ (m + 1)) n)
          (2 ^ m + 1) (2 ^ (m + 1)) =
        (-1 : ℚ) *
          intervalSum
            (fun n => (octaveCarryDeficit m n : ℚ) * cutFlux W (2 ^ m) (2 ^ (m + 1)) n)
            (2 ^ m + 1) (2 ^ (m + 1)) := by
    rw [← intervalSum_mul_const]
    refine intervalSum_congr_local fun n _ _ => ?_
    rw [toJustOctaveVec_p2]
    unfold octaveCarryDeficit
    push_cast
    ring
  rw [htop, hrest]
  ring

/-- **Pure-Octave Carry Drift of `W_step`** (`m ≥ 1`):
`Δ₂^{oct}(W_step, m) = 1 / C(2^m, 2) - ∑_{n = 2^m + 1}^{2^{m+1} - 1} carry_m(n) E_n(W_step)`. -/
theorem octaveDelta2_stepStateW {m : ℕ} (hm : 1 ≤ m) :
    octaveDelta2 (stepStateW (2 ^ m)) m =
      1 / ((Nat.choose (2 ^ m) 2 : ℕ) : ℚ) -
        intervalSum
          (fun n =>
            (octaveCarryDeficit m n : ℚ) *
              cutFlux (stepStateW (2 ^ m)) (2 ^ m) (2 ^ (m + 1)) n)
          (2 ^ m + 1) (2 ^ (m + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hd_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hN2 : 2 ≤ 2 ^ (1 + d) := by
    have hp : 2 ^ (1 + d) = 2 * 2 ^ d := by ring
    omega
  have hhi : 2 ^ (1 + d + 1) = 2 * 2 ^ (1 + d) := by
    rw [Nat.pow_succ]; ring
  have hmass : totalMass (stepStateW (2 ^ (1 + d))) (2 ^ (1 + d)) (2 ^ (1 + d + 1)) = 0 := by
    rw [hhi]
    exact totalMass_stepStateW_eq_zero (by omega)
  rw [octaveDelta2_eq_top_sub_carries (isSymmetric_stepStateW _) hmass]
  have htop :
      cutFlux (stepStateW (2 ^ (1 + d))) (2 ^ (1 + d)) (2 ^ (1 + d + 1)) (2 ^ (1 + d + 1)) =
        1 / ((Nat.choose (2 ^ (1 + d)) 2 : ℕ) : ℚ) := by
    rw [hhi]
    exact cutFlux_stepStateW_twoN hN2
  rw [htop]

/-- Concrete verification at `m = 2` (`[4, 8]`, where `5, 6, 7` all have zero carry deficit):
`Δ₂^{oct}(W_step, 2) = 1 / 6`. -/
theorem octaveDelta2_stepStateW_two :
    octaveDelta2 (stepStateW 4) 2 = 1 / 6 := by
  have h4 : (4 : ℕ) = 2 ^ 2 := by decide
  rw [h4, octaveDelta2_stepStateW (by decide : 1 ≤ 2)]
  have hc5 : octaveCarryDeficit 2 5 = 0 := by
    unfold octaveCarryDeficit
    have h5 : (5 : ℕ) = Primes.p5.val := rfl
    have hf5 : octaveFloor Primes.p5.val = 2 := by
      change octaveFloor 5 = 2
      rw [octaveFloor_step (by decide), show (5 : ℕ) / 2 = 2 by decide, octaveFloor_two]
    rw [h5, ofPosNat_prime Primes.p5, octaveDyadicDeg_single, hf5]
    norm_num
  have hc6 : octaveCarryDeficit 2 6 = 0 := by
    unfold octaveCarryDeficit
    have h6 : (6 : ℕ) = Primes.p2.val * Primes.p3.val := rfl
    have hf2 : octaveFloor Primes.p2.val = 1 := octaveFloor_two
    have hf3 : octaveFloor Primes.p3.val = 1 := by
      change octaveFloor 3 = 1
      rw [octaveFloor_step (by decide), show (3 : ℕ) / 2 = 1 by decide, octaveFloor_one]
    rw [h6, octaveDyadicDeg_ofPosNat_mul (by decide) (by decide),
        ofPosNat_prime Primes.p2, ofPosNat_prime Primes.p3,
        octaveDyadicDeg_single, octaveDyadicDeg_single, hf2, hf3]
    norm_num
  have hc7 : octaveCarryDeficit 2 7 = 0 := by
    unfold octaveCarryDeficit
    let p7 : Primes := ⟨7, by decide⟩
    have h7 : (7 : ℕ) = p7.val := rfl
    have hf7 : octaveFloor p7.val = 2 := by
      change octaveFloor 7 = 2
      rw [octaveFloor_step (by decide), show (7 : ℕ) / 2 = 3 by decide,
          octaveFloor_step (by decide), show (3 : ℕ) / 2 = 1 by decide, octaveFloor_one]
    rw [h7, ofPosNat_prime p7, octaveDyadicDeg_single, hf7]
    norm_num
  have hsum0 :
      intervalSum
          (fun n =>
            (octaveCarryDeficit 2 n : ℚ) *
              cutFlux (stepStateW (2 ^ 2)) (2 ^ 2) (2 ^ 3) n)
          (2 ^ 2 + 1) (2 ^ 3) = 0 := by
    apply intervalSum_eq_zero
    intro n hn1 hn2
    have hn_cases : n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases hn_cases with rfl | rfl | rfl
    · rw [hc5]; simp
    · rw [hc6]; simp
    · rw [hc7]; simp
  have hch : Nat.choose (2 ^ 2) 2 = 6 := by decide
  rw [hsum0, hch]
  norm_num

end Horizon

end ConstructiveContinuum
