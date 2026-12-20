/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Horizon.DualRegisterMachine
public import ConstructiveContinuum.Horizon.ExteriorFlux
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Catalan--Spinor Wavefronts, Palindrome Symmetry, and `Ω₂ > 0` Transversality

File path: `ConstructiveContinuum/Horizon/CatalanSpinorWavefront.lean`

This module instantiates `DualRegisterMachine` on the adjacent-degree alternating binomial pair
`(u_{N-1}, u_{N-2})` over the octave window `[N, 2N]` (`N ≥ 2`), proving strictly within
computable integer and rational arithmetic (zero `Real`, zero `Float`, zero `noncomputable`):

1. **Choice-Free Chu--Vandermonde & Narayana--Catalan Combinatorics**:
   Proves `∑_{j=0}^r C(a, j) C(b, r - j) = C(a + b, r)`, the Narayana determinant identity,
   and exact divisibility `(n + 1) * catalanNat n = C(2n, n)`.
2. **Commutative (`W_+`) vs. Single-Step Antisymmetric (`W_step`) Charge Laws**:
   * `W_+ = {u_{N-1}, u_{N-2}}` has zero total mass and diagonal charge `A(W_+) = C(2N - 2, N - 1)`;
   * `W_step = 𝒯₋[u_{N-1}, u_{N-2}]` has strictly positive interior Narayana diagonal charges on
     `[N + 1, 2N - 1]`, boundary vanishing at `N` and `2N`, and total charge
     `A(W_step) = 2 * catalanNat (N - 1)`.
3. **Exact Cut-Flux Palindrome Symmetry & Even-Cut Half-Charge Lock (`G₂`)**:
   Proves `W_step(3N - x, 3N - w) = W_step(x, w)`, yielding the exact cut-flux palindrome
   `E_cut(k) = E_cut(3N + 1 - k)` for all `k ∈ [N + 1, 2N]`, and locking
   `G₂(W_step) = (1 / 2) A(W_step)` for every even `N` (including pure octaves `N = 2^m`).
4. **Unconditional `Ω₂ > 0` Spinor Transversality & Cross-True Kernel**:
   Proves via single-crossing suffix positivity (`4 ≤ crossSuffix N m`) that the 2nd-order wedge
   flux satisfies `Ω₂(N) = A(W_+) P(W_step) - A(W_step) P(W_+) ≥ 4 Cat(N - 1) / (N + 1) > 0`
   for every `N ≥ 2` (with exact equality `Ω₂(2) = 4 / 3`, interfacing directly with
   `ExteriorFlux.exteriorFlux 1`), and certifies `A = 0` for `crossTrueKernel N`.
5. **Half-Integer Left-Open Right-Closed Winding (`balancedWinding`)**:
   Implements `ν_p = w_true + ρ_p` with `w_true ∈ ℤ` and `ρ_p ∈ (-1/2, 1/2] ∩ ℚ`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Horizon

open Valuation

/-! ### 1. Constructive Binomial Absorption, Chu--Vandermonde, and Catalan Numbers -/

private theorem sum_range_succ_head {R : Type*} [AddCommMonoid R] (g : ℕ → R) (n : ℕ) :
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
    rw [sum_range_succ_head, Finset.sum_range_succ]
    have h0 : d + 1 - 1 - 0 = d := by omega
    have hbody : (Finset.range d).sum (fun j => f (d + 1 - 1 - (j + 1))) =
        (Finset.range d).sum (fun j => f (d - 1 - j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      omega
    rw [h0, hbody, ih, add_comm]

private theorem natCast_sum_range (f : ℕ → ℕ) (n : ℕ) :
    (((Finset.range n).sum f : ℕ) : ℤ) = (Finset.range n).sum (fun k => (f k : ℤ)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, ih]

/-- Affine index reflection for `intervalSum`: sending `u ↦ S - u` maps `[a, b)` onto
`[S + 1 - b, S + 1 - a)` whenever `a ≤ b ≤ S + 1`. -/
theorem intervalSum_reflect (S a b : ℕ) (hab : a ≤ b) (hbS : b ≤ S + 1) (f : ℕ → ℚ) :
    intervalSum (fun u => f (S - u)) a b = intervalSum f (S + 1 - b) (S + 1 - a) := by
  by_cases hlt : a < b
  · unfold intervalSum
    have hlen : (S + 1 - a) - (S + 1 - b) = b - a := by omega
    rw [hlen, ← sum_range_rev_rat (fun j => f ((S + 1 - b) + j)) (b - a)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt := Finset.mem_range.mp hj
    dsimp only
    congr 1
    omega
  · have heq : a = b := by omega
    subst heq
    simp [intervalSum_self]

/-- Affine index reflection for `intIntervalSum`. -/
theorem intIntervalSum_reflect (S a b : ℕ) (hab : a ≤ b) (hbS : b ≤ S + 1) (f : ℕ → ℤ) :
    intIntervalSum (fun u => f (S - u)) a b = intIntervalSum f (S + 1 - b) (S + 1 - a) := by
  have hcast :
      ((intIntervalSum (fun u => f (S - u)) a b : ℤ) : ℚ) =
        ((intIntervalSum f (S + 1 - b) (S + 1 - a) : ℤ) : ℚ) := by
    rw [cast_intIntervalSum, cast_intIntervalSum]
    exact intervalSum_reflect S a b hab hbS (fun u => (f u : ℚ))
  exact_mod_cast hcast

/-- Factorial-free binomial absorption `(k + 1) C(n, k + 1) = (n - k) C(n, k)` for all `n, k`. -/
theorem choose_mul_succ_eq : (n k : ℕ) →
    (k + 1) * Nat.choose n (k + 1) = (n - k) * Nat.choose n k
  | 0, _ => by simp
  | _ + 1, 0 => by simp
  | n + 1, k + 1 => by
    by_cases hnk : n < k + 1
    · have h1 : Nat.choose (n + 1) (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h2 : n + 1 - (k + 1) = 0 := by omega
      rw [h1, h2, mul_zero, zero_mul]
    · have ih1 := choose_mul_succ_eq n k
      have ih2 := choose_mul_succ_eq n (k + 1)
      have hpas1 : Nat.choose (n + 1) (k + 2) =
          Nat.choose n (k + 1) + Nat.choose n (k + 2) := rfl
      have hpas2 : Nat.choose (n + 1) (k + 1) =
          Nat.choose n k + Nat.choose n (k + 1) := rfl
      rw [hpas1, hpas2]
      have hsplit : (k + 2) * (Nat.choose n (k + 1) + Nat.choose n (k + 2)) =
          (k + 1) * Nat.choose n (k + 1) +
            (Nat.choose n (k + 1) + (k + 2) * Nat.choose n (k + 2)) := by
        ring
      rw [hsplit, ih1, ih2]
      have h1 : 1 + (n - (k + 1)) = n - k := by omega
      have hcomb : Nat.choose n (k + 1) + (n - (k + 1)) * Nat.choose n (k + 1) =
          (n - k) * Nat.choose n (k + 1) := by
        calc
          Nat.choose n (k + 1) + (n - (k + 1)) * Nat.choose n (k + 1) =
              (1 + (n - (k + 1))) * Nat.choose n (k + 1) := by ring
          _ = (n - k) * Nat.choose n (k + 1) := by rw [h1]
      have hsub : n + 1 - (k + 1) = n - k := by omega
      rw [hcomb, hsub, mul_add]

/-- Step absorption `(k + 1) C(m + 1, k + 1) = (m + 1) C(m, k)` for all `m, k : ℕ`. -/
theorem succ_mul_choose_succ_eq : (m k : ℕ) →
    (k + 1) * Nat.choose (m + 1) (k + 1) = (m + 1) * Nat.choose m k
  | 0, 0 => by simp
  | 0, _ + 1 => by simp [Nat.choose]
  | m + 1, 0 => by simp
  | m + 1, k + 1 => by
    have ih1 := succ_mul_choose_succ_eq m k
    have ih2 := succ_mul_choose_succ_eq m (k + 1)
    have hpas1 : Nat.choose (m + 2) (k + 2) =
        Nat.choose (m + 1) (k + 1) + Nat.choose (m + 1) (k + 2) := rfl
    have hpas2 : Nat.choose (m + 1) (k + 1) =
        Nat.choose m k + Nat.choose m (k + 1) := rfl
    calc
      (k + 2) * Nat.choose (m + 2) (k + 2) =
          (k + 1) * Nat.choose (m + 1) (k + 1) + Nat.choose (m + 1) (k + 1) +
            (k + 2) * Nat.choose (m + 1) (k + 2) := by
        rw [hpas1]; ring
      _ = (m + 1) * Nat.choose m k + Nat.choose (m + 1) (k + 1) +
            (m + 1) * Nat.choose m (k + 1) := by
        rw [ih1, ih2]
      _ = (m + 1) * (Nat.choose m k + Nat.choose m (k + 1)) +
            Nat.choose (m + 1) (k + 1) := by
        ring
      _ = (m + 2) * Nat.choose (m + 1) (k + 1) := by
        rw [← hpas2]; ring

/-- **Narayana Determinant Identity**:
For every `0 ≤ k ≤ m`,
`(k + 1) * (C(m + 1, k + 1) C(m, k) - C(m + 1, k) C(m, k + 1)) = C(m + 1, k) C(m, k)`. -/
theorem narayana_det_mul_succ {m k : ℕ} (hkm : k ≤ m) :
    ((k + 1 : ℕ) : ℤ) *
      ((Nat.choose (m + 1) (k + 1) : ℤ) * (Nat.choose m k : ℤ) -
        (Nat.choose (m + 1) k : ℤ) * (Nat.choose m (k + 1) : ℤ)) =
      (Nat.choose (m + 1) k : ℤ) * (Nat.choose m k : ℤ) := by
  have h1 : ((k + 1 : ℕ) : ℤ) * (Nat.choose (m + 1) (k + 1) : ℤ) =
      ((m + 1 : ℕ) : ℤ) * (Nat.choose m k : ℤ) := by
    exact_mod_cast succ_mul_choose_succ_eq m k
  have h2 : ((k + 1 : ℕ) : ℤ) * (Nat.choose m (k + 1) : ℤ) =
      (((m - k : ℕ) : ℤ)) * (Nat.choose m k : ℤ) := by
    exact_mod_cast choose_mul_succ_eq m k
  have h3_nat : (m + 1 - k) * Nat.choose (m + 1) k = (m + 1) * Nat.choose m k := by
    rw [← choose_mul_succ_eq (m + 1) k, succ_mul_choose_succ_eq m k]
  have h3 : (((m + 1 - k : ℕ) : ℤ)) * (Nat.choose (m + 1) k : ℤ) =
      ((m + 1 : ℕ) : ℤ) * (Nat.choose m k : ℤ) := by
    exact_mod_cast h3_nat
  have hsub_diff : (((m + 1 - k : ℕ) : ℤ)) - (((m - k : ℕ) : ℤ)) = 1 := by omega
  calc
    ((k + 1 : ℕ) : ℤ) *
        ((Nat.choose (m + 1) (k + 1) : ℤ) * (Nat.choose m k : ℤ) -
          (Nat.choose (m + 1) k : ℤ) * (Nat.choose m (k + 1) : ℤ)) =
        (((k + 1 : ℕ) : ℤ) * (Nat.choose (m + 1) (k + 1) : ℤ)) * (Nat.choose m k : ℤ) -
          (Nat.choose (m + 1) k : ℤ) * (((k + 1 : ℕ) : ℤ) * (Nat.choose m (k + 1) : ℤ)) := by
      ring
    _ = (((m + 1 : ℕ) : ℤ) * (Nat.choose m k : ℤ)) * (Nat.choose m k : ℤ) -
          (Nat.choose (m + 1) k : ℤ) * ((((m - k : ℕ) : ℤ)) * (Nat.choose m k : ℤ)) := by
      rw [h1, h2]
    _ = ((((m + 1 - k : ℕ) : ℤ)) * (Nat.choose (m + 1) k : ℤ)) * (Nat.choose m k : ℤ) -
          (Nat.choose (m + 1) k : ℤ) * ((((m - k : ℕ) : ℤ)) * (Nat.choose m k : ℤ)) := by
      rw [h3]
    _ = ((((m + 1 - k : ℕ) : ℤ)) - (((m - k : ℕ) : ℤ))) *
          ((Nat.choose (m + 1) k : ℤ) * (Nat.choose m k : ℤ)) := by
      ring
    _ = (Nat.choose (m + 1) k : ℤ) * (Nat.choose m k : ℤ) := by
      rw [hsub_diff, one_mul]

/-- **Constructive Chu--Vandermonde Identity**:
For all `a, b, r : ℕ`, `∑_{j=0}^r C(a, j) C(b, r - j) = C(a + b, r)`. -/
theorem vandermonde_choose :
    (a b r : ℕ) →
    (Finset.range (r + 1)).sum (fun j => Nat.choose a j * Nat.choose b (r - j)) =
      Nat.choose (a + b) r
  | 0, b, r => by
    rw [sum_range_succ_head]
    have hzero :
        (Finset.range r).sum
          (fun j => Nat.choose 0 (j + 1) * Nat.choose b (r - (j + 1))) = 0 :=
      Finset.sum_eq_zero fun _ _ => by simp
    rw [hzero, add_zero, zero_add]
    simp
  | _ + 1, _, 0 => by simp
  | a + 1, b, r + 1 => by
    rw [sum_range_succ_head]
    have hsub : ∀ j, (r + 1) - (j + 1) = r - j := fun _ => Nat.succ_sub_succ r _
    have hsplit :
        (Finset.range (r + 1)).sum
            (fun j => Nat.choose (a + 1) (j + 1) * Nat.choose b (r + 1 - (j + 1))) =
          (Finset.range (r + 1)).sum (fun j => Nat.choose a j * Nat.choose b (r - j)) +
            (Finset.range (r + 1)).sum
              (fun j => Nat.choose a (j + 1) * Nat.choose b (r - j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpas : Nat.choose (a + 1) (j + 1) = Nat.choose a j + Nat.choose a (j + 1) := rfl
      rw [hpas, hsub j, add_mul]
    have hmerge :
        Nat.choose (a + 1) 0 * Nat.choose b (r + 1 - 0) +
            (Finset.range (r + 1)).sum
              (fun j => Nat.choose a (j + 1) * Nat.choose b (r - j)) =
          (Finset.range (r + 2)).sum
            (fun j => Nat.choose a j * Nat.choose b (r + 1 - j)) := by
      rw [sum_range_succ_head _ (r + 1)]
      simp only [Nat.choose_zero_right, Nat.sub_zero, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by rw [hsub j]
    rw [hsplit, add_left_comm, hmerge,
        vandermonde_choose a b r, vandermonde_choose a b (r + 1)]
    have hassoc : a + 1 + b = (a + b) + 1 := by omega
    rw [hassoc]
    exact (Nat.choose_succ_succ (a + b) r).symm

/-- Central binomial sum `2 * ∑_{k=0}^m C(m + 1, k) C(m, k) = C(2m + 2, m + 1)`. -/
theorem two_mul_sum_choose_succ_mul (m : ℕ) :
    2 * (Finset.range (m + 1)).sum (fun k => Nat.choose (m + 1) k * Nat.choose m k) =
      Nat.choose (2 * m + 2) (m + 1) := by
  have hconv :
      (Finset.range (m + 1)).sum (fun k => Nat.choose (m + 1) k * Nat.choose m k) =
        Nat.choose (2 * m + 1) m := by
    have hv := vandermonde_choose (m + 1) m m
    have hadd : (m + 1) + m = 2 * m + 1 := by omega
    rw [hadd] at hv
    rw [← hv]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.choose_symm hle]
  have hpas : Nat.choose (2 * m + 2) (m + 1) =
      Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) := rfl
  have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rw [← hsub, Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
  rw [hconv, hpas, hsym]
  omega

/-- Constructive `n`-th Catalan number `Cat(n) = C(2n, n) / (n + 1) ∈ ℕ`. -/
def catalanNat (n : ℕ) : ℕ :=
  Nat.choose (2 * n) n / (n + 1)

theorem succ_dvd_central_choose (n : ℕ) : (n + 1) ∣ Nat.choose (2 * n) n := by
  cases n with
  | zero => simp
  | succ m =>
    have habs := choose_mul_succ_eq (2 * m + 1) (m + 1)
    have hsub : 2 * m + 1 - (m + 1) = m := by omega
    rw [hsub] at habs
    have hle : Nat.choose (2 * m + 1) (m + 2) ≤ Nat.choose (2 * m + 1) (m + 1) := by
      have hm_le : m * Nat.choose (2 * m + 1) (m + 1) ≤
          (m + 2) * Nat.choose (2 * m + 1) (m + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [← habs] at hm_le
      exact Nat.le_of_mul_le_mul_left hm_le (by omega)
    refine ⟨Nat.choose (2 * m + 1) (m + 1) - Nat.choose (2 * m + 1) (m + 2), ?_⟩
    rw [Nat.mul_sub, habs, ← Nat.sub_mul]
    have h2 : m + 2 - m = 2 := by omega
    have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
    have hpas : Nat.choose (2 * m + 2) (m + 1) =
        Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) := rfl
    have hsym : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
      have hs : 2 * m + 1 - m = m + 1 := by omega
      rw [← hs, Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
    rw [h2, h2m, hpas, hsym]
    omega

theorem succ_mul_catalanNat (n : ℕ) :
    (n + 1) * catalanNat n = Nat.choose (2 * n) n :=
  Nat.mul_div_cancel' (succ_dvd_central_choose n)

theorem catalanNat_pos (n : ℕ) : 0 < catalanNat n := by
  have hpos : 0 < Nat.choose (2 * n) n := Nat.choose_pos (by omega)
  rw [← succ_mul_catalanNat n] at hpos
  rcases Nat.eq_zero_or_pos (catalanNat n) with h0 | hp
  · rw [h0, mul_zero] at hpos; omega
  · exact hp

/-- Alternating binomial sum vanishes for every `d ≥ 1`: `∑_{j=0}^d (-1)^j C(d, j) = 0`. -/
theorem alternating_choose_sum_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    (Finset.range (d + 1)).sum (fun j => ((-1 : ℤ) ^ j) * (Nat.choose d j : ℤ)) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm 1 m]
  clear hd
  rw [sum_range_succ_head]
  have hpas :
      (Finset.range (m + 1)).sum
          (fun j => ((-1 : ℤ) ^ (j + 1)) * (Nat.choose (m + 1) (j + 1) : ℤ)) =
        (Finset.range (m + 1)).sum
            (fun j => ((-1 : ℤ) ^ (j + 1)) * (Nat.choose m (j + 1) : ℤ)) -
          (Finset.range (m + 1)).sum (fun j => ((-1 : ℤ) ^ j) * (Nat.choose m j : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc : Nat.choose (m + 1) (j + 1) = Nat.choose m j + Nat.choose m (j + 1) := rfl
    rw [hc, pow_succ]
    push_cast
    ring
  have htele :
      ((-1 : ℤ) ^ 0) * (Nat.choose (m + 1) 0 : ℤ) +
          (Finset.range (m + 1)).sum
            (fun j => ((-1 : ℤ) ^ (j + 1)) * (Nat.choose m (j + 1) : ℤ)) =
        (Finset.range (m + 1)).sum (fun j => ((-1 : ℤ) ^ j) * (Nat.choose m j : ℤ)) := by
    have hfull := sum_range_succ_head (fun j => ((-1 : ℤ) ^ j) * (Nat.choose m j : ℤ)) (m + 1)
    rw [Finset.sum_range_succ] at hfull
    have h0 : Nat.choose m (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h0] at hfull
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero,
      mul_zero, add_zero] at hfull ⊢
    exact hfull.symm
  linarith [hpas, htele]

/-! ### 2. 1D Binomial Wavepackets & 2D Clifford Channels (`W_+`, `W_-`, `W_step`) -/

/-- Shifted alternating binomial wavepacket of degree `deg` starting at `lo`:
`w(x) = (-1)^(x - lo) C(deg, x - lo)` on `[lo, lo + deg]` (`0` outside). -/
def binomWave (deg lo x : ℕ) : ℤ :=
  if lo ≤ x ∧ x ≤ lo + deg then
    ((-1 : ℤ) ^ (x - lo)) * (Nat.choose deg (x - lo) : ℤ)
  else
    0

/-- Primary wavepacket `u ≡ u_{N-1}` supported on `[N, 2N - 1]`. -/
def binomWaveU (N : ℕ) : ℕ → ℤ :=
  binomWave (N - 1) N

/-- Adjacent wavepacket `v ≡ u_{N-2}` supported on `[N, 2N - 2]`. -/
def binomWaveV (N : ℕ) : ℕ → ℤ :=
  binomWave (N - 2) N

/-- **Commutative Channel `W_+ = {u_{N-1}, u_{N-2}}`** supported on `[N, 2N - 1]²`. -/
def commStateWPlus (N : ℕ) : Kernel2D :=
  commKernel (binomWaveU N) (binomWaveV N)

/-- **Skew-Symmetric Bivector `W_- = [u_{N-1}, u_{N-2}]`** supported on `[N, 2N - 1]²`. -/
def bivectorWMinus (N : ℕ) : Kernel2D :=
  anticommKernel (binomWaveU N) (binomWaveV N)

/-- **Single-Step Antisymmetric Channel `W_step = 𝒯₋ W_-`** supported on `[N, 2N]²`. -/
def stepStateW (N : ℕ) : Kernel2D :=
  stepAntisym (bivectorWMinus N)

theorem isSymmetric_commStateWPlus (N : ℕ) : IsSymmetric (commStateWPlus N) :=
  isSymmetric_commKernel _ _

theorem isSkewSymmetric_bivectorWMinus (N : ℕ) : IsSkewSymmetric (bivectorWMinus N) :=
  isSkewSymmetric_anticommKernel _ _

theorem isSymmetric_stepStateW (N : ℕ) : IsSymmetric (stepStateW N) :=
  isSymmetric_stepAntisym (isSkewSymmetric_bivectorWMinus N)

theorem supportedOn_bivectorWMinus {N : ℕ} (hN : 1 ≤ N) :
    SupportedOn (bivectorWMinus N) N (2 * N - 1) := by
  intro x w hout
  unfold bivectorWMinus anticommKernel binomWaveU binomWaveV binomWave
  rcases hout with hxlo | hxhi | hwlo | hwhi
  · have h1 : ¬ (N ≤ x ∧ x ≤ N + (N - 1)) := by omega
    have h2 : ¬ (N ≤ x ∧ x ≤ N + (N - 2)) := by omega
    simp [h1, h2]
  · have h1 : ¬ (N ≤ x ∧ x ≤ N + (N - 1)) := by omega
    have h2 : ¬ (N ≤ x ∧ x ≤ N + (N - 2)) := by omega
    simp [h1, h2]
  · have h1 : ¬ (N ≤ w ∧ w ≤ N + (N - 1)) := by omega
    have h2 : ¬ (N ≤ w ∧ w ≤ N + (N - 2)) := by omega
    simp [h1, h2]
  · have h1 : ¬ (N ≤ w ∧ w ≤ N + (N - 1)) := by omega
    have h2 : ¬ (N ≤ w ∧ w ≤ N + (N - 2)) := by omega
    simp [h1, h2]

theorem supportedOn_stepStateW {N : ℕ} (hN : 1 ≤ N) :
    SupportedOn (stepStateW N) N (2 * N) := by
  have h2N : (2 * N - 1) + 1 = 2 * N := by omega
  rw [← h2N]
  exact supportedOn_stepAntisym (supportedOn_bivectorWMinus hN)

theorem totalMass_stepStateW_eq_zero {N : ℕ} (hN : 1 ≤ N) :
    totalMass (stepStateW N) N (2 * N) = 0 := by
  have h2N : (2 * N - 1) + 1 = 2 * N := by omega
  unfold stepStateW
  rw [← h2N]
  exact totalMass_stepAntisym_eq_zero (supportedOn_bivectorWMinus hN)

/-- Exact zero sum of `binomWaveU N` across `[N, 2N]` for `N ≥ 2`. -/
theorem sum_binomWaveU_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    intIntervalSum (binomWaveU N) N (2 * N + 1) = 0 := by
  have hlast : binomWaveU N (2 * N) = 0 := by
    unfold binomWaveU binomWave
    have h : ¬ (N ≤ 2 * N ∧ 2 * N ≤ N + (N - 1)) := by omega
    simp [h]
  rw [intIntervalSum_succ_right (b := 2 * N) (by omega), hlast, add_zero]
  unfold intIntervalSum binomWaveU binomWave
  have hlen : 2 * N - N = (N - 1) + 1 := by omega
  rw [hlen]
  have hcongr :
      (Finset.range ((N - 1) + 1)).sum
          (fun j =>
            if N ≤ N + j ∧ N + j ≤ N + (N - 1) then
              ((-1 : ℤ) ^ (N + j - N)) * (Nat.choose (N - 1) (N + j - N) : ℤ)
            else 0) =
        (Finset.range ((N - 1) + 1)).sum
          (fun j => ((-1 : ℤ) ^ j) * (Nat.choose (N - 1) j : ℤ)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt := Finset.mem_range.mp hj
    have hcond : N ≤ N + j ∧ N + j ≤ N + (N - 1) := by omega
    have hsub : N + j - N = j := by omega
    simp only [hcond, and_self, ↓reduceIte, hsub]
  rw [hcongr]
  exact alternating_choose_sum_eq_zero (by omega : 1 ≤ N - 1)

/-- **Zero Total Mass of `W_+`**: `totalMass (commStateWPlus N) N (2 * N) = 0` for `N ≥ 2`. -/
theorem totalMass_commStateWPlus_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    totalMass (commStateWPlus N) N (2 * N) = 0 := by
  let U := intIntervalSum (binomWaveU N) N (2 * N + 1)
  let V := intIntervalSum (binomWaveV N) N (2 * N + 1)
  have hU0 : U = 0 := sum_binomWaveU_eq_zero hN
  unfold totalMass commStateWPlus commKernel
  have hinner : ∀ x : ℕ,
      intIntervalSum
          (fun w => binomWaveU N x * binomWaveV N w + binomWaveU N w * binomWaveV N x)
          N (2 * N + 1) =
        binomWaveU N x * V + binomWaveV N x * U := by
    intro x
    rw [intIntervalSum_add_distrib]
    have h1 :
        intIntervalSum (fun w => binomWaveU N x * binomWaveV N w) N (2 * N + 1) =
          binomWaveU N x * V := by
      unfold V intIntervalSum
      rw [Finset.mul_sum]
    have h2 :
        intIntervalSum (fun w => binomWaveU N w * binomWaveV N x) N (2 * N + 1) =
          binomWaveV N x * U := by
      unfold U intIntervalSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      ring
    rw [h1, h2]
  have houter :
      intIntervalSum (fun x => binomWaveU N x * V + binomWaveV N x * U) N (2 * N + 1) =
        U * V + V * U := by
    rw [intIntervalSum_add_distrib]
    have h1 : intIntervalSum (fun x => binomWaveU N x * V) N (2 * N + 1) = U * V := by
      unfold U intIntervalSum
      rw [Finset.sum_mul]
    have h2 : intIntervalSum (fun x => binomWaveV N x * U) N (2 * N + 1) = V * U := by
      unfold V intIntervalSum
      rw [Finset.sum_mul]
    rw [h1, h2]
  have hcongr :
      intIntervalSum
          (fun x =>
            intIntervalSum
              (fun w => binomWaveU N x * binomWaveV N w + binomWaveU N w * binomWaveV N x)
              N (2 * N + 1))
          N (2 * N + 1) =
        intIntervalSum (fun x => binomWaveU N x * V + binomWaveV N x * U) N (2 * N + 1) :=
    intIntervalSum_congr_local fun x _ _ => hinner x
  rw [hcongr, houter, hU0]
  ring

/-- Explicit diagonal values of `commStateWPlus N`. -/
theorem diagCharge_commStateWPlus {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N - 2) :
    diagCharge (commStateWPlus N) (N + k) =
      2 * (Nat.choose (N - 1) k : ℤ) * (Nat.choose (N - 2) k : ℤ) := by
  unfold diagCharge commStateWPlus commKernel binomWaveU binomWaveV binomWave
  have h1 : N ≤ N + k ∧ N + k ≤ N + (N - 1) := by omega
  have h2 : N ≤ N + k ∧ N + k ≤ N + (N - 2) := by omega
  have hsub : N + k - N = k := by omega
  simp only [h1, h2, and_self, ↓reduceIte, hsub]
  have hsign : ((-1 : ℤ) ^ k) * ((-1 : ℤ) ^ k) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    ((-1 : ℤ) ^ k * (Nat.choose (N - 1) k : ℤ)) *
        ((-1 : ℤ) ^ k * (Nat.choose (N - 2) k : ℤ)) +
      ((-1 : ℤ) ^ k * (Nat.choose (N - 1) k : ℤ)) *
        ((-1 : ℤ) ^ k * (Nat.choose (N - 2) k : ℤ)) =
      2 * (((-1 : ℤ) ^ k) * ((-1 : ℤ) ^ k)) *
        (Nat.choose (N - 1) k : ℤ) * (Nat.choose (N - 2) k : ℤ) := by ring
    _ = 2 * (Nat.choose (N - 1) k : ℤ) * (Nat.choose (N - 2) k : ℤ) := by
      rw [hsign]; ring

theorem diagCharge_commStateWPlus_eq_zero_of_gt {N x : ℕ} (hx : N + (N - 2) < x) :
    diagCharge (commStateWPlus N) x = 0 := by
  unfold diagCharge commStateWPlus commKernel binomWaveV binomWave
  have hv : ¬ (N ≤ x ∧ x ≤ N + (N - 2)) := by omega
  simp [hv]

/-- **Total Charge of Commutative Channel `W_+`**:
For every `N ≥ 2`, `A(W_+) = C(2N - 2, N - 1)`. -/
theorem gammaCharge_commStateWPlus {N : ℕ} (hN : 2 ≤ N) :
    gammaCharge (commStateWPlus N) N (2 * N) = (Nat.choose (2 * N - 2) (N - 1) : ℤ) := by
  let m := N - 2
  have hm1 : m + 1 = N - 1 := by omega
  have h2m : 2 * m + 2 = 2 * N - 2 := by omega
  unfold gammaCharge
  have hp1 : diagCharge (commStateWPlus N) (2 * N) = 0 :=
    diagCharge_commStateWPlus_eq_zero_of_gt (by omega)
  have hp2 : diagCharge (commStateWPlus N) (2 * N - 1) = 0 :=
    diagCharge_commStateWPlus_eq_zero_of_gt (by omega)
  rw [intIntervalSum_succ_right (b := 2 * N) (by omega), hp1, add_zero]
  have hhi : 2 * N = (2 * N - 1) + 1 := by omega
  conv_lhs => rw [hhi]
  rw [intIntervalSum_succ_right (b := 2 * N - 1) (by omega), hp2, add_zero]
  unfold intIntervalSum
  have hlen : 2 * N - 1 - N = m + 1 := by omega
  rw [hlen]
  have hsum :
      (Finset.range (m + 1)).sum (fun k => diagCharge (commStateWPlus N) (N + k)) =
        ((2 * (Finset.range (m + 1)).sum
          (fun k => Nat.choose (m + 1) k * Nat.choose m k) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, natCast_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ N - 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [diagCharge_commStateWPlus hN hk_le, ← hm1]
    push_cast
    ring
  rw [hsum, two_mul_sum_choose_succ_mul m, h2m, hm1]

/-- Boundary vanishing of `D_step` at `x = N` and `x = 2N`. -/
theorem diagCharge_stepStateW_at_N {N : ℕ} (hN : 1 ≤ N) :
    diagCharge (stepStateW N) N = 0 :=
  stepAntisym_diag_at_lo (supportedOn_bivectorWMinus hN)

theorem diagCharge_stepStateW_at_twoN {N : ℕ} (hN : 1 ≤ N) :
    diagCharge (stepStateW N) (2 * N) = 0 := by
  unfold diagCharge stepStateW
  rw [stepAntisym_diag_pos (isSkewSymmetric_bivectorWMinus N) (by omega : 0 < 2 * N)]
  have h0 : bivectorWMinus N (2 * N) (2 * N - 1) = 0 :=
    supportedOn_bivectorWMinus hN (2 * N) (2 * N - 1) (Or.inr (Or.inl (by omega)))
  rw [h0, mul_zero]

/-- Explicit interior Narayana formula for `diagCharge (stepStateW N) (N + k + 1)`
(`0 ≤ k ≤ N - 2`). -/
theorem diagCharge_stepStateW_interior {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N - 2) :
    diagCharge (stepStateW N) (N + k + 1) =
      2 * ((Nat.choose (N - 1) (k + 1) : ℤ) * (Nat.choose (N - 2) k : ℤ) -
        (Nat.choose (N - 1) k : ℤ) * (Nat.choose (N - 2) (k + 1) : ℤ)) := by
  unfold diagCharge stepStateW
  rw [stepAntisym_diag_pos (isSkewSymmetric_bivectorWMinus N) (by omega : 0 < N + k + 1)]
  have hsub1 : N + k + 1 - 1 = N + k := by omega
  rw [hsub1]
  unfold bivectorWMinus anticommKernel binomWaveU binomWaveV binomWave
  have hu1 : N ≤ N + k + 1 ∧ N + k + 1 ≤ N + (N - 1) := by omega
  have hu0 : N ≤ N + k ∧ N + k ≤ N + (N - 1) := by omega
  have hv0 : N ≤ N + k ∧ N + k ≤ N + (N - 2) := by omega
  have hs1 : N + k + 1 - N = k + 1 := by omega
  have hs0 : N + k - N = k := by omega
  have hsign : ((-1 : ℤ) ^ (k + 1)) * ((-1 : ℤ) ^ k) = -1 := by
    rw [pow_succ, mul_right_comm, ← pow_add, ← two_mul, pow_mul]
    norm_num
  have hsign' : ((-1 : ℤ) ^ k) * ((-1 : ℤ) ^ (k + 1)) = -1 := by
    rw [mul_comm, hsign]
  by_cases hkm : k + 1 ≤ N - 2
  · have hv1 : N ≤ N + k + 1 ∧ N + k + 1 ≤ N + (N - 2) := by omega
    simp only [hu1, hu0, hv0, hv1, and_self, ↓reduceIte, hs1, hs0]
    calc
      -2 * (((-1 : ℤ) ^ (k + 1) * (Nat.choose (N - 1) (k + 1) : ℤ)) *
            ((-1 : ℤ) ^ k * (Nat.choose (N - 2) k : ℤ)) -
          ((-1 : ℤ) ^ k * (Nat.choose (N - 1) k : ℤ)) *
            ((-1 : ℤ) ^ (k + 1) * (Nat.choose (N - 2) (k + 1) : ℤ))) =
        -2 * ((((-1 : ℤ) ^ (k + 1)) * ((-1 : ℤ) ^ k)) *
            (Nat.choose (N - 1) (k + 1) : ℤ) * (Nat.choose (N - 2) k : ℤ) -
          (((-1 : ℤ) ^ k) * ((-1 : ℤ) ^ (k + 1))) *
            (Nat.choose (N - 1) k : ℤ) * (Nat.choose (N - 2) (k + 1) : ℤ)) := by ring
      _ = 2 * ((Nat.choose (N - 1) (k + 1) : ℤ) * (Nat.choose (N - 2) k : ℤ) -
            (Nat.choose (N - 1) k : ℤ) * (Nat.choose (N - 2) (k + 1) : ℤ)) := by
        rw [hsign, hsign']; ring
  · have hv1 : ¬ (N + k + 1 ≤ N + (N - 2)) := by omega
    have hch0 : Nat.choose (N - 2) (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp only [hu1, hu0, hv0, hv1, and_self, and_false, ↓reduceIte, hs1, hs0, hch0,
      Nat.cast_zero, mul_zero, sub_zero]
    calc
      -2 * (((-1 : ℤ) ^ (k + 1) * (Nat.choose (N - 1) (k + 1) : ℤ)) *
          ((-1 : ℤ) ^ k * (Nat.choose (N - 2) k : ℤ))) =
        -2 * ((((-1 : ℤ) ^ (k + 1)) * ((-1 : ℤ) ^ k)) *
          (Nat.choose (N - 1) (k + 1) : ℤ) * (Nat.choose (N - 2) k : ℤ)) := by ring
      _ = 2 * ((Nat.choose (N - 1) (k + 1) : ℤ) * (Nat.choose (N - 2) k : ℤ)) := by
        rw [hsign]; ring

/-- **Exact Diagonal Ladder Lock**:
For all `N ≥ 2` and `0 ≤ k ≤ N - 2`,
`(k + 1) * D_step(N + k + 1) = D_+(N + k)`. -/
theorem succ_mul_diagCharge_stepStateW {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N - 2) :
    ((k + 1 : ℕ) : ℤ) * diagCharge (stepStateW N) (N + k + 1) =
      diagCharge (commStateWPlus N) (N + k) := by
  let m := N - 2
  have hm1 : m + 1 = N - 1 := by omega
  have hkm : k ≤ m := hk
  have hnar := narayana_det_mul_succ hkm
  rw [hm1] at hnar
  rw [diagCharge_stepStateW_interior hN hk, diagCharge_commStateWPlus hN hk]
  calc
    ((k + 1 : ℕ) : ℤ) *
        (2 * ((Nat.choose (N - 1) (k + 1) : ℤ) * (Nat.choose (N - 2) k : ℤ) -
          (Nat.choose (N - 1) k : ℤ) * (Nat.choose (N - 2) (k + 1) : ℤ))) =
      2 * (((k + 1 : ℕ) : ℤ) *
        ((Nat.choose (N - 1) (k + 1) : ℤ) * (Nat.choose (N - 2) k : ℤ) -
          (Nat.choose (N - 1) k : ℤ) * (Nat.choose (N - 2) (k + 1) : ℤ))) := by ring
    _ = 2 * ((Nat.choose (N - 1) k : ℤ) * (Nat.choose (N - 2) k : ℤ)) := by
      rw [hnar]
    _ = 2 * (Nat.choose (N - 1) k : ℤ) * (Nat.choose (N - 2) k : ℤ) := by ring

/-- **Strict Positivity of Interior Narayana Diagonal Charges**:
For all `N ≥ 2` and `x ∈ [N + 1, 2N - 1]`, `0 < D_step(x)`. -/
theorem diagCharge_stepStateW_pos {N x : ℕ} (hN : 2 ≤ N)
    (hx1 : N + 1 ≤ x) (hx2 : x ≤ 2 * N - 1) :
    0 < diagCharge (stepStateW N) x := by
  let k := x - (N + 1)
  have hxk : x = N + k + 1 := by omega
  have hk : k ≤ N - 2 := by omega
  rw [hxk]
  have hlock := succ_mul_diagCharge_stepStateW hN hk
  have hc1 : 0 < Nat.choose (N - 1) k := Nat.choose_pos (by omega)
  have hc2 : 0 < Nat.choose (N - 2) k := Nat.choose_pos hk
  have hrhs_pos : 0 < diagCharge (commStateWPlus N) (N + k) := by
    rw [diagCharge_commStateWPlus hN hk]
    positivity
  rw [← hlock] at hrhs_pos
  by_cases hpos : 0 < diagCharge (stepStateW N) (N + k + 1)
  · exact hpos
  · exfalso
    have hle : diagCharge (stepStateW N) (N + k + 1) ≤ 0 := by omega
    have hnonpos : ((k + 1 : ℕ) : ℤ) * diagCharge (stepStateW N) (N + k + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) hle
    omega

theorem diagCharge_stepStateW_nonneg {N x : ℕ} (hN : 2 ≤ N)
    (hx1 : N ≤ x) (hx2 : x ≤ 2 * N) :
    0 ≤ diagCharge (stepStateW N) x := by
  by_cases hlo : x = N
  · subst hlo; rw [diagCharge_stepStateW_at_N (by omega)]
  · by_cases hhi : x = 2 * N
    · subst hhi; rw [diagCharge_stepStateW_at_twoN (by omega)]
    · exact le_of_lt (diagCharge_stepStateW_pos hN (by omega) (by omega))

/-- Exact boundary value `D_step(2N - 1) = 2` for `N ≥ 2`. -/
theorem diagCharge_stepStateW_at_twoN_sub_one {N : ℕ} (hN : 2 ≤ N) :
    diagCharge (stepStateW N) (2 * N - 1) = 2 := by
  have hidx : 2 * N - 1 = N + (N - 2) + 1 := by omega
  rw [hidx, diagCharge_stepStateW_interior hN (Nat.le_refl _)]
  have hc1 : Nat.choose (N - 1) (N - 2 + 1) = 1 := by
    have h : N - 2 + 1 = N - 1 := by omega
    rw [h, Nat.choose_self]
  have hc2 : Nat.choose (N - 2) (N - 2) = 1 := Nat.choose_self (N - 2)
  have hc3 : Nat.choose (N - 2) (N - 2 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  rw [hc1, hc2, hc3]
  norm_num

/-! ### 3. Reflection Symmetry, Catalan Emergence, Cut Palindrome, and Even-Cut `G₂` -/

/-- Exact backward-difference relation `u_{N-1}(x) = u_{N-2}(x) - u_{N-2}(x - 1)` for `N ≥ 2`. -/
theorem binomWaveU_eq_sub_binomWaveV {N : ℕ} (hN : 2 ≤ N) (x : ℕ) :
    binomWaveU N x = binomWaveV N x - binomWaveV N (x - 1) := by
  unfold binomWaveU binomWaveV binomWave
  by_cases hxlo : x < N
  · have h1 : ¬ (N ≤ x ∧ x ≤ N + (N - 1)) := by omega
    have h2 : ¬ (N ≤ x ∧ x ≤ N + (N - 2)) := by omega
    have h3 : ¬ (N ≤ x - 1 ∧ x - 1 ≤ N + (N - 2)) := by omega
    simp only [h1, h2, h3, ↓reduceIte, sub_self]
  · by_cases hxeqN : x = N
    · subst hxeqN
      have h1 : x ≤ x ∧ x ≤ x + (x - 1) := by omega
      have h2 : x ≤ x ∧ x ≤ x + (x - 2) := by omega
      have h3 : ¬ (x ≤ x - 1 ∧ x - 1 ≤ x + (x - 2)) := by omega
      simp only [h1, h2, h3, ↓reduceIte, Nat.sub_self, pow_zero, Nat.choose_zero_right,
        Nat.cast_one, mul_one, sub_zero]
    · by_cases hxmid : x ≤ 2 * N - 2
      · have h1 : N ≤ x ∧ x ≤ N + (N - 1) := by omega
        have h2 : N ≤ x ∧ x ≤ N + (N - 2) := by omega
        have h3 : N ≤ x - 1 ∧ x - 1 ≤ N + (N - 2) := by omega
        simp only [h1, h2, h3, and_self, ↓reduceIte]
        let j := x - N
        have hj1 : 1 ≤ j := by omega
        have hsub_pred : x - 1 - N = j - 1 := by omega
        have hj_succ : (j - 1) + 1 = j := by omega
        have hm_succ : (N - 2) + 1 = N - 1 := by omega
        change ((-1 : ℤ) ^ j) * (Nat.choose (N - 1) j : ℤ) =
          ((-1 : ℤ) ^ j) * (Nat.choose (N - 2) j : ℤ) -
            ((-1 : ℤ) ^ (x - 1 - N)) * (Nat.choose (N - 2) (x - 1 - N) : ℤ)
        rw [hsub_pred, ← hj_succ, ← hm_succ]
        have hpas : Nat.choose (N - 2 + 1) (j - 1 + 1) =
            Nat.choose (N - 2) (j - 1) + Nat.choose (N - 2) (j - 1 + 1) := rfl
        rw [hpas, pow_succ]
        push_cast
        ring
      · by_cases hxlast : x = 2 * N - 1
        · subst hxlast
          have h1 : N ≤ 2 * N - 1 ∧ 2 * N - 1 ≤ N + (N - 1) := by omega
          have h2 : ¬ (2 * N - 1 ≤ N + (N - 2)) := by omega
          have h3 : N ≤ 2 * N - 1 - 1 ∧ 2 * N - 1 - 1 ≤ N + (N - 2) := by omega
          have hs1 : 2 * N - 1 - N = (N - 2) + 1 := by omega
          have hs2 : 2 * N - 1 - 1 - N = N - 2 := by omega
          have hc1 : Nat.choose (N - 1) ((N - 2) + 1) = 1 := by
            have h : N - 1 = (N - 2) + 1 := by omega
            rw [h, Nat.choose_self]
          simp only [h1, h2, h3, and_self, and_false, ↓reduceIte, hs1, hs2, hc1, Nat.choose_self,
          Nat.cast_one, mul_one, zero_sub, pow_succ]
          ring
        · have h1 : ¬ (N ≤ x ∧ x ≤ N + (N - 1)) := by omega
          have h2 : ¬ (N ≤ x ∧ x ≤ N + (N - 2)) := by omega
          have h3 : ¬ (N ≤ x - 1 ∧ x - 1 ≤ N + (N - 2)) := by omega
          simp only [h1, h2, h3, ↓reduceIte, sub_self]

/-- Pure `v`-representation of `W_-`: `W_-(x, w) = v(x) v(w - 1) - v(x - 1) v(w)`. -/
theorem bivectorWMinus_eq_v_det {N : ℕ} (hN : 2 ≤ N) (x w : ℕ) :
    bivectorWMinus N x w =
      binomWaveV N x * binomWaveV N (w - 1) - binomWaveV N (x - 1) * binomWaveV N w := by
  unfold bivectorWMinus anticommKernel
  rw [binomWaveU_eq_sub_binomWaveV hN x, binomWaveU_eq_sub_binomWaveV hN w]
  ring

/-- Reflection identity for `binomWave deg lo` under `z ↦ 2 * lo + deg - z`. -/
theorem binomWave_reflect (deg lo z : ℕ) (hz : z ≤ 2 * lo + deg) :
    binomWave deg lo (2 * lo + deg - z) = ((-1 : ℤ) ^ deg) * binomWave deg lo z := by
  unfold binomWave
  by_cases hcond : lo ≤ z ∧ z ≤ lo + deg
  · have hcond' : lo ≤ 2 * lo + deg - z ∧ 2 * lo + deg - z ≤ lo + deg := by omega
    simp only [hcond, hcond', and_self, ↓reduceIte]
    let j := z - lo
    have hj_le : j ≤ deg := by omega
    have hsub : 2 * lo + deg - z - lo = deg - j := by omega
    change ((-1 : ℤ) ^ (2 * lo + deg - z - lo)) *
        (Nat.choose deg (2 * lo + deg - z - lo) : ℤ) =
      ((-1 : ℤ) ^ deg) * (((-1 : ℤ) ^ j) * (Nat.choose deg j : ℤ))
    rw [hsub, Nat.choose_symm hj_le]
    have hdeg : deg = (deg - j) + j := by omega
    have hpow : ((-1 : ℤ) ^ deg) * ((-1 : ℤ) ^ j) = (-1 : ℤ) ^ (deg - j) := by
      conv_lhs => rw [hdeg]
      rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [← mul_assoc, hpow]
  · have hcond' : ¬ (lo ≤ 2 * lo + deg - z ∧ 2 * lo + deg - z ≤ lo + deg) := by omega
    simp only [hcond, hcond', ↓reduceIte, mul_zero]

theorem bivectorWMinus_reflect {N a b : ℕ} (hN : 2 ≤ N)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 3 * N - 2) (hb1 : 1 ≤ b) (hb2 : b ≤ 3 * N - 2) :
    bivectorWMinus N (3 * N - 1 - a) (3 * N - 1 - b) = -bivectorWMinus N a b := by
  let m := N - 2
  rw [bivectorWMinus_eq_v_det hN (3 * N - 1 - a) (3 * N - 1 - b),
      bivectorWMinus_eq_v_det hN a b]
  unfold binomWaveV
  have idx1 : 3 * N - 1 - a = 2 * N + m - (a - 1) := by omega
  have idx2 : 3 * N - 1 - a - 1 = 2 * N + m - a := by omega
  have idx3 : 3 * N - 1 - b = 2 * N + m - (b - 1) := by omega
  have idx4 : 3 * N - 1 - b - 1 = 2 * N + m - b := by omega
  rw [idx2, idx1, idx4, idx3,
    binomWave_reflect m N (a - 1) (by omega),
    binomWave_reflect m N a (by omega),
    binomWave_reflect m N (b - 1) (by omega),
    binomWave_reflect m N b (by omega)]
  have hsign : ((-1 : ℤ) ^ m) * ((-1 : ℤ) ^ m) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    ((-1 : ℤ) ^ m * binomWave m N (a - 1)) * ((-1 : ℤ) ^ m * binomWave m N b) -
        ((-1 : ℤ) ^ m * binomWave m N a) * ((-1 : ℤ) ^ m * binomWave m N (b - 1)) =
      (((-1 : ℤ) ^ m) * ((-1 : ℤ) ^ m)) *
        (binomWave m N (a - 1) * binomWave m N b -
          binomWave m N a * binomWave m N (b - 1)) := by ring
    _ = -(binomWave m N a * binomWave m N (b - 1) -
          binomWave m N (a - 1) * binomWave m N b) := by
      rw [hsign]; ring

/-- **Exact Anti-Diagonal Reflection Symmetry of `W_step`**:
For all `N ≥ 2` and `x, w ∈ [N, 2N]`, `W_step(3N - x, 3N - w) = W_step(x, w)`. -/
theorem stepStateW_reflect {N x w : ℕ} (hN : 2 ≤ N)
    (hx1 : N ≤ x) (hx2 : x ≤ 2 * N) (hw1 : N ≤ w) (hw2 : w ≤ 2 * N) :
    stepStateW N (3 * N - x) (3 * N - w) = stepStateW N x w := by
  unfold stepStateW stepAntisym
  have hp1 : 0 < 3 * N - x := by omega
  have hp2 : 0 < 3 * N - w := by omega
  have hp3 : 0 < x := by omega
  have hp4 : 0 < w := by omega
  simp only [hp1, hp2, hp3, hp4, ↓reduceIte]
  have i1 : 3 * N - x - 1 = 3 * N - 1 - x := by omega
  have i2 : 3 * N - w = 3 * N - 1 - (w - 1) := by omega
  have i3 : 3 * N - x = 3 * N - 1 - (x - 1) := by omega
  have i4 : 3 * N - w - 1 = 3 * N - 1 - w := by omega
  rw [i1, i4, i2, i3,
    bivectorWMinus_reflect hN (by omega) (by omega) (by omega) (by omega),
    bivectorWMinus_reflect hN (by omega) (by omega) (by omega) (by omega)]
  ring

/-- Diagonal palindrome `D_step(3N - x) = D_step(x)` on `[N, 2N]`. -/
theorem diagCharge_stepStateW_reflect {N x : ℕ} (hN : 2 ≤ N)
    (hx1 : N ≤ x) (hx2 : x ≤ 2 * N) :
    diagCharge (stepStateW N) (3 * N - x) = diagCharge (stepStateW N) x :=
  stepStateW_reflect hN hx1 hx2 hx1 hx2

/-- **Exact Charge Ratio Law**: `2 * A(W_+) = N * A(W_step)` for every `N ≥ 2`. -/
theorem two_mul_gammaCharge_commStateWPlus_eq {N : ℕ} (hN : 2 ≤ N) :
    2 * gammaCharge (commStateWPlus N) N (2 * N) =
      (N : ℤ) * gammaCharge (stepStateW N) N (2 * N) := by
  have hplus :
      gammaCharge (commStateWPlus N) N (2 * N) =
        intIntervalSum (fun j => (j : ℤ) * diagCharge (stepStateW N) (N + j)) 1 N := by
    unfold gammaCharge
    have hp1 : diagCharge (commStateWPlus N) (2 * N) = 0 :=
      diagCharge_commStateWPlus_eq_zero_of_gt (by omega)
    have hp2 : diagCharge (commStateWPlus N) (2 * N - 1) = 0 :=
      diagCharge_commStateWPlus_eq_zero_of_gt (by omega)
    rw [intIntervalSum_succ_right (b := 2 * N) (by omega), hp1, add_zero]
    have hhi : 2 * N = (2 * N - 1) + 1 := by omega
    rw [hhi, intIntervalSum_succ_right (b := 2 * N - 1) (by omega), hp2, add_zero]
    unfold intIntervalSum
    have hlen1 : 2 * N - 1 - N = N - 1 := by omega
    rw [hlen1]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ N - 2 := by
      have := Finset.mem_range.mp hk; omega
    have hlock := (succ_mul_diagCharge_stepStateW hN hk_le).symm
    have hidx : 1 + k = k + 1 := by omega
    have hNidx : N + (1 + k) = N + k + 1 := by omega
    dsimp only
    rw [hNidx, hidx, hlock]
  have hrefl :
      intIntervalSum (fun j => (j : ℤ) * diagCharge (stepStateW N) (N + j)) 1 N =
        intIntervalSum
          (fun j => ((N : ℤ) - (j : ℤ)) * diagCharge (stepStateW N) (N + j)) 1 N := by
    have hr := intIntervalSum_reflect N 1 N (by omega) (by omega)
      (fun u => (u : ℤ) * diagCharge (stepStateW N) (N + u))
    have ha : N + 1 - N = 1 := by omega
    have hb : N + 1 - 1 = N := by omega
    rw [ha, hb] at hr
    rw [← hr]
    refine intIntervalSum_congr_local fun j hj1 hj2 => ?_
    have h3N : N + (N - j) = 3 * N - (N + j) := by omega
    have hcast : (((N - j : ℕ) : ℤ)) = (N : ℤ) - (j : ℤ) := by omega
    rw [h3N, diagCharge_stepStateW_reflect hN (by omega) (by omega), hcast]
  have hplus_refl :
      gammaCharge (commStateWPlus N) N (2 * N) =
        intIntervalSum
          (fun j => ((N : ℤ) - (j : ℤ)) * diagCharge (stepStateW N) (N + j)) 1 N :=
    hplus.trans hrefl
  have hstep_sum :
      gammaCharge (stepStateW N) N (2 * N) =
        intIntervalSum (fun j => diagCharge (stepStateW N) (N + j)) 1 N := by
    unfold gammaCharge
    rw [intIntervalSum_succ_right (b := 2 * N) (by omega),
        diagCharge_stepStateW_at_twoN (by omega), add_zero,
        intIntervalSum_succ_left (by omega : N < 2 * N),
        diagCharge_stepStateW_at_N (by omega), zero_add]
    unfold intIntervalSum
    have hlen : 2 * N - (N + 1) = N - 1 := by omega
    rw [hlen]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hidx : (N + 1) + k = N + (1 + k) := by omega
    rw [hidx]
  calc
    2 * gammaCharge (commStateWPlus N) N (2 * N) =
        gammaCharge (commStateWPlus N) N (2 * N) +
          gammaCharge (commStateWPlus N) N (2 * N) := by ring
    _ = intIntervalSum (fun j => (j : ℤ) * diagCharge (stepStateW N) (N + j)) 1 N +
          intIntervalSum
            (fun j => ((N : ℤ) - (j : ℤ)) * diagCharge (stepStateW N) (N + j)) 1 N :=
      congrArg₂ (· + ·) hplus hplus_refl
    _ = intIntervalSum (fun j => (N : ℤ) * diagCharge (stepStateW N) (N + j)) 1 N := by
      rw [← intIntervalSum_add_distrib]
      refine intIntervalSum_congr_local fun j _ _ => ?_
      ring
    _ = (N : ℤ) * gammaCharge (stepStateW N) N (2 * N) := by
      rw [hstep_sum]
      unfold intIntervalSum
      rw [Finset.mul_sum]

/-- **Single-Step Antisymmetric Catalan Emergence Theorem**:
For every `N ≥ 2`, `A(W_step) = 2 * catalanNat (N - 1) > 0`. -/
theorem gammaCharge_stepStateW {N : ℕ} (hN : 2 ≤ N) :
    gammaCharge (stepStateW N) N (2 * N) = 2 * (catalanNat (N - 1) : ℤ) := by
  have hrel := two_mul_gammaCharge_commStateWPlus_eq hN
  rw [gammaCharge_commStateWPlus hN] at hrel
  have hcat_nat := succ_mul_catalanNat (N - 1)
  have h1 : (N - 1) + 1 = N := by omega
  have h2 : 2 * (N - 1) = 2 * N - 2 := by omega
  rw [h1, h2] at hcat_nat
  have hcat_z : (Nat.choose (2 * N - 2) (N - 1) : ℤ) =
      (N : ℤ) * (catalanNat (N - 1) : ℤ) := by
    exact_mod_cast hcat_nat.symm
  rw [hcat_z] at hrel
  have hdiff : (N : ℤ) *
      (gammaCharge (stepStateW N) N (2 * N) - 2 * (catalanNat (N - 1) : ℤ)) = 0 := by
    linarith [hrel]
  rcases mul_eq_zero.mp hdiff with h0 | hsub
  · omega
  · omega

theorem gammaCharge_stepStateW_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < gammaCharge (stepStateW N) N (2 * N) := by
  rw [gammaCharge_stepStateW hN]
  have hc := catalanNat_pos (N - 1)
  omega

/-- **Exact Cut-Flux Palindrome Symmetry (`E_cut(k) = E_cut(3N + 1 - k)`)**:
For every `N ≥ 2` and every `k ∈ [N + 1, 2N]`,
`cutFlux (stepStateW N) N (2 * N) k = cutFlux (stepStateW N) N (2 * N) (3 * N + 1 - k)`. -/
theorem cutFlux_stepStateW_palindrome {N k : ℕ} (hN : 2 ≤ N)
    (hk1 : N + 1 ≤ k) (hk2 : k ≤ 2 * N) :
    cutFlux (stepStateW N) N (2 * N) k =
      cutFlux (stepStateW N) N (2 * N) (3 * N + 1 - k) := by
  let k' := 3 * N + 1 - k
  let G : ℕ → ℕ → ℚ := fun x w =>
    (-2 * (stepStateW N x w : ℚ)) / (((x - w : ℕ) : ℚ))
  have hcond1 : N < k ∧ k ≤ 2 * N := by omega
  have hcond2 : N < k' ∧ k' ≤ 2 * N := by omega
  change cutFlux (stepStateW N) N (2 * N) k = cutFlux (stepStateW N) N (2 * N) k'
  unfold cutFlux
  simp only [hcond1, hcond2, and_self, ↓reduceIte]
  change intervalSum (fun w => intervalSum (fun x => G x w) k (2 * N + 1)) N k =
    intervalSum (fun w' => intervalSum (fun x' => G x' w') k' (2 * N + 1)) N k'
  have hin : ∀ w, N ≤ w → w < k →
      intervalSum (fun x => G x w) k (2 * N + 1) =
        intervalSum (fun w' => G (3 * N - w') w) N k' := by
    intro w _ _
    have hr := intervalSum_reflect (3 * N) N k' (by omega) (by omega)
      (fun x => G x w)
    have ha : 3 * N + 1 - k' = k := by omega
    have hb : 3 * N + 1 - N = 2 * N + 1 := by omega
    rw [ha, hb] at hr
    exact hr.symm
  have step1 :
      intervalSum (fun w => intervalSum (fun x => G x w) k (2 * N + 1)) N k =
        intervalSum (fun w => intervalSum (fun w' => G (3 * N - w') w) N k') N k :=
    intervalSum_congr_local hin
  have step2 :
      intervalSum (fun w => intervalSum (fun w' => G (3 * N - w') w) N k') N k =
        intervalSum
          (fun x' => intervalSum (fun w' => G (3 * N - w') (3 * N - x')) N k')
          k' (2 * N + 1) := by
    have hr := intervalSum_reflect (3 * N) k' (2 * N + 1) (by omega) (by omega)
      (fun w => intervalSum (fun w' => G (3 * N - w') w) N k')
    have ha : 3 * N + 1 - (2 * N + 1) = N := by omega
    have hb : 3 * N + 1 - k' = k := by omega
    rw [ha, hb] at hr
    exact hr.symm
  rw [step1, step2, intervalSum_comm]
  refine intervalSum_congr_local fun w' hw1 hw2 => ?_
  refine intervalSum_congr_local fun x' hx1 hx2 => ?_
  dsimp [G]
  have hsub : (3 * N - w') - (3 * N - x') = x' - w' := by omega
  have hrefl := stepStateW_reflect (x := w') (w := x') hN
    (by omega) (by omega) (by omega) (by omega)
  have hsym := isSymmetric_stepStateW N w' x'
  rw [hsub, hrefl, hsym]

/-- Sum of even-indexed cut fluxes `G₂(W) = ∑_{k=N+1, 2∣k}^{2N} E_cut(k)` on `[N, 2N]`. -/
def evenCutFluxG2 (W : Kernel2D) (N : ℕ) : ℚ :=
  intervalSum
    (fun k => if k % 2 = 0 then cutFlux W N (2 * N) k else 0)
    (N + 1) (2 * N + 1)

/-- **Even-Cut Half-Charge Lock (`G₂(W_step) = (1/2) A(W_step) = Cat(N - 1)`)**:
For every even `N ≥ 2`, palindrome pairing `k ↔ 3N + 1 - k` swaps parity and locks
`G₂(W_step)` identically to `(1 / 2) A(W_step)`. -/
theorem evenCutFluxG2_stepStateW {N : ℕ} (hN : 2 ≤ N) (hEven : N % 2 = 0) :
    evenCutFluxG2 (stepStateW N) N =
      (1 / 2 : ℚ) * (gammaCharge (stepStateW N) N (2 * N) : ℚ) ∧
    evenCutFluxG2 (stepStateW N) N = (catalanNat (N - 1) : ℚ) := by
  let f : ℕ → ℚ := fun k =>
    if k % 2 = 0 then cutFlux (stepStateW N) N (2 * N) k else 0
  have hrefl := intervalSum_reflect (3 * N + 1) (N + 1) (2 * N + 1)
    (by omega) (by omega) f
  have ha : (3 * N + 1) + 1 - (2 * N + 1) = N + 1 := by omega
  have hb : (3 * N + 1) + 1 - (N + 1) = 2 * N + 1 := by omega
  rw [ha, hb] at hrefl
  have hdouble :
      2 * evenCutFluxG2 (stepStateW N) N =
        intervalSum (cutFlux (stepStateW N) N (2 * N)) (N + 1) (2 * N + 1) := by
    calc
      2 * evenCutFluxG2 (stepStateW N) N =
          intervalSum f (N + 1) (2 * N + 1) +
            intervalSum (fun k => f (3 * N + 1 - k)) (N + 1) (2 * N + 1) := by
        unfold evenCutFluxG2
        change 2 * intervalSum f (N + 1) (2 * N + 1) = _
        rw [hrefl]
        ring
      _ = intervalSum (fun k => f k + f (3 * N + 1 - k)) (N + 1) (2 * N + 1) :=
        (intervalSum_add_distrib _ _ _ _).symm
      _ = intervalSum (cutFlux (stepStateW N) N (2 * N)) (N + 1) (2 * N + 1) := by
        refine intervalSum_congr_local fun k hk1 hk2 => ?_
        dsimp [f]
        rw [← cutFlux_stepStateW_palindrome hN hk1 (by omega)]
        by_cases hev : k % 2 = 0
        · have hodd : (3 * N + 1 - k) % 2 ≠ 0 := by omega
          simp [hev, hodd]
        · have hev' : (3 * N + 1 - k) % 2 = 0 := by omega
          simp [hev, hev']
  have hhom := homogeneity_conservation (isSymmetric_stepStateW N)
    (by omega : N ≤ 2 * N) (totalMass_stepStateW_eq_zero (by omega))
  rw [hhom] at hdouble
  have hhalf : evenCutFluxG2 (stepStateW N) N =
      (1 / 2 : ℚ) * (gammaCharge (stepStateW N) N (2 * N) : ℚ) := by
    linarith [hdouble]
  refine ⟨hhalf, ?_⟩
  rw [hhalf, gammaCharge_stepStateW hN]
  push_cast
  ring

/-- Pure-octave specialization `N = 2 ^ m` (`m ≥ 1`). -/
theorem evenCutFluxG2_octave {m : ℕ} (hm : 1 ≤ m) :
    evenCutFluxG2 (stepStateW (2 ^ m)) (2 ^ m) = (catalanNat (2 ^ m - 1) : ℚ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hpow : 2 ^ (1 + d) = 2 * 2 ^ d := by ring
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  exact (evenCutFluxG2_stepStateW (by omega) (by omega)).2

/-! ### 4. Cross-True Kernel & Unconditional `Ω₂(N) > 0` Spinor Transversality -/

private theorem intIntervalSum_add_adjacent {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (f : ℕ → ℤ) :
    intIntervalSum f a b + intIntervalSum f b c = intIntervalSum f a c := by
  have hq :
      ((intIntervalSum f a b + intIntervalSum f b c : ℤ) : ℚ) =
        ((intIntervalSum f a c : ℤ) : ℚ) := by
    rw [Int.cast_add, cast_intIntervalSum, cast_intIntervalSum, cast_intIntervalSum]
    exact intervalSum_add_adjacent hab hbc (fun k => (f k : ℚ))
  exact_mod_cast hq

private theorem intIntervalSum_nonneg {a b : ℕ} {f : ℕ → ℤ}
    (hf : ∀ k, a ≤ k → k < b → 0 ≤ f k) : 0 ≤ intIntervalSum f a b := by
  have hq : (0 : ℚ) ≤ ((intIntervalSum f a b : ℤ) : ℚ) := by
    rw [cast_intIntervalSum]
    exact intervalSum_nonneg fun k hk1 hk2 => by exact_mod_cast hf k hk1 hk2
  exact_mod_cast hq

private theorem intIntervalSum_nonpos {a b : ℕ} {f : ℕ → ℤ}
    (hf : ∀ k, a ≤ k → k < b → f k ≤ 0) : intIntervalSum f a b ≤ 0 := by
  have hnn : 0 ≤ intIntervalSum (fun k => -f k) a b :=
    intIntervalSum_nonneg fun k hk1 hk2 => by
      have h := hf k hk1 hk2; omega
  have hsum : intIntervalSum f a b + intIntervalSum (fun k => -f k) a b = 0 := by
    rw [← intIntervalSum_add_distrib]
    exact intIntervalSum_eq_zero fun _ _ _ => by ring
  omega

/-- **Cross-True Integer Kernel** `(N * W_step - 2 * W_+)` on `[N, 2N]`:
eliminates the `γ`-charge identically (`A = 0`) while preserving zero total mass. -/
def crossTrueKernel (N : ℕ) : Kernel2D :=
  fun x w => (N : ℤ) * stepStateW N x w - 2 * commStateWPlus N x w

theorem isSymmetric_crossTrueKernel (N : ℕ) : IsSymmetric (crossTrueKernel N) := by
  intro x w
  unfold crossTrueKernel
  rw [isSymmetric_stepStateW N x w, isSymmetric_commStateWPlus N x w]

theorem gammaCharge_crossTrueKernel_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    gammaCharge (crossTrueKernel N) N (2 * N) = 0 := by
  have hlin :
      gammaCharge (crossTrueKernel N) N (2 * N) =
        (N : ℤ) * gammaCharge (stepStateW N) N (2 * N) -
          2 * gammaCharge (commStateWPlus N) N (2 * N) := by
    unfold gammaCharge diagCharge crossTrueKernel
    rw [intIntervalSum_sub_eq]
    have h1 :
        intIntervalSum (fun x => (N : ℤ) * stepStateW N x x) N (2 * N + 1) =
          (N : ℤ) * intIntervalSum (fun x => stepStateW N x x) N (2 * N + 1) := by
      unfold intIntervalSum; rw [Finset.mul_sum]
    have h2 :
        intIntervalSum (fun x => 2 * commStateWPlus N x x) N (2 * N + 1) =
          2 * intIntervalSum (fun x => commStateWPlus N x x) N (2 * N + 1) := by
      unfold intIntervalSum; rw [Finset.mul_sum]
    rw [h1, h2]
  rw [hlin, two_mul_gammaCharge_commStateWPlus_eq hN, sub_self]

theorem totalMass_crossTrueKernel_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    totalMass (crossTrueKernel N) N (2 * N) = 0 := by
  have h1 := totalMass_stepStateW_eq_zero (by omega : 1 ≤ N)
  have h2 := totalMass_commStateWPlus_eq_zero hN
  unfold totalMass crossTrueKernel
  have hinner : ∀ x,
      intIntervalSum
          (fun w => (N : ℤ) * stepStateW N x w - 2 * commStateWPlus N x w) N (2 * N + 1) =
        (N : ℤ) * intIntervalSum (fun w => stepStateW N x w) N (2 * N + 1) -
          2 * intIntervalSum (fun w => commStateWPlus N x w) N (2 * N + 1) := by
    intro x
    rw [intIntervalSum_sub_eq]
    congr 1
    · unfold intIntervalSum; rw [Finset.mul_sum]
    · unfold intIntervalSum; rw [Finset.mul_sum]
  have hcongr := intIntervalSum_congr_local (a := N) (b := 2 * N + 1) fun x _ _ => hinner x
  rw [hcongr, intIntervalSum_sub_eq]
  have ho1 :
      intIntervalSum
          (fun x => (N : ℤ) * intIntervalSum (fun w => stepStateW N x w) N (2 * N + 1))
          N (2 * N + 1) =
        (N : ℤ) * totalMass (stepStateW N) N (2 * N) := by
    unfold totalMass intIntervalSum; rw [Finset.mul_sum]
  have ho2 :
      intIntervalSum
          (fun x => 2 * intIntervalSum (fun w => commStateWPlus N x w) N (2 * N + 1))
          N (2 * N + 1) =
        2 * totalMass (commStateWPlus N) N (2 * N) := by
    unfold totalMass intIntervalSum; rw [Finset.mul_sum]
  rw [ho1, ho2, h1, h2]
  simp

theorem addSlot_crossTrueKernel (N : ℕ) :
    addSlot (crossTrueKernel N) N (2 * N) =
      (N : ℚ) * addSlot (stepStateW N) N (2 * N) -
        2 * addSlot (commStateWPlus N) N (2 * N) := by
  unfold addSlot diagCharge crossTrueKernel
  rw [← intervalSum_mul_const, ← intervalSum_mul_const, ← intervalSum_sub_eq]
  refine intervalSum_congr_local fun x _ _ => ?_
  push_cast
  ring

/-- **2nd-Order Spinor Wedge Flux `Ω₂(N)`**:
`Ω₂(N) = A(W_+) P(W_step) - A(W_step) P(W_+) ∈ ℚ`. -/
def spinorFluxOmega2 (N : ℕ) : ℚ :=
  (gammaCharge (commStateWPlus N) N (2 * N) : ℚ) * addSlot (stepStateW N) N (2 * N) -
    (gammaCharge (stepStateW N) N (2 * N) : ℚ) * addSlot (commStateWPlus N) N (2 * N)

/-- Exact factorization `Ω₂(N) = Cat(N - 1) * P(W_cross)` for `N ≥ 2`. -/
theorem spinorFluxOmega2_eq_catalan_mul_cross {N : ℕ} (hN : 2 ≤ N) :
    spinorFluxOmega2 N =
      (catalanNat (N - 1) : ℚ) * addSlot (crossTrueKernel N) N (2 * N) := by
  unfold spinorFluxOmega2
  rw [gammaCharge_commStateWPlus hN, gammaCharge_stepStateW hN, addSlot_crossTrueKernel N]
  have hcat_nat := succ_mul_catalanNat (N - 1)
  have h1 : (N - 1) + 1 = N := by omega
  have h2 : 2 * (N - 1) = 2 * N - 2 := by omega
  rw [h1, h2] at hcat_nat
  have hcat_q : ((Nat.choose (2 * N - 2) (N - 1) : ℤ) : ℚ) =
      (N : ℚ) * (catalanNat (N - 1) : ℚ) := by
    exact_mod_cast hcat_nat.symm
  rw [hcat_q]
  push_cast
  ring

/-- Exact step-to-commutative diagonal identity:
`j * D_+(N + j) = (N - j)(N - 1 - j) * D_step(N + j)` for all `1 ≤ j ≤ N - 1`. -/
theorem mul_diagCharge_commStateWPlus_eq_step {N j : ℕ} (hN : 2 ≤ N)
    (hj1 : 1 ≤ j) (hj2 : j ≤ N - 1) :
    (j : ℤ) * diagCharge (commStateWPlus N) (N + j) =
      ((N : ℤ) - (j : ℤ)) * ((N : ℤ) - 1 - (j : ℤ)) *
        diagCharge (stepStateW N) (N + j) := by
  by_cases hj_last : j = N - 1
  · subst hj_last
    have h0 : diagCharge (commStateWPlus N) (N + (N - 1)) = 0 :=
      diagCharge_commStateWPlus_eq_zero_of_gt (by omega)
    have hfac0 : (N : ℤ) - 1 - (((N - 1 : ℕ) : ℤ)) = 0 := by omega
    rw [h0, hfac0]
    ring
  · let k := j - 1
    have hjk : j = k + 1 := by omega
    have hk1 : k + 1 ≤ N - 2 := by omega
    have hk : k ≤ N - 2 := by omega
    have hab1 := choose_mul_succ_eq (N - 1) k
    have hab2 := choose_mul_succ_eq (N - 2) k
    have hprod_nat :
        (k + 1) * ((k + 1) * (2 * Nat.choose (N - 1) (k + 1) * Nat.choose (N - 2) (k + 1))) =
          (N - 1 - k) * (N - 2 - k) *
            (2 * Nat.choose (N - 1) k * Nat.choose (N - 2) k) := by
      calc
        (k + 1) * ((k + 1) * (2 * Nat.choose (N - 1) (k + 1) * Nat.choose (N - 2) (k + 1))) =
            2 * ((k + 1) * Nat.choose (N - 1) (k + 1)) *
              ((k + 1) * Nat.choose (N - 2) (k + 1)) := by ring
        _ = 2 * ((N - 1 - k) * Nat.choose (N - 1) k) *
              ((N - 2 - k) * Nat.choose (N - 2) k) := by rw [hab1, hab2]
        _ = (N - 1 - k) * (N - 2 - k) *
              (2 * Nat.choose (N - 1) k * Nat.choose (N - 2) k) := by ring
    have hprod_z :
        ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) *
            (2 * (Nat.choose (N - 1) (k + 1) : ℤ) * (Nat.choose (N - 2) (k + 1) : ℤ))) =
          (((N - 1 - k : ℕ) : ℤ)) * (((N - 2 - k : ℕ) : ℤ)) *
            (2 * (Nat.choose (N - 1) k : ℤ) * (Nat.choose (N - 2) k : ℤ)) := by
      exact_mod_cast hprod_nat
    rw [← diagCharge_commStateWPlus hN hk1,
        ← diagCharge_commStateWPlus hN hk,
        ← succ_mul_diagCharge_stepStateW hN hk] at hprod_z
    have hidx : N + (k + 1) = N + j := by omega
    have hidx' : N + k + 1 = N + j := by omega
    have hc1 : (((N - 1 - k : ℕ) : ℤ)) = (N : ℤ) - (j : ℤ) := by omega
    have hc2 : (((N - 2 - k : ℕ) : ℤ)) = (N : ℤ) - 1 - (j : ℤ) := by omega
    rw [hidx, hidx', hc1, hc2, ← hjk] at hprod_z
    have hdiff :
        (j : ℤ) *
          ((j : ℤ) * diagCharge (commStateWPlus N) (N + j) -
            ((N : ℤ) - (j : ℤ)) * ((N : ℤ) - 1 - (j : ℤ)) *
              diagCharge (stepStateW N) (N + j)) = 0 := by
      linarith [hprod_z]
    rcases mul_eq_zero.mp hdiff with hj0 | hsub
    · omega
    · linarith [hsub]

/-- Strictly increasing quadratic factor `Q_N(j) = j N - 2(N - j)(N - 1 - j)` governing the
sign of `diagCharge (crossTrueKernel N) (N + j)`. -/
def crossQuadPoly (N j : ℕ) : ℤ :=
  (j : ℤ) * (N : ℤ) - 2 * ((N : ℤ) - (j : ℤ)) * ((N : ℤ) - 1 - (j : ℤ))

theorem mul_diagCharge_crossTrueKernel {N j : ℕ} (hN : 2 ≤ N)
    (hj1 : 1 ≤ j) (hj2 : j ≤ N - 1) :
    (j : ℤ) * diagCharge (crossTrueKernel N) (N + j) =
      crossQuadPoly N j * diagCharge (stepStateW N) (N + j) := by
  have hexp :
      (j : ℤ) * diagCharge (crossTrueKernel N) (N + j) =
        (j : ℤ) * (N : ℤ) * diagCharge (stepStateW N) (N + j) -
          2 * ((j : ℤ) * diagCharge (commStateWPlus N) (N + j)) := by
    unfold diagCharge crossTrueKernel
    ring
  rw [hexp, mul_diagCharge_commStateWPlus_eq_step hN hj1 hj2]
  unfold crossQuadPoly
  ring

theorem crossQuadPoly_strictMono {N j₁ j₂ : ℕ} (hN : 2 ≤ N)
    (hlt : j₁ < j₂) (hj₂ : j₂ ≤ N - 1) :
    crossQuadPoly N j₁ < crossQuadPoly N j₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  clear hlt
  induction d with
  | zero =>
    rw [Nat.add_zero]
    have hstep :
        crossQuadPoly N (j₁ + 1) - crossQuadPoly N j₁ =
          (N : ℤ) + 4 * ((N : ℤ) - (j₁ : ℤ) - 1) := by
      unfold crossQuadPoly
      push_cast
      ring
    have hpos : 0 < (N : ℤ) + 4 * ((N : ℤ) - (j₁ : ℤ) - 1) := by omega
    linarith [hstep, hpos]
  | succ m ih =>
    have ih' := ih (by omega)
    have hassoc : j₁ + (m + 1) + 1 = (j₁ + m + 1) + 1 := by omega
    rw [hassoc]
    have hstep :
        crossQuadPoly N ((j₁ + m + 1) + 1) - crossQuadPoly N (j₁ + m + 1) =
          (N : ℤ) + 4 * ((N : ℤ) - ((j₁ + m + 1 : ℕ) : ℤ) - 1) := by
      unfold crossQuadPoly
      push_cast
      ring
    have hpos : 0 < (N : ℤ) + 4 * ((N : ℤ) - ((j₁ + m + 1 : ℕ) : ℤ) - 1) := by omega
    linarith [ih', hstep, hpos]

theorem diagCharge_crossTrueKernel_at_N {N : ℕ} (hN : 2 ≤ N) :
    diagCharge (crossTrueKernel N) N = -4 := by
  have hd_step : diagCharge (stepStateW N) N = 0 := diagCharge_stepStateW_at_N (by omega)
  have hd_plus : diagCharge (commStateWPlus N) N = 2 := by
    have h0 := diagCharge_commStateWPlus hN (k := 0) (by omega)
    simpa using h0
  change (N : ℤ) * diagCharge (stepStateW N) N - 2 * diagCharge (commStateWPlus N) N = -4
  rw [hd_step, hd_plus]
  norm_num

theorem diagCharge_crossTrueKernel_at_twoN_sub_one {N : ℕ} (hN : 2 ≤ N) :
    diagCharge (crossTrueKernel N) (2 * N - 1) = 2 * (N : ℤ) := by
  have hd_step := diagCharge_stepStateW_at_twoN_sub_one hN
  have hd_plus : diagCharge (commStateWPlus N) (2 * N - 1) = 0 :=
    diagCharge_commStateWPlus_eq_zero_of_gt (by omega)
  change (N : ℤ) * diagCharge (stepStateW N) (2 * N - 1) -
    2 * diagCharge (commStateWPlus N) (2 * N - 1) = 2 * (N : ℤ)
  rw [hd_step, hd_plus]
  ring

theorem diagCharge_crossTrueKernel_at_twoN {N : ℕ} (hN : 2 ≤ N) :
    diagCharge (crossTrueKernel N) (2 * N) = 0 := by
  have hd_step : diagCharge (stepStateW N) (2 * N) = 0 :=
    diagCharge_stepStateW_at_twoN (by omega)
  have hd_plus : diagCharge (commStateWPlus N) (2 * N) = 0 :=
    diagCharge_commStateWPlus_eq_zero_of_gt (by omega)
  change (N : ℤ) * diagCharge (stepStateW N) (2 * N) -
    2 * diagCharge (commStateWPlus N) (2 * N) = 0
  rw [hd_step, hd_plus]
  norm_num

/-- **Single-Crossing Sign Persistence**:
If `0 ≤ diagCharge (crossTrueKernel N) x` for `x ∈ [N, 2N - 1)`, then
`0 < diagCharge (crossTrueKernel N) y` for every `y ∈ (x, 2N - 1]`. -/
theorem diagCharge_crossTrueKernel_sign_persist {N x y : ℕ} (hN : 2 ≤ N)
    (hxN : N ≤ x) (hxy : x < y) (hy : y ≤ 2 * N - 1)
    (hcx : 0 ≤ diagCharge (crossTrueKernel N) x) :
    0 < diagCharge (crossTrueKernel N) y := by
  have hx_gt_N : N < x := by
    by_cases hxeq : x = N
    · subst hxeq
      rw [diagCharge_crossTrueKernel_at_N hN] at hcx
      omega
    · omega
  let j₁ := x - N
  let j₂ := y - N
  have hx_eq : x = N + j₁ := by omega
  have hy_eq : y = N + j₂ := by omega
  have hj1_lo : 1 ≤ j₁ := by omega
  have hj12 : j₁ < j₂ := by omega
  have hj2_hi : j₂ ≤ N - 1 := by omega
  rw [hx_eq] at hcx
  rw [hy_eq]
  have hm1 := mul_diagCharge_crossTrueKernel hN hj1_lo (by omega)
  have hm2 := mul_diagCharge_crossTrueKernel hN (by omega) hj2_hi
  have hstep1 : 0 < diagCharge (stepStateW N) (N + j₁) :=
    diagCharge_stepStateW_pos hN (by omega) (by omega)
  have hstep2 : 0 < diagCharge (stepStateW N) (N + j₂) :=
    diagCharge_stepStateW_pos hN (by omega) (by omega)
  have hlhs1_nn : 0 ≤ (j₁ : ℤ) * diagCharge (crossTrueKernel N) (N + j₁) :=
    mul_nonneg (by omega) hcx
  rw [hm1] at hlhs1_nn
  have hQ1_nn : 0 ≤ crossQuadPoly N j₁ := by
    by_cases hq : 0 ≤ crossQuadPoly N j₁
    · exact hq
    · exfalso
      have hneg : crossQuadPoly N j₁ < 0 := by omega
      have hprod_neg : crossQuadPoly N j₁ * diagCharge (stepStateW N) (N + j₁) < 0 :=
        mul_neg_of_neg_of_pos hneg hstep1
      omega
  have hQ2_pos : 0 < crossQuadPoly N j₂ :=
    lt_of_le_of_lt hQ1_nn (crossQuadPoly_strictMono hN hj12 hj2_hi)
  have hrhs2_pos : 0 < (j₂ : ℤ) * diagCharge (crossTrueKernel N) (N + j₂) := by
    rw [hm2]
    exact mul_pos hQ2_pos hstep2
  by_cases hcy : 0 < diagCharge (crossTrueKernel N) (N + j₂)
  · exact hcy
  · exfalso
    have hle : diagCharge (crossTrueKernel N) (N + j₂) ≤ 0 := by omega
    have hnp : (j₂ : ℤ) * diagCharge (crossTrueKernel N) (N + j₂) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) hle
    omega

/-- Suffix sum `T_N(m) = ∑_{x=m}^{2N} diagCharge (crossTrueKernel N) x ∈ ℤ`. -/
def crossSuffix (N m : ℕ) : ℤ :=
  intIntervalSum (diagCharge (crossTrueKernel N)) m (2 * N + 1)

theorem crossSuffix_at_N_succ {N : ℕ} (hN : 2 ≤ N) :
    crossSuffix N (N + 1) = 4 := by
  have h0 : crossSuffix N N = 0 := gammaCharge_crossTrueKernel_eq_zero hN
  unfold crossSuffix at h0 ⊢
  rw [intIntervalSum_succ_left (by omega : N < 2 * N + 1),
      diagCharge_crossTrueKernel_at_N hN] at h0
  omega

theorem crossSuffix_at_twoN {N : ℕ} (hN : 2 ≤ N) :
    crossSuffix N (2 * N) = 0 := by
  unfold crossSuffix
  rw [intIntervalSum_succ_right (b := 2 * N) (by omega), intIntervalSum_self, zero_add]
  exact diagCharge_crossTrueKernel_at_twoN hN

/-- **Uniform Interior Suffix Lower Bound (`4 ≤ T_N(m)`)**:
For every `N ≥ 2` and every `m ∈ [N + 1, 2N - 1]`, `4 ≤ crossSuffix N m`. -/
theorem four_le_crossSuffix {N m : ℕ} (hN : 2 ≤ N)
    (hm1 : N + 1 ≤ m) (hm2 : m ≤ 2 * N - 1) :
    4 ≤ crossSuffix N m := by
  let c := diagCharge (crossTrueKernel N)
  by_cases hcm : 0 ≤ c m
  · have hsplit := (intIntervalSum_add_adjacent
      (a := m) (b := 2 * N - 1) (c := 2 * N + 1) (by omega) (by omega) c).symm
    have hhead_nn : 0 ≤ intIntervalSum c m (2 * N - 1) := by
      apply intIntervalSum_nonneg
      intro y hy1 hy2
      rcases eq_or_lt_of_le hy1 with rfl | hlt
      · exact hcm
      · exact le_of_lt
          (diagCharge_crossTrueKernel_sign_persist hN (by omega) hlt (by omega) hcm)
    have htail :
        intIntervalSum c (2 * N - 1) (2 * N + 1) = 2 * (N : ℤ) := by
      have h2N : 2 * N - 1 + 1 = 2 * N := by omega
      rw [intIntervalSum_succ_right (b := 2 * N) (by omega),
          intIntervalSum_succ_left (by omega : 2 * N - 1 < 2 * N),
          h2N, intIntervalSum_self, add_zero]
      dsimp [c]
      rw [diagCharge_crossTrueKernel_at_twoN_sub_one hN,
          diagCharge_crossTrueKernel_at_twoN hN]
      ring
    change 4 ≤ intIntervalSum c m (2 * N + 1)
    rw [hsplit, htail]
    omega
  · have hsplit := intIntervalSum_add_adjacent
      (a := N) (b := m) (c := 2 * N + 1) (by omega) (by omega) c
    have htot0 : intIntervalSum c N (2 * N + 1) = 0 :=
      gammaCharge_crossTrueKernel_eq_zero hN
    have hpref : intIntervalSum c N m ≤ -4 := by
      rw [intIntervalSum_succ_left (by omega : N < m)]
      have hcN : c N = -4 := diagCharge_crossTrueKernel_at_N hN
      have hrest : intIntervalSum c (N + 1) m ≤ 0 := by
        apply intIntervalSum_nonpos
        intro x hx1 hx2
        by_cases hcx0 : 0 ≤ c x
        · exfalso
          have hpos_m :=
            diagCharge_crossTrueKernel_sign_persist hN (by omega) hx2 hm2 hcx0
          change 0 < c m at hpos_m
          omega
        · omega
      omega
    change 4 ≤ intIntervalSum c m (2 * N + 1)
    omega

/-- Exact positive lower bound `4 / (N + 1) ≤ P(W_cross)` for all `N ≥ 2`. -/
theorem addSlot_crossTrueKernel_ge {N : ℕ} (hN : 2 ≤ N) :
    4 / (((N + 1 : ℕ) : ℚ)) ≤ addSlot (crossTrueKernel N) N (2 * N) := by
  let c : ℕ → ℚ := fun n => (diagCharge (crossTrueKernel N) n : ℚ)
  have hpeel :
      addSlot (crossTrueKernel N) N (2 * N) =
        c N * harmonicH N +
          intervalSum (fun n => c n * harmonicH n) (N + 1) (2 * N + 1) :=
    intervalSum_succ_left (by omega : N < 2 * N + 1) _
  have hab := suffix_summation_by_parts (lo := N) (hi := 2 * N) (by omega) c harmonicH
  have hS_eq : ∀ m, intervalSum c m (2 * N + 1) = (crossSuffix N m : ℚ) := fun m =>
    (cast_intIntervalSum (diagCharge (crossTrueKernel N)) m (2 * N + 1)).symm
  have hcN : c N = -4 := by
    dsimp [c]; exact_mod_cast diagCharge_crossTrueKernel_at_N hN
  have hSN1 : intervalSum c (N + 1) (2 * N + 1) = 4 := by
    rw [hS_eq (N + 1), crossSuffix_at_N_succ hN]; norm_num
  have hcomb :
      addSlot (crossTrueKernel N) N (2 * N) =
        intervalSum
          (fun k => (crossSuffix N (k + 1) : ℚ) * (1 / (((k + 1 : ℕ) : ℚ))))
          N (2 * N) := by
    have hrhs_congr :
        intervalSum
            (fun k => intervalSum c (k + 1) (2 * N + 1) * (harmonicH (k + 1) - harmonicH k))
            N (2 * N) =
          intervalSum
            (fun k => (crossSuffix N (k + 1) : ℚ) * (1 / (((k + 1 : ℕ) : ℚ))))
            N (2 * N) := by
      refine intervalSum_congr_local fun k _ _ => ?_
      rw [hS_eq (k + 1), harmonicH_succ k]
      ring
    rw [hpeel, hab, hcN, hSN1, hrhs_congr]
    ring
  rw [hcomb, intervalSum_succ_left (by omega : N < 2 * N)]
  have hhead :
      (crossSuffix N (N + 1) : ℚ) * (1 / (((N + 1 : ℕ) : ℚ))) =
        4 / (((N + 1 : ℕ) : ℚ)) := by
    rw [crossSuffix_at_N_succ hN]
    push_cast; ring
  have htail_nn :
      0 ≤ intervalSum
        (fun k => (crossSuffix N (k + 1) : ℚ) * (1 / (((k + 1 : ℕ) : ℚ))))
        (N + 1) (2 * N) := by
    apply intervalSum_nonneg
    intro k hk1 hk2
    have hT_nn : (0 : ℚ) ≤ (crossSuffix N (k + 1) : ℚ) := by
      by_cases hlast : k + 1 = 2 * N
      · rw [hlast, crossSuffix_at_twoN hN]; norm_num
      · have h4 := four_le_crossSuffix hN (m := k + 1) (by omega) (by omega)
        have h0z : (0 : ℤ) ≤ crossSuffix N (k + 1) := by omega
        exact_mod_cast h0z
    have hinv_nn : (0 : ℚ) ≤ 1 / (((k + 1 : ℕ) : ℚ)) := by positivity
    exact mul_nonneg hT_nn hinv_nn
  linarith [hhead, htail_nn]

/-- **Quantitative Lower Bound on `Ω₂(N)`**:
For every `N ≥ 2`, `4 * Cat(N - 1) / (N + 1) ≤ Ω₂(N)`. -/
theorem spinorFluxOmega2_ge {N : ℕ} (hN : 2 ≤ N) :
    (4 * (catalanNat (N - 1) : ℚ)) / (((N + 1 : ℕ) : ℚ)) ≤ spinorFluxOmega2 N := by
  rw [spinorFluxOmega2_eq_catalan_mul_cross hN]
  have hcross := addSlot_crossTrueKernel_ge hN
  have hcat_nn : (0 : ℚ) ≤ (catalanNat (N - 1) : ℚ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcross hcat_nn
  have hlhs :
      (catalanNat (N - 1) : ℚ) * (4 / (((N + 1 : ℕ) : ℚ))) =
        (4 * (catalanNat (N - 1) : ℚ)) / (((N + 1 : ℕ) : ℚ)) := by
    ring
  linarith [hmul, hlhs]

/-- **Unconditional Spinor Transversality Theorem (`0 < Ω₂(N)`, `Ω₂(N) ≠ 0`)**:
For every `N ≥ 2`, the commutative state `W_+` and single-step antisymmetric state `W_step`
are strictly transverse in the additive plane (`Ω₂(N) > 0`). -/
theorem spinorFluxOmega2_pos {N : ℕ} (hN : 2 ≤ N) : 0 < spinorFluxOmega2 N := by
  have hcat_pos : (0 : ℚ) < (catalanNat (N - 1) : ℚ) :=
    Nat.cast_pos.mpr (catalanNat_pos (N - 1))
  have hden_pos : (0 : ℚ) < (((N + 1 : ℕ) : ℚ)) := by positivity
  have hlb_pos : 0 < (4 * (catalanNat (N - 1) : ℚ)) / (((N + 1 : ℕ) : ℚ)) := by
    positivity
  exact lt_of_lt_of_le hlb_pos (spinorFluxOmega2_ge hN)

theorem spinorFluxOmega2_ne_zero {N : ℕ} (hN : 2 ≤ N) : spinorFluxOmega2 N ≠ 0 :=
  ne_of_gt (spinorFluxOmega2_pos hN)

/-- Exact evaluation at `N = 2` demonstrating sharpness of `spinorFluxOmega2_ge`:
`Ω₂(2) = 4 / 3`. -/
theorem spinorFluxOmega2_two : spinorFluxOmega2 2 = 4 / 3 := by
  have hN : (2 : ℕ) ≤ 2 := Nat.le_refl 2
  rw [spinorFluxOmega2_eq_catalan_mul_cross hN]
  have hcat1 : catalanNat 1 = 1 := by decide
  have hcross2 : addSlot (crossTrueKernel 2) 2 4 = 4 / 3 := by
    unfold addSlot
    rw [intervalSum_succ_left (by decide : 2 < 5),
        intervalSum_succ_left (by decide : 3 < 5),
        intervalSum_succ_left (by decide : 4 < 5),
        intervalSum_self]
    have c2 : diagCharge (crossTrueKernel 2) 2 = -4 := diagCharge_crossTrueKernel_at_N hN
    have c3 : diagCharge (crossTrueKernel 2) 3 = 4 :=
      diagCharge_crossTrueKernel_at_twoN_sub_one hN
    have c4 : diagCharge (crossTrueKernel 2) 4 = 0 := diagCharge_crossTrueKernel_at_twoN hN
    have h2 : harmonicH 2 = 3 / 2 := by
      rw [harmonicH_succ 1, harmonicH_succ 0, harmonicH_zero]; norm_num
    have h3 : harmonicH 3 = 11 / 6 := by
      rw [harmonicH_succ 2, h2]; norm_num
    rw [c2, c3, c4, h2, h3]
    norm_num
  change (catalanNat 1 : ℚ) * addSlot (crossTrueKernel 2) 2 4 = 4 / 3
  rw [hcat1, hcross2]
  norm_num

/-- Denominator-cleared `2 × 2` integer horizon matrix in `Fin 2 → HorizonVec 1`
interfacing directly with `ExteriorFlux.exteriorFlux 1`. -/
def spinorHorizonMat (N : ℕ) : Fin 2 → HorizonVec 1 :=
  let pPlus := addSlot (commStateWPlus N) N (2 * N)
  let pStep := addSlot (stepStateW N) N (2 * N)
  fun i =>
    if i.val = 0 then
      vec2 (gammaCharge (commStateWPlus N) N (2 * N)) (pPlus.num * (pStep.den : ℤ))
    else
      vec2 (gammaCharge (stepStateW N) N (2 * N)) (pStep.num * (pPlus.den : ℤ))

/-- Bridge to `ExteriorFlux`: for every `N ≥ 2`, `1 ≤ exteriorFlux 1 (spinorHorizonMat N)`. -/
theorem spinorExteriorFlux_pos {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ exteriorFlux 1 (spinorHorizonMat N) := by
  let pPlus := addSlot (commStateWPlus N) N (2 * N)
  let pStep := addSlot (stepStateW N) N (2 * N)
  have hd1 : (pPlus.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr pPlus.den_nz
  have hd2 : (pStep.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr pStep.den_nz
  have hp1 : (pPlus.num : ℚ) = pPlus * (pPlus.den : ℚ) := by
    have hq : pPlus = (pPlus.num : ℚ) / (pPlus.den : ℚ) := (Rat.num_div_den pPlus).symm
    calc
      (pPlus.num : ℚ) = ((pPlus.num : ℚ) / (pPlus.den : ℚ)) * (pPlus.den : ℚ) :=
        (div_mul_cancel₀ _ hd1).symm
      _ = pPlus * (pPlus.den : ℚ) := by rw [← hq]
  have hp2 : (pStep.num : ℚ) = pStep * (pStep.den : ℚ) := by
    have hq : pStep = (pStep.num : ℚ) / (pStep.den : ℚ) := (Rat.num_div_den pStep).symm
    calc
      (pStep.num : ℚ) = ((pStep.num : ℚ) / (pStep.den : ℚ)) * (pStep.den : ℚ) :=
        (div_mul_cancel₀ _ hd2).symm
      _ = pStep * (pStep.den : ℚ) := by rw [← hq]
  have hcast :
      ((exteriorFlux 1 (spinorHorizonMat N) : ℤ) : ℚ) =
        (pPlus.den : ℚ) * (pStep.den : ℚ) * spinorFluxOmega2 N := by
    rw [exteriorFlux_one]
    unfold spinorHorizonMat spinorFluxOmega2
    change (((gammaCharge (commStateWPlus N) N (2 * N) * (pStep.num * (pPlus.den : ℤ)) -
        (pPlus.num * (pStep.den : ℤ)) * gammaCharge (stepStateW N) N (2 * N) : ℤ)) : ℚ) =
      (pPlus.den : ℚ) * (pStep.den : ℚ) *
        ((gammaCharge (commStateWPlus N) N (2 * N) : ℚ) * pStep -
          (gammaCharge (stepStateW N) N (2 * N) : ℚ) * pPlus)
    push_cast
    rw [hp1, hp2]
    ring
  have hd_pos : (0 : ℚ) < (pPlus.den : ℚ) * (pStep.den : ℚ) := by
    have hp1_pos : (0 : ℚ) < (pPlus.den : ℚ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero pPlus.den_nz)
    have hp2_pos : (0 : ℚ) < (pStep.den : ℚ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero pStep.den_nz)
    positivity
  have hpos_q : (0 : ℚ) < ((exteriorFlux 1 (spinorHorizonMat N) : ℤ) : ℚ) := by
    rw [hcast]
    exact mul_pos hd_pos (spinorFluxOmega2_pos hN)
  have hpos_z : (0 : ℤ) < exteriorFlux 1 (spinorHorizonMat N) := by exact_mod_cast hpos_q
  omega

/-! ### 5. Left-Open Right-Closed Balanced Winding Decomposition (`(-1/2, 1/2]`) -/

/-- **Balanced Intrinsic Winding Decomposition (`balancedWinding`)**:
Uniquely splits any rational exponent `q ∈ ℚ` into `(w_true, ρ)` with `w_true ∈ ℤ`,
`q = w_true + ρ`, and `ρ ∈ (-1/2, 1/2] ∩ ℚ`:
`w_true = ⌊(2 * q.num + q.den - 1) / (2 * q.den)⌋`. -/
def balancedWinding (q : ℚ) : ℤ × ℚ :=
  let w := intEdivNat (2 * q.num + (q.den : ℤ) - 1) (2 * q.den)
  (w, q - (w : ℚ))

theorem balancedWinding_spec (q : ℚ) :
    ((balancedWinding q).1 : ℚ) + (balancedWinding q).2 = q ∧
      -(1 / 2 : ℚ) < (balancedWinding q).2 ∧
      (balancedWinding q).2 ≤ (1 / 2 : ℚ) := by
  have hd_pos : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
  have hd2_pos : 0 < 2 * q.den := by omega
  have hden_q_pos : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr hd_pos
  have hden0 : (q.den : ℚ) ≠ 0 := ne_of_gt hden_q_pos
  let z : ℤ := 2 * q.num + (q.den : ℤ) - 1
  let w : ℤ := intEdivNat z (2 * q.den)
  let rem : ℕ := intEmodNat z (2 * q.den)
  obtain ⟨hz, hrem_lt⟩ := intEdivNat_spec hd2_pos z
  change z = ((2 * q.den : ℕ) : ℤ) * w + (rem : ℤ) at hz
  have h2diff : 2 * (q.num - w * (q.den : ℤ)) = (rem : ℤ) + 1 - (q.den : ℤ) := by
    have hd2_cast : ((2 * q.den : ℕ) : ℤ) = 2 * (q.den : ℤ) := by push_cast; rfl
    rw [hd2_cast] at hz
    dsimp [z] at hz
    linarith [hz]
  have hlo_z : -((q.den : ℤ)) < 2 * (q.num - w * (q.den : ℤ)) := by omega
  have hhi_z : 2 * (q.num - w * (q.den : ℤ)) ≤ (q.den : ℤ) := by omega
  have hlo_q : -((q.den : ℚ)) < 2 * (((q.num - w * (q.den : ℤ) : ℤ)) : ℚ) := by
    exact_mod_cast hlo_z
  have hhi_q : 2 * (((q.num - w * (q.den : ℤ) : ℤ)) : ℚ) ≤ (q.den : ℚ) := by
    exact_mod_cast hhi_z
  have hrho_eq : (balancedWinding q).2 = (((q.num - w * (q.den : ℤ) : ℤ)) : ℚ) / (q.den : ℚ) := by
    change q - (w : ℚ) = _
    push_cast
    rw [sub_div, mul_div_cancel_right₀ _ hden0, Rat.num_div_den]
  refine ⟨by unfold balancedWinding; dsimp; ring, ?_, ?_⟩
  · have hdiff_eq :
        (balancedWinding q).2 - (-(1 / 2 : ℚ)) =
          (2 * (((q.num - w * (q.den : ℤ) : ℤ)) : ℚ) + (q.den : ℚ)) / (2 * (q.den : ℚ)) := by
      rw [hrho_eq]
      field_simp [hden0]
      ring
    have hpos : 0 < (balancedWinding q).2 - (-(1 / 2 : ℚ)) := by
      rw [hdiff_eq]
      exact div_pos (by linarith [hlo_q]) (by positivity)
    linarith [hpos]
  · have hdiff_eq :
        (1 / 2 : ℚ) - (balancedWinding q).2 =
          ((q.den : ℚ) - 2 * (((q.num - w * (q.den : ℤ) : ℤ)) : ℚ)) / (2 * (q.den : ℚ)) := by
      rw [hrho_eq]
      field_simp [hden0]
    have hnn : 0 ≤ (1 / 2 : ℚ) - (balancedWinding q).2 := by
      rw [hdiff_eq]
      exact div_nonneg (by linarith [hhi_q]) (by positivity)
    linarith [hnn]

/-- **Balanced Zero-Winding Criterion**:
Whenever `-1/2 < q ≤ 1/2`, the true integer winding count vanishes identically:
`(balancedWinding q).1 = 0` and `(balancedWinding q).2 = q`. -/
theorem balancedWinding_fst_eq_zero {q : ℚ} (hq_lo : -(1 / 2 : ℚ) < q)
    (hq_hi : q ≤ (1 / 2 : ℚ)) :
    (balancedWinding q).1 = 0 ∧ (balancedWinding q).2 = q := by
  obtain ⟨hsum, hr_lo, hr_hi⟩ := balancedWinding_spec q
  let w := (balancedWinding q).1
  have hw_eq : (w : ℚ) = q - (balancedWinding q).2 := by
    dsimp [w]; linarith [hsum]
  have hlo : ((-1 : ℤ) : ℚ) < (w : ℚ) := by
    push_cast; linarith [hw_eq, hq_lo, hr_hi]
  have hhi : (w : ℚ) < ((1 : ℤ) : ℚ) := by
    push_cast; linarith [hw_eq, hq_hi, hr_lo]
  have hlo_z : (-1 : ℤ) < w := by exact_mod_cast hlo
  have hhi_z : w < 1 := by exact_mod_cast hhi
  have hw0 : w = 0 := by omega
  refine ⟨hw0, ?_⟩
  have hw0_q : ((balancedWinding q).1 : ℚ) = 0 := by
    change (w : ℚ) = 0; rw [hw0]; rfl
  linarith [hsum, hw0_q]

/-- Half-integer boundary verification: `+1/2 ↦ (0, 1/2)` and `-1/2 ↦ (-1, 1/2)`. -/
theorem balancedWinding_half_boundaries :
    balancedWinding (1 / 2) = (0, 1 / 2) ∧
      balancedWinding (-1 / 2) = (-1, 1 / 2) := by
  constructor
  · have h := balancedWinding_fst_eq_zero (q := (1 / 2 : ℚ)) (by norm_num) (by norm_num)
    exact Prod.ext h.1 h.2
  · obtain ⟨hsum, hr_lo, hr_hi⟩ := balancedWinding_spec (-1 / 2 : ℚ)
    let w := (balancedWinding (-1 / 2 : ℚ)).1
    have hw_eq : (w : ℚ) = -(1 / 2 : ℚ) - (balancedWinding (-1 / 2 : ℚ)).2 := by
      dsimp [w]; linarith [hsum]
    have hlo : ((-2 : ℤ) : ℚ) < (w : ℚ) := by push_cast; linarith
    have hhi : (w : ℚ) < ((0 : ℤ) : ℚ) := by push_cast; linarith
    have hlo_z : (-2 : ℤ) < w := by exact_mod_cast hlo
    have hhi_z : w < 0 := by exact_mod_cast hhi
    have hw : w = -1 := by omega
    have hr : (balancedWinding (-1 / 2 : ℚ)).2 = 1 / 2 := by
      have hwq : ((balancedWinding (-1 / 2 : ℚ)).1 : ℚ) = -1 := by
        change (w : ℚ) = -1; rw [hw]; norm_num
      linarith [hsum, hwq]
    exact Prod.ext hw hr

end Horizon

end ConstructiveContinuum
