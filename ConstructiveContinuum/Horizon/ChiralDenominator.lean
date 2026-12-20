/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Horizon.DualRegisterMachine
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chiral Odd-Even Pairing and Half-Horizon Denominator Compression (`ChiralDenominator`)

File path: `ConstructiveContinuum/Horizon/ChiralDenominator.lean`

This module proves the **Chiral Full-Slot Half-Horizon Denominator Compression Theorem** strictly
within computable integer and rational arithmetic (zero `Real`, zero `noncomputable`):

1. **Prime-Power Divisibility of `lcmUpto` (`prime_pow_le_of_dvd_lcmUpto`)**:
   Proves `p^k ∣ lcm(A, B) ↔ p^k ∣ A ∨ p^k ∣ B` and `p^k ∣ L_M → p^k ≤ M` (`k ≥ 1`), ensuring
   that no odd prime power `p^k > M` (such as odd primes in `(2^m, 2^{m+1}]` or odd prime powers
   like `25 = 5², 27 = 3³` in `(16, 32]`) can ever divide `2 L_M`.
2. **Bandwidth-Constrained Multiplicative Lock (`HasMaxSpread`)**:
   Shows that whenever `W(x, w) = 0` for `x - w > M`, both `(cutFlux W lo hi n).den` and
   `(primeExp W lo hi p).den` divide `L_M` regardless of total window padding `[lo, hi]`.
3. **Chiral Pairing & Additive Half-Horizon Compression (`addSlot_chiral_den_dvd`)**:
   For `N = 2H` and `lo ≤ N`, chiral pairing `D(N + 2r + 1) + D(N + 2r + 2) = 0` (`0 ≤ r < H`)
   collapses the upper-octave sum `∑_{x=N+1}^{2N} D(x) H_x` to even denominators `1 / (2(H+r+1))`,
   forcing `(addSlot W lo (2 * N)).den ∣ 2 * lcmUpto N` and `globalDenom ∣ 2 * lcmUpto N`
   (specializing cleanly to pure dyadic octaves `N = 2^m`).
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Horizon

open Valuation

/-! ### 1. Prime-Power Divisibility of `lcmUpto` & Prefix Harmonic Denominators -/

private theorem mul_dvd_mul_left_nat (c : ℕ) {x y : ℕ} (h : x ∣ y) : c * x ∣ c * y := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k, (Nat.mul_assoc c x k).symm⟩

private theorem coprime_pow_of_prime_not_dvd {p : Primes} {A : ℕ}
    (hnot : ¬ (p.val ∣ A)) (k : ℕ) : Nat.Coprime (p.val ^ k) A := by
  unfold Nat.Coprime
  let g := Nat.gcd (p.val ^ k) A
  change g = 1
  have hg_pow : g ∣ p.val ^ k := Nat.gcd_dvd_left (p.val ^ k) A
  have hg_A : g ∣ A := Nat.gcd_dvd_right (p.val ^ k) A
  have hg_pos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h0 | hpos
    · exfalso
      rw [h0] at hg_pow
      obtain ⟨c, hc⟩ := hg_pow
      rw [Nat.zero_mul] at hc
      have hpk_pos : 0 < p.val ^ k := pow_pos p.prop.pos k
      omega
    · exact hpos
  by_cases hg2 : 2 ≤ g
  · exfalso
    have hq_prime : Nat.Prime g.minFac := Nat.minFac_prime (by omega)
    have hq_dvd_g : g.minFac ∣ g := Nat.minFac_dvd g
    have hq_dvd_pow : g.minFac ∣ p.val ^ k := dvd_trans hq_dvd_g hg_pow
    have hq_dvd_p : g.minFac ∣ p.val := hq_prime.dvd_of_dvd_pow hq_dvd_pow
    rcases p.prop.eq_one_or_self_of_dvd g.minFac hq_dvd_p with h1 | heq
    · have hq2 := hq_prime.two_le
      omega
    · apply hnot
      rw [← heq]
      exact dvd_trans hq_dvd_g hg_A
  · omega

/-- Exact prime-power splitting across least common multiples:
`p^k ∣ lcm(A, B) ↔ p^k ∣ A ∨ p^k ∣ B`. -/
theorem prime_pow_dvd_lcm_iff (p : Primes) (k A B : ℕ) :
    p.val ^ k ∣ Nat.lcm A B ↔ p.val ^ k ∣ A ∨ p.val ^ k ∣ B := by
  constructor
  · revert A B
    induction k with
    | zero =>
      intro A _ _
      rw [pow_zero]
      exact Or.inl (Nat.one_dvd A)
    | succ j ih =>
      intro A B hdvd
      have hlcm_mul : Nat.lcm A B ∣ A * B :=
        Nat.lcm_dvd (dvd_mul_right A B) (dvd_mul_left B A)
      have hdvd_mul : p.val ^ (j + 1) ∣ A * B := dvd_trans hdvd hlcm_mul
      by_cases hpA : p.val ∣ A
      · by_cases hpB : p.val ∣ B
        · obtain ⟨a, rfl⟩ := hpA
          obtain ⟨b, rfl⟩ := hpB
          have hlcm_factor : Nat.lcm (p.val * a) (p.val * b) ∣ p.val * Nat.lcm a b :=
            Nat.lcm_dvd
              (mul_dvd_mul_left_nat p.val (Nat.dvd_lcm_left a b))
              (mul_dvd_mul_left_nat p.val (Nat.dvd_lcm_right a b))
          have hdvd_p : p.val * p.val ^ j ∣ p.val * Nat.lcm a b := by
            have hpow : p.val * p.val ^ j = p.val ^ (j + 1) := by
              rw [Nat.pow_succ, Nat.mul_comm]
            rw [hpow]
            exact dvd_trans hdvd hlcm_factor
          have hdvd_ab : p.val ^ j ∣ Nat.lcm a b := by
            obtain ⟨c, hc⟩ := hdvd_p
            refine ⟨c, ?_⟩
            have hp_pos : 0 < p.val := p.prop.pos
            nlinarith
          rcases ih a b hdvd_ab with ha | hb
          · left
            have hpow : p.val ^ (j + 1) = p.val * p.val ^ j := by
              rw [Nat.pow_succ, Nat.mul_comm]
            rw [hpow]
            exact mul_dvd_mul_left_nat p.val ha
          · right
            have hpow : p.val ^ (j + 1) = p.val * p.val ^ j := by
              rw [Nat.pow_succ, Nat.mul_comm]
            rw [hpow]
            exact mul_dvd_mul_left_nat p.val hb
        · left
          have hcop : Nat.Coprime (p.val ^ (j + 1)) B :=
            coprime_pow_of_prime_not_dvd hpB (j + 1)
          exact hcop.dvd_of_dvd_mul_right hdvd_mul
      · right
        have hcop : Nat.Coprime (p.val ^ (j + 1)) A :=
          coprime_pow_of_prime_not_dvd hpA (j + 1)
        have hdvd_mul' : p.val ^ (j + 1) ∣ B * A := by
          rw [Nat.mul_comm]
          exact hdvd_mul
        exact hcop.dvd_of_dvd_mul_right hdvd_mul'
  · rintro (hA | hB)
    · exact dvd_trans hA (Nat.dvd_lcm_left A B)
    · exact dvd_trans hB (Nat.dvd_lcm_right A B)

/-- **Prime-Power Ceiling of `lcmUpto`**:
If `k ≥ 1` and `p^k ∣ lcmUpto M`, then `p^k ≤ M`. -/
theorem prime_pow_le_of_dvd_lcmUpto {p : Primes} {k M : ℕ}
    (hk : 1 ≤ k) (hdvd : p.val ^ k ∣ lcmUpto M) : p.val ^ k ≤ M := by
  induction M with
  | zero =>
    exfalso
    unfold lcmUpto at hdvd
    have hle := Nat.le_of_dvd Nat.one_pos hdvd
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm 1 j, Nat.pow_succ] at hle
    have hp2 := p.prop.two_le
    have hpos : 1 ≤ p.val ^ j := pow_pos p.prop.pos j
    nlinarith
  | succ m ih =>
    unfold lcmUpto at hdvd
    rcases (prime_pow_dvd_lcm_iff p k (lcmUpto m) (m + 1)).mp hdvd with hleft | hright
    · exact le_trans (ih hleft) (Nat.le_succ m)
    · exact Nat.le_of_dvd (by omega) hright

/-- **Odd Prime-Power Exclusion from `2 * lcmUpto M`**:
For every odd prime `p ≠ 2` and `k ≥ 1` with `M < p^k`, `p^k` never divides `2 * lcmUpto M`. -/
theorem not_odd_prime_pow_dvd_two_lcmUpto_of_gt {p : Primes} {k M : ℕ}
    (hp : p ≠ Primes.p2) (hk : 1 ≤ k) (hgt : M < p.val ^ k) :
    ¬ (p.val ^ k ∣ 2 * lcmUpto M) := by
  intro hdvd
  have hnot2 : ¬ (p.val ∣ 2) := by
    intro hd2
    rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two p.val hd2 with h1 | h2
    · have hp2 := p.prop.two_le
      omega
    · apply hp
      ext
      exact h2
  have hcop : Nat.Coprime (p.val ^ k) 2 := coprime_pow_of_prime_not_dvd hnot2 k
  have hdvd' : p.val ^ k ∣ lcmUpto M * 2 := by
    rw [Nat.mul_comm]
    exact hdvd
  have hdvd_lcm : p.val ^ k ∣ lcmUpto M := hcop.dvd_of_dvd_mul_right hdvd'
  have hle := prime_pow_le_of_dvd_lcmUpto hk hdvd_lcm
  omega

/-- Exact integer numerator of `lcmUpto M * harmonicH x` for `x ≤ M`. -/
def harmonicHScaled (M x : ℕ) : ℤ :=
  intIntervalSum (fun k => ((lcmUpto M / k : ℕ) : ℤ)) 1 (x + 1)

theorem mul_lcmUpto_harmonicH {x M : ℕ} (hxM : x ≤ M) :
    ((lcmUpto M : ℕ) : ℚ) * harmonicH x = (harmonicHScaled M x : ℚ) := by
  unfold harmonicH harmonicHScaled
  rw [cast_intIntervalSum, ← intervalSum_mul_const]
  apply intervalSum_congr_local
  intro k hk1 hk2
  have hdvd : k ∣ lcmUpto M := dvd_lcmUpto hk1 (by omega)
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL_q : ((lcmUpto M : ℕ) : ℚ) = (k : ℚ) * (((lcmUpto M / k : ℕ) : ℚ)) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  calc
    ((lcmUpto M : ℕ) : ℚ) * (1 / (k : ℚ))
      = ((k : ℚ) * (((lcmUpto M / k : ℕ) : ℚ))) * (1 / (k : ℚ)) := by rw [hL_q]
    _ = (((lcmUpto M / k : ℕ) : ℚ)) * ((k : ℚ) / (k : ℚ)) := by ring
    _ = (((lcmUpto M / k : ℕ) : ℚ)) * 1 := by rw [div_self hk0]
    _ = (((lcmUpto M / k : ℕ) : ℤ) : ℚ) := by rw [mul_one, Int.cast_natCast]

/-- For every `x ≤ M`, `(harmonicH x).den ∣ lcmUpto M`. -/
theorem harmonicH_den_dvd_lcmUpto {x M : ℕ} (hxM : x ≤ M) :
    (harmonicH x).den ∣ lcmUpto M :=
  den_dvd_of_mul_eq_int (mul_lcmUpto_harmonicH hxM)

/-! ### 2. Bandwidth-Constrained Multiplicative Denominator Lock (`HasMaxSpread`) -/

/-- Upper-triangular spread condition: `W(x, w) = 0` whenever `x - w > M`. -/
def HasMaxSpread (W : Kernel2D) (M : ℕ) : Prop :=
  ∀ x w : ℕ, M < x - w → W x w = 0

/-- Any kernel supported on `[a, b]` with `b - a ≤ M` satisfies `HasMaxSpread W M`. -/
theorem hasMaxSpread_of_supportedOn {W : Kernel2D} {a b M : ℕ}
    (hSupp : SupportedOn W a b) (hlen : b - a ≤ M) :
    HasMaxSpread W M := by
  intro x w hgt
  apply hSupp x w
  by_cases hw : w < a
  · exact Or.inr (Or.inr (Or.inl hw))
  · exact Or.inr (Or.inl (by omega))

/-- Exact integer numerator of `lcmUpto M * cutFlux W lo hi n` under `HasMaxSpread W M`. -/
def cutFluxSpreadScaled (W : Kernel2D) (M lo hi n : ℕ) : ℤ :=
  let L := lcmUpto M
  if lo < n ∧ n ≤ hi then
    intIntervalSum
      (fun w =>
        intIntervalSum (fun x => -2 * W x w * ((L / (x - w) : ℕ) : ℤ)) n (hi + 1))
      lo n
  else
    0

theorem mul_lcmUpto_cutFlux_of_spread {W : Kernel2D} {M : ℕ}
    (hSpread : HasMaxSpread W M) (lo hi n : ℕ) :
    ((lcmUpto M : ℕ) : ℚ) * cutFlux W lo hi n =
      (cutFluxSpreadScaled W M lo hi n : ℚ) := by
  let L := lcmUpto M
  by_cases hcond : lo < n ∧ n ≤ hi
  · unfold cutFlux cutFluxSpreadScaled
    simp only [hcond, and_self, ↓reduceIte]
    rw [cast_intIntervalSum, ← intervalSum_mul_const]
    apply intervalSum_congr_local
    intro w _ hw2
    rw [cast_intIntervalSum, ← intervalSum_mul_const]
    apply intervalSum_congr_local
    intro x hx1 _
    by_cases hle : x - w ≤ M
    · have hd1 : 1 ≤ x - w := by omega
      have hdvd : x - w ∣ L := dvd_lcmUpto hd1 hle
      have hsub0 : (((x - w : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hL_q : (L : ℚ) = (((x - w : ℕ) : ℚ)) * (((L / (x - w) : ℕ) : ℚ)) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      change (L : ℚ) * ((-2 * (W x w : ℚ)) / (((x - w : ℕ) : ℚ))) =
        ((-2 * W x w * ((L / (x - w) : ℕ) : ℤ) : ℤ) : ℚ)
      calc
        (L : ℚ) * ((-2 * (W x w : ℚ)) / (((x - w : ℕ) : ℚ)))
          = ((((x - w : ℕ) : ℚ)) * (((L / (x - w) : ℕ) : ℚ))) *
              ((-2 * (W x w : ℚ)) / (((x - w : ℕ) : ℚ))) := by rw [hL_q]
        _ = (-2 * (W x w : ℚ)) * (((L / (x - w) : ℕ) : ℚ)) *
              ((((x - w : ℕ) : ℚ)) / (((x - w : ℕ) : ℚ))) := by ring
        _ = (-2 * (W x w : ℚ)) * (((L / (x - w) : ℕ) : ℚ)) * 1 := by rw [div_self hsub0]
        _ = ((-2 * W x w * ((L / (x - w) : ℕ) : ℤ) : ℤ) : ℚ) := by
          simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast]; ring
    · have hW0 : W x w = 0 := hSpread x w (by omega)
      change (L : ℚ) * ((-2 * (W x w : ℚ)) / (((x - w : ℕ) : ℚ))) =
        ((-2 * W x w * ((L / (x - w) : ℕ) : ℤ) : ℤ) : ℚ)
      rw [hW0]
      simp
  · unfold cutFlux cutFluxSpreadScaled
    simp only [hcond, ↓reduceIte, mul_zero, Int.cast_zero]

theorem cutFlux_den_dvd_of_spread {W : Kernel2D} {M : ℕ}
    (hSpread : HasMaxSpread W M) (lo hi n : ℕ) :
    (cutFlux W lo hi n).den ∣ lcmUpto M :=
  den_dvd_of_mul_eq_int (mul_lcmUpto_cutFlux_of_spread hSpread lo hi n)

/-- Under `HasMaxSpread W M`, every intrinsic prime exponent `primeExp W lo hi p` has
denominator dividing `lcmUpto M`. -/
theorem primeExp_den_dvd_of_spread {W : Kernel2D} {M : ℕ}
    (hSpread : HasMaxSpread W M) (lo hi : ℕ) (p : Primes) :
    (primeExp W lo hi p).den ∣ lcmUpto M := by
  let z : ℤ :=
    intIntervalSum (fun n => ofPosNat n p * cutFluxSpreadScaled W M lo hi n) (lo + 1) (hi + 1)
  have hmul : ((lcmUpto M : ℕ) : ℚ) * primeExp W lo hi p = (z : ℚ) := by
    unfold primeExp
    dsimp [z]
    rw [cast_intIntervalSum, ← intervalSum_mul_const]
    apply intervalSum_congr_local
    intro n _ _
    have hcut := mul_lcmUpto_cutFlux_of_spread hSpread lo hi n
    push_cast
    calc
      ((lcmUpto M : ℕ) : ℚ) * ((ofPosNat n p : ℚ) * cutFlux W lo hi n)
        = (ofPosNat n p : ℚ) * (((lcmUpto M : ℕ) : ℚ) * cutFlux W lo hi n) := by ring
      _ = (ofPosNat n p : ℚ) * (cutFluxSpreadScaled W M lo hi n : ℚ) := by rw [hcut]
  exact den_dvd_of_mul_eq_int hmul

/-! ### 3. Chiral Odd-Even Pairing & Additive Half-Horizon Compression -/

/-- **Chiral Odd-Even Pairing Predicate**:
On `(N, 2N]` with `N = 2H`, consecutive odd and even diagonal charges cancel pairwise:
`D(N + 2r + 1) + D(N + 2r + 2) = 0` for all `0 ≤ r < H`. -/
def IsChiralPaired (D : ℕ → ℤ) (N H : ℕ) : Prop :=
  N = 2 * H ∧ ∀ r : ℕ, r < H → D (N + 2 * r + 1) + D (N + 2 * r + 2) = 0

/-- Pairwise telescoping of `∑_{x=a+1}^{a+2m} D(x) H_x` into pure even-offset denominators. -/
theorem even_pair_harmonic_sum (D : ℕ → ℤ) (a m : ℕ)
    (hPair : ∀ r : ℕ, r < m → D (a + 2 * r + 1) + D (a + 2 * r + 2) = 0) :
    intervalSum (fun x => (D x : ℚ) * harmonicH x) (a + 1) (a + 2 * m + 1) =
      intervalSum
        (fun r => (D (a + 2 * r + 2) : ℚ) / (((a + 2 * r + 2 : ℕ) : ℚ)))
        0 m := by
  induction m with
  | zero =>
    have h0 : a + 2 * 0 + 1 = a + 1 := by omega
    rw [h0, intervalSum_self, intervalSum_self]
  | succ k ih =>
    have hstep1 : a + 2 * (k + 1) + 1 = (a + 2 * k + 2) + 1 := by omega
    have hstep2 : a + 2 * k + 2 = (a + 2 * k + 1) + 1 := by omega
    rw [hstep1,
        intervalSum_succ_right (by omega : a + 1 ≤ a + 2 * k + 2),
        hstep2,
        intervalSum_succ_right (by omega : a + 1 ≤ a + 2 * k + 1),
        ih (fun r hr => hPair r (by omega)),
        intervalSum_succ_right (Nat.zero_le k)]
    have hsum0 := hPair k (Nat.lt_succ_self k)
    have hD_neg : (D (a + 2 * k + 1) : ℚ) = -(D (a + 2 * k + 1 + 1) : ℚ) := by
      have hcast : ((D (a + 2 * k + 1) + D (a + 2 * k + 2) : ℤ) : ℚ) = 0 := by
        rw [hsum0]; rfl
      rw [← hstep2]
      push_cast at hcast ⊢
      linarith
    rw [harmonicH_succ (a + 2 * k + 1), hD_neg]
    have hidx : a + 2 * k + 1 + 1 = a + 2 * k + 2 := by omega
    rw [hidx]
    ring

/-- **Chiral Upper-Octave Cancellation Identity**:
Under `IsChiralPaired D N H`, all odd harmonic denominators `1 / (2j + 1)` in `(N, 2N]` vanish
identically, collapsing `∑_{x=N+1}^{2N} D(x) H_x` to `∑_{r=0}^{H-1} D(N+2r+2) / (2(H+r+1))`. -/
theorem chiral_upper_harmonic_sum_eq {D : ℕ → ℤ} {N H : ℕ}
    (hChir : IsChiralPaired D N H) :
    intervalSum (fun x => (D x : ℚ) * harmonicH x) (N + 1) (2 * N + 1) =
      intervalSum
        (fun r => (D (N + 2 * r + 2) : ℚ) / (((2 * (H + r + 1) : ℕ) : ℚ)))
        0 H := by
  have h2N : 2 * N + 1 = N + 2 * H + 1 := by
    have hN := hChir.1
    omega
  rw [h2N, even_pair_harmonic_sum D N H hChir.2]
  apply intervalSum_congr_local
  intro r _ _
  have heven : N + 2 * r + 2 = 2 * (H + r + 1) := by
    have hN := hChir.1
    omega
  congr 2

/-- Exact integer numerator of `(2 * lcmUpto N) * addSlot W lo (2 * N)` under chiral pairing. -/
def chiralAddSlotScaled (W : Kernel2D) (lo N H : ℕ) : ℤ :=
  2 * intIntervalSum (fun x => diagCharge W x * harmonicHScaled N x) lo (N + 1) +
    intIntervalSum
      (fun r => diagCharge W (N + 2 * r + 2) * ((lcmUpto N / (H + r + 1) : ℕ) : ℤ))
      0 H

theorem mul_two_lcmUpto_addSlot_chiral {W : Kernel2D} {lo N H : ℕ}
    (hlo : lo ≤ N) (hChir : IsChiralPaired (diagCharge W) N H) :
    ((2 * lcmUpto N : ℕ) : ℚ) * addSlot W lo (2 * N) =
      (chiralAddSlotScaled W lo N H : ℚ) := by
  unfold addSlot chiralAddSlotScaled
  rw [← intervalSum_add_adjacent
        (by omega : lo ≤ N + 1) (by omega : N + 1 ≤ 2 * N + 1)
        (fun x => (diagCharge W x : ℚ) * harmonicH x),
      mul_add, Int.cast_add]
  congr 1
  · rw [Int.cast_mul, cast_intIntervalSum]
    have h2L : ((2 * lcmUpto N : ℕ) : ℚ) = 2 * ((lcmUpto N : ℕ) : ℚ) := by push_cast; ring
    rw [h2L, mul_assoc]
    congr 1
    rw [← intervalSum_mul_const]
    apply intervalSum_congr_local
    intro x _ hx_lt
    have hmul := mul_lcmUpto_harmonicH (M := N) (by omega : x ≤ N)
    push_cast
    calc
      ((lcmUpto N : ℕ) : ℚ) * ((diagCharge W x : ℚ) * harmonicH x)
        = (diagCharge W x : ℚ) * (((lcmUpto N : ℕ) : ℚ) * harmonicH x) := by ring
      _ = (diagCharge W x : ℚ) * (harmonicHScaled N x : ℚ) := by rw [hmul]
  · rw [chiral_upper_harmonic_sum_eq hChir, cast_intIntervalSum, ← intervalSum_mul_const]
    apply intervalSum_congr_local
    intro r _ hr_lt
    let d := H + r + 1
    have hd1 : 1 ≤ d := by omega
    have hdN : d ≤ N := by
      have hN := hChir.1
      omega
    have hdvd : d ∣ lcmUpto N := dvd_lcmUpto hd1 hdN
    have hd2_ne : (((2 * d : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2L_nat : 2 * lcmUpto N = (2 * d) * (lcmUpto N / d) := by
      calc
        2 * lcmUpto N = 2 * (d * (lcmUpto N / d)) := by rw [Nat.mul_div_cancel' hdvd]
        _ = (2 * d) * (lcmUpto N / d) := (Nat.mul_assoc 2 d _).symm
    have h2L_q : ((2 * lcmUpto N : ℕ) : ℚ) =
        (((2 * d : ℕ) : ℚ)) * (((lcmUpto N / d : ℕ) : ℚ)) := by
      exact_mod_cast h2L_nat
    change ((2 * lcmUpto N : ℕ) : ℚ) *
        ((diagCharge W (N + 2 * r + 2) : ℚ) / (((2 * d : ℕ) : ℚ))) =
      ((diagCharge W (N + 2 * r + 2) * ((lcmUpto N / d : ℕ) : ℤ) : ℤ) : ℚ)
    calc
      ((2 * lcmUpto N : ℕ) : ℚ) *
          ((diagCharge W (N + 2 * r + 2) : ℚ) / (((2 * d : ℕ) : ℚ)))
        = ((((2 * d : ℕ) : ℚ)) * (((lcmUpto N / d : ℕ) : ℚ))) *
            ((diagCharge W (N + 2 * r + 2) : ℚ) / (((2 * d : ℕ) : ℚ))) := by rw [h2L_q]
      _ = (diagCharge W (N + 2 * r + 2) : ℚ) * (((lcmUpto N / d : ℕ) : ℚ)) *
            ((((2 * d : ℕ) : ℚ)) / (((2 * d : ℕ) : ℚ))) := by ring
      _ = (diagCharge W (N + 2 * r + 2) : ℚ) * (((lcmUpto N / d : ℕ) : ℚ)) * 1 := by
            rw [div_self hd2_ne]
      _ = ((diagCharge W (N + 2 * r + 2) * ((lcmUpto N / d : ℕ) : ℤ) : ℤ) : ℚ) := by
        rw [Int.cast_mul, Int.cast_natCast]; ring

/-- **Chiral Additive Half-Horizon Denominator Lock**:
Whenever `lo ≤ N` and `IsChiralPaired (diagCharge W) N H`, the additive slot denominator satisfies
`(addSlot W lo (2 * N)).den ∣ 2 * lcmUpto N`. -/
theorem addSlot_chiral_den_dvd {W : Kernel2D} {lo N H : ℕ}
    (hlo : lo ≤ N) (hChir : IsChiralPaired (diagCharge W) N H) :
    (addSlot W lo (2 * N)).den ∣ 2 * lcmUpto N :=
  den_dvd_of_mul_eq_int (mul_two_lcmUpto_addSlot_chiral hlo hChir)

/-! ### 4. Joint Global Denominator `Q_global` & Pure-Octave (`N = 2^m`) Specialization -/

/-- Least common multiple of `(primeExp W lo hi p).den` across a finite list of primes `ps`. -/
def lcmPrimeExpDen (W : Kernel2D) (lo hi : ℕ) : List Primes → ℕ
  | [] => 1
  | p :: ps => Nat.lcm (primeExp W lo hi p).den (lcmPrimeExpDen W lo hi ps)

/-- Joint dual-register denominator `Q_global = lcm((addSlot W lo hi).den, Q_mult(ps))`. -/
def globalDenom (W : Kernel2D) (lo hi : ℕ) (ps : List Primes) : ℕ :=
  Nat.lcm (addSlot W lo hi).den (lcmPrimeExpDen W lo hi ps)

theorem addSlot_den_dvd_globalDenom (W : Kernel2D) (lo hi : ℕ) (ps : List Primes) :
    (addSlot W lo hi).den ∣ globalDenom W lo hi ps :=
  Nat.dvd_lcm_left _ _

theorem primeExp_den_dvd_lcmPrimeExpDen (W : Kernel2D) (lo hi : ℕ)
    {p : Primes} {ps : List Primes} (hp : p ∈ ps) :
    (primeExp W lo hi p).den ∣ lcmPrimeExpDen W lo hi ps := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    unfold lcmPrimeExpDen
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (ih hmem) (Nat.dvd_lcm_right _ _)

theorem primeExp_den_dvd_globalDenom (W : Kernel2D) (lo hi : ℕ)
    {p : Primes} {ps : List Primes} (hp : p ∈ ps) :
    (primeExp W lo hi p).den ∣ globalDenom W lo hi ps :=
  dvd_trans (primeExp_den_dvd_lcmPrimeExpDen W lo hi hp) (Nat.dvd_lcm_right _ _)

theorem lcmPrimeExpDen_dvd_of_spread {W : Kernel2D} {M : ℕ}
    (hSpread : HasMaxSpread W M) (lo hi : ℕ) (ps : List Primes) :
    lcmPrimeExpDen W lo hi ps ∣ lcmUpto M := by
  induction ps with
  | nil =>
    unfold lcmPrimeExpDen
    exact Nat.one_dvd _
  | cons p qs ih =>
    unfold lcmPrimeExpDen
    exact Nat.lcm_dvd (primeExp_den_dvd_of_spread hSpread lo hi p) ih

/-- **Global Dual-Register Half-Horizon Denominator Lock (`Q_global ∣ 2 * L_N`)**:
If `lo ≤ N`, `IsChiralPaired (diagCharge W) N H`, and `HasMaxSpread W N`, then for any list of
primes `ps`, `globalDenom W lo (2 * N) ps ∣ 2 * lcmUpto N`. -/
theorem globalDenom_chiral_dvd_two_lcmUpto {W : Kernel2D} {lo N H : ℕ}
    (hlo : lo ≤ N) (hChir : IsChiralPaired (diagCharge W) N H)
    (hSpread : HasMaxSpread W N) (ps : List Primes) :
    globalDenom W lo (2 * N) ps ∣ 2 * lcmUpto N := by
  unfold globalDenom
  apply Nat.lcm_dvd (addSlot_chiral_den_dvd hlo hChir)
  exact dvd_trans (lcmPrimeExpDen_dvd_of_spread hSpread lo (2 * N) ps)
    (dvd_mul_left (lcmUpto N) 2)

/-- Pure dyadic octave chiral pairing predicate at `N = 2^m` (`H = 2^{m-1}`). -/
def IsChiralPairedOctave (D : ℕ → ℤ) (m : ℕ) : Prop :=
  ∀ r : ℕ, r < 2 ^ (m - 1) →
    D (2 ^ m + 2 * r + 1) + D (2 ^ m + 2 * r + 2) = 0

theorem isChiralPaired_of_octave {D : ℕ → ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hOct : IsChiralPairedOctave D m) :
    IsChiralPaired D (2 ^ m) (2 ^ (m - 1)) := by
  refine ⟨?_, hOct⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hsub : 1 + k - 1 = k := by omega
  rw [hsub, Nat.add_comm 1 k, Nat.pow_succ, Nat.mul_comm]

/-- **Pure-Octave (`N = 2^m`) Full-Slot Denominator Compression Theorem**:
For every octave `m ≥ 1`, `lo ≤ 2^m`, chiral diagonal pairing `IsChiralPairedOctave`, and
spread `HasMaxSpread W (2^m)`, both `addSlot` and `globalDenom` divide `2 * lcmUpto (2^m)`. -/
theorem chiral_octave_denom_lock {W : Kernel2D} {lo m : ℕ}
    (hm : 1 ≤ m) (hlo : lo ≤ 2 ^ m)
    (hOct : IsChiralPairedOctave (diagCharge W) m)
    (hSpread : HasMaxSpread W (2 ^ m)) (ps : List Primes) :
    (addSlot W lo (2 * 2 ^ m)).den ∣ 2 * lcmUpto (2 ^ m) ∧
      globalDenom W lo (2 * 2 ^ m) ps ∣ 2 * lcmUpto (2 ^ m) := by
  have hChir := isChiralPaired_of_octave hm hOct
  exact ⟨addSlot_chiral_den_dvd hlo hChir,
         globalDenom_chiral_dvd_two_lcmUpto hlo hChir hSpread ps⟩

/-- **Pure-Octave Odd Prime-Power Exclusion Theorem**:
Under the hypotheses of `chiral_octave_denom_lock`, no odd prime power `p^k > 2^m` (`p ≠ 2, k ≥ 1`)
divides `(addSlot W lo (2 * 2^m)).den` or `globalDenom W lo (2 * 2^m) ps`. -/
theorem chiral_octave_odd_prime_pow_exclusion {W : Kernel2D} {lo m k : ℕ} {p : Primes}
    (hm : 1 ≤ m) (hlo : lo ≤ 2 ^ m)
    (hOct : IsChiralPairedOctave (diagCharge W) m)
    (hSpread : HasMaxSpread W (2 ^ m)) (ps : List Primes)
    (hp : p ≠ Primes.p2) (hk : 1 ≤ k) (hgt : 2 ^ m < p.val ^ k) :
    ¬ (p.val ^ k ∣ (addSlot W lo (2 * 2 ^ m)).den) ∧
      ¬ (p.val ^ k ∣ globalDenom W lo (2 * 2 ^ m) ps) := by
  obtain ⟨hadd, hglob⟩ := chiral_octave_denom_lock hm hlo hOct hSpread ps
  have hnot := not_odd_prime_pow_dvd_two_lcmUpto_of_gt hp hk hgt
  exact ⟨fun h => hnot (dvd_trans h hadd), fun h => hnot (dvd_trans h hglob)⟩

end Horizon

end ConstructiveContinuum
