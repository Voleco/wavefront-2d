/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Valuation.HarmonicLog
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Isolated `q`-Adic Poles via Bertrand--Chebyshev (`ChebyshevPole`)

File path: `ConstructiveContinuum/Valuation/ChebyshevPole.lean`

This file formalizes Step 1 of Theorem 5.3 without relying on `padicValRat`:
For any budget `B ≥ 1`, prime `q`, and target exponent `m ≥ 1`, choosing `M` above `m` and
`2B` and invoking Bertrand's postulate on `N = q^M / B` produces a prime `p` such that
`wtLogPrime B p = r / (q^M * s)` with `gcd(|r|, q) = gcd(s, q) = 1`.
Scaling by `q^(M - m) * s` yields an exact `PrimeVec` element realizing `r / q^m` for every
`m : ℕ` (including `m = 0`), providing a turnkey algebraic hook for `DiscreteLog.lean`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Valuation

/-- Elementary representation of a rational having `q`-adic valuation `≥ -(M - 1)`:
`x = a / (q^(M - 1) * b)` with `b > 0` and `gcd(b, q) = 1`. -/
def HasBoundedPole (q M : ℕ) (x : ℚ) : Prop :=
  ∃ a : ℤ, ∃ b : ℕ, 0 < b ∧ Nat.Coprime b q ∧
    x = (a : ℚ) / (((q ^ (M - 1) * b : ℕ) : ℚ))

/-- Exact isolated `q^M` pole representation:
`x = r / (q^M * s)` with `s > 0`, `gcd(|r|, q) = 1`, and `gcd(s, q) = 1`. -/
def HasExactPole (q M : ℕ) (x : ℚ) : Prop :=
  ∃ r : ℤ, ∃ s : ℕ, 0 < s ∧ Nat.Coprime r.natAbs q ∧ Nat.Coprime s q ∧
    x = (r : ℚ) / (((q ^ M * s : ℕ) : ℚ))

theorem hasBoundedPole_zero (q M : ℕ) : HasBoundedPole q M 0 := by
  refine ⟨0, 1, Nat.one_pos, Nat.coprime_one_left q, ?_⟩
  simp

theorem hasBoundedPole_add {q M : ℕ} {x y : ℚ}
    (hx : HasBoundedPole q M x) (hy : HasBoundedPole q M y) :
    HasBoundedPole q M (x + y) := by
  rcases hx with ⟨a₁, b₁, hb₁_pos, hb₁_cop, rfl⟩
  rcases hy with ⟨a₂, b₂, hb₂_pos, hb₂_cop, rfl⟩
  by_cases hq0 : q = 0
  · subst hq0
    have hb₁1 : b₁ = 1 := (Nat.gcd_zero_right b₁).symm.trans hb₁_cop
    have hb₂1 : b₂ = 1 := (Nat.gcd_zero_right b₂).symm.trans hb₂_cop
    subst hb₁1; subst hb₂1
    refine ⟨a₁ + a₂, 1, Nat.one_pos, hb₁_cop, ?_⟩
    push_cast
    rw [add_div]
  · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
    refine ⟨a₁ * (b₂ : ℤ) + a₂ * (b₁ : ℤ), b₁ * b₂, Nat.mul_pos hb₁_pos hb₂_pos,
      hb₁_cop.mul_left hb₂_cop, ?_⟩
    have hpow0 : ((q ^ (M - 1) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (pow_pos hq_pos _))
    have hb₁0 : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb₁_pos)
    have hb₂0 : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb₂_pos)
    push_cast
    field_simp [hpow0, hb₁0, hb₂0]

theorem hasBoundedPole_intervalSum {q M a b : ℕ} {f : ℕ → ℚ}
    (hf : ∀ k, a ≤ k → k < b → HasBoundedPole q M (f k)) :
    HasBoundedPole q M (intervalSum f a b) := by
  by_cases hab : a ≤ b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero =>
      rw [Nat.add_zero, intervalSum_self]
      exact hasBoundedPole_zero q M
    | succ m ih =>
      rw [← Nat.add_assoc, intervalSum_succ_right (by omega)]
      exact hasBoundedPole_add
        (ih fun k hk1 hk2 => hf k hk1 (by omega))
        (hf (a + m) (by omega) (by omega))
  · rw [intervalSum_eq_zero_of_le (by omega)]
    exact hasBoundedPole_zero q M

/-- Factor a positive integer `k` into `q^e * b` with `b > 0` and `gcd(b, q) = 1`. -/
theorem factor_prime_power_bound (q : Primes) {k : ℕ} (hk : 0 < k) :
    ∃ e b : ℕ, 0 < b ∧ Nat.Coprime b q.val ∧ k = q.val ^ e * b := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hdvd : q.val ∣ k
    · obtain ⟨m, rfl⟩ := hdvd
      have hq_gt1 : 1 < q.val := q.prop.one_lt
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hk
        · exact hpos
      have hm_lt : m < q.val * m := by nlinarith [hq_gt1, hm_pos]
      obtain ⟨e, b, hb_pos, hb_cop, rfl⟩ := ih m hm_lt hm_pos
      refine ⟨e + 1, b, hb_pos, hb_cop, ?_⟩
      rw [pow_succ', mul_assoc]
    · refine ⟨0, k, hk, ?_, by simp⟩
      exact (q.prop.coprime_iff_not_dvd.mpr hdvd).symm

/-- Any reciprocal `1 / k` (`k > 0`) not divisible by `q^M` (`M ≥ 1`) satisfies
`HasBoundedPole q M (1 / k)`. -/
theorem hasBoundedPole_inv_of_not_dvd (q : Primes) {M k : ℕ} (hM : 1 ≤ M) (hk : 0 < k)
    (hnot : ¬(q.val ^ M ∣ k)) : HasBoundedPole q.val M (1 / (k : ℚ)) := by
  obtain ⟨e, b, hb_pos, hb_cop, rfl⟩ := factor_prime_power_bound q hk
  have he_lt : e < M := by
    by_contra hge
    have hm_le : M ≤ e := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm_le
    apply hnot
    rw [pow_add, mul_assoc]
    exact dvd_mul_right (q.val ^ M) _
  have he_le : e ≤ M - 1 := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le he_le
  refine ⟨((q.val ^ d : ℕ) : ℤ), b, hb_pos, hb_cop, ?_⟩
  have hq0 : (q.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt q.prop.pos)
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb_pos)
  have hpow_eq : M - 1 = e + d := hd
  rw [hpow_eq, pow_add]
  push_cast
  field_simp [hq0, hb0]

/-- Ultrametric dominance: adding `1 / q^M` (`M ≥ 1`) to a `HasBoundedPole q M` rational
produces an exact isolated `q^M` pole `HasExactPole q M`. -/
theorem hasExactPole_of_add_bounded (q : Primes) {M : ℕ} (hM : 1 ≤ M) {y : ℚ}
    (hy : HasBoundedPole q.val M y) :
    HasExactPole q.val M (1 / ((q.val ^ M : ℕ) : ℚ) + y) := by
  rcases hy with ⟨a, b, hb_pos, hb_cop, rfl⟩
  let r : ℤ := (b : ℤ) + (q.val : ℤ) * a
  refine ⟨r, b, hb_pos, ?_, hb_cop, ?_⟩
  · -- Prove `Coprime r.natAbs q.val` via prime non-divisibility in `ℤ`
    rw [Nat.coprime_comm, q.prop.coprime_iff_not_dvd]
    intro hdvd_nat
    have hdvd_int : (q.val : ℤ) ∣ r := Int.natCast_dvd.mpr hdvd_nat
    have hdvd_qa : (q.val : ℤ) ∣ (q.val : ℤ) * a := dvd_mul_right _ _
    have hdvd_b_int : (q.val : ℤ) ∣ (b : ℤ) := by
      have hsub : (b : ℤ) = r - (q.val : ℤ) * a := by dsimp only [r]; ring
      rw [hsub]
      exact dvd_sub hdvd_int hdvd_qa
    have hdvd_b : q.val ∣ b := Int.natCast_dvd_natCast.mp hdvd_b_int
    have hnot_b : ¬(q.val ∣ b) := q.prop.coprime_iff_not_dvd.mp hb_cop.symm
    exact hnot_b hdvd_b
  · have hpow : q.val ^ M = q.val ^ (M - 1) * q.val := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega]
      exact pow_succ q.val (M - 1)
    have hq0 : (q.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt q.prop.pos)
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb_pos)
    dsimp only [r]
    rw [hpow]
    push_cast
    field_simp [hq0, hb0]

/-- Elementary inequality `n < q^n` for `q ≥ 2` and every `n : ℕ`. -/
theorem lt_pow_of_two_le {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : n < q ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc
      k + 1 < 2 * q ^ k := by omega
      _ ≤ q * q ^ k := Nat.mul_le_mul_right _ hq
      _ = q ^ (k + 1) := (pow_succ' q k).symm

/-- **Step 1 of Theorem 5.3 (Existence of Isolated `q^M` Pole)**:
For every budget `B ≥ 1`, prime `q`, and target exponent `m ≥ 1`, there exist an exponent
`M ≥ m` and a prime `p` such that `wtLogPrime B p` satisfies `HasExactPole q.val M`. -/
theorem exists_prime_wtLogPrime_exactPole {B : ℕ} (hB : 0 < B) (q : Primes)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ M p, m ≤ M ∧ HasExactPole q.val M (wtLogPrime B p) := by
  have hq2 : 2 ≤ q.val := q.prop.two_le
  let M : ℕ := m + 4 * B + 2 * q.val * B
  have hm_le : m ≤ M :=
    le_trans (Nat.le_add_right m (4 * B)) (Nat.le_add_right _ _)
  have hM1 : 1 ≤ M := le_trans hm hm_le
  have hpow_gt : M < q.val ^ M := lt_pow_of_two_le hq2 M
  have h4B_le_M : 4 * B ≤ M :=
    le_trans (Nat.le_add_left (4 * B) m) (Nat.le_add_right _ _)
  have h2qB_le_M : 2 * q.val * B ≤ M := Nat.le_add_left _ _
  have hqM_gt_4B : 4 * B < q.val ^ M := lt_of_le_of_lt h4B_le_M hpow_gt
  have hqM_gt_2qB : 2 * q.val * B < q.val ^ M := lt_of_le_of_lt h2qB_le_M hpow_gt
  let N : ℕ := q.val ^ M / B
  have hN_mul_le : N * B ≤ q.val ^ M := Nat.div_mul_le_self (q.val ^ M) B
  have hqM_lt_N1 : q.val ^ M < (N + 1) * B := by
    have hmod := Nat.div_add_mod (q.val ^ M) B
    have hrem : q.val ^ M % B < B := Nat.mod_lt _ hB
    have hcomm : B * N = N * B := Nat.mul_comm B N
    dsimp only [N] at hcomm ⊢
    nlinarith [hmod, hrem, hcomm]
  have hN_ge_4 : 4 ≤ N := by
    by_contra hlt4
    have hN3 : N + 1 ≤ 4 := by omega
    have hle4B : (N + 1) * B ≤ 4 * B := Nat.mul_le_mul_right B hN3
    omega
  have hN_ge_2q : 2 * q.val ≤ N := by
    by_contra hlt2q
    have hle : (N + 1) * B ≤ 2 * q.val * B := Nat.mul_le_mul_right B (by omega)
    omega
  -- Invoke Bertrand's Postulate: prime `pval` with `N < pval ≤ 2 * N`
  -- (`pval < 2 * N` since `N ≥ 4`)
  obtain ⟨pval, hp_prime, hN_lt_p, hp_le_2N⟩ :=
    Nat.exists_prime_lt_and_le_two_mul N (by omega)
  have hp_lt_2N : pval < 2 * N := by
    rcases eq_or_lt_of_le hp_le_2N with heq | hlt
    · exfalso
      have hdvd2 : 2 ∣ pval := by rw [heq]; exact dvd_mul_right 2 N
      rcases hp_prime.eq_one_or_self_of_dvd 2 hdvd2 with h1 | h2eq
      · omega
      · omega
    · exact hlt
  let p : Primes := ⟨pval, hp_prime⟩
  refine ⟨M, p, hm_le, ?_⟩
  -- Range bounds: `B + 1 ≤ q^M < p * B < 2 * q^M`
  have hqM_ge_B1 : B + 1 ≤ q.val ^ M := by omega
  have hqM_lt_pB : q.val ^ M < p.val * B := by
    have hNp1 : N + 1 ≤ p.val := by dsimp only [p]; omega
    exact lt_of_lt_of_le hqM_lt_N1 (Nat.mul_le_mul_right B hNp1)
  have hpB_lt_2qM : p.val * B < 2 * q.val ^ M := by
    calc
      p.val * B < (2 * N) * B :=
        (Nat.mul_lt_mul_right hB).mpr hp_lt_2N
      _ = 2 * (N * B) := Nat.mul_assoc 2 N B
      _ ≤ 2 * q.val ^ M := Nat.mul_le_mul_left 2 hN_mul_le
  -- Split `intervalSum` around the unique pole `k = q^M`
  have hsplit1 :=
    (intervalSum_add_adjacent hqM_ge_B1 (Nat.le_of_lt hqM_lt_pB)
      (fun k => 1 / (k : ℚ))).symm
  have hsplit2 :=
    intervalSum_succ_left hqM_lt_pB (fun k => 1 / (k : ℚ))
  have hexp_eq : wtLogPrime B p =
      1 / ((q.val ^ M : ℕ) : ℚ) +
        (1 / (2 * (B : ℚ)) +
          intervalSum (fun k => 1 / (k : ℚ)) (B + 1) (q.val ^ M) +
          intervalSum (fun k => 1 / (k : ℚ)) (q.val ^ M + 1) (p.val * B) +
          1 / (2 * ((p.val * B : ℕ) : ℚ))) := by
    rw [wtLogPrime_eq_harmonic hB p, hsplit1, hsplit2]
    ring
  rw [hexp_eq]
  apply hasExactPole_of_add_bounded q hM1
  -- Show each of the four remaining pieces satisfies `HasBoundedPole q.val M`
  have hnot_2B : ¬(q.val ^ M ∣ 2 * B) := by
    intro hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hnot_2pB : ¬(q.val ^ M ∣ 2 * (p.val * B)) := by
    intro hdvd
    have hp_gt_q : q.val < p.val := by dsimp only [p]; omega
    have hcop_pq : Nat.Coprime p.val q.val :=
      (hp_prime.coprime_iff_not_dvd.mpr fun hd => by
        have hle := Nat.le_of_dvd (by omega) hd
        omega)
    have hcop_pow : Nat.Coprime (q.val ^ M) p.val :=
      (hcop_pq.pow_right M).symm
    have heq_mul : 2 * (p.val * B) = p.val * (2 * B) := by ring
    rw [heq_mul] at hdvd
    exact hnot_2B (hcop_pow.dvd_of_dvd_mul_left hdvd)
  have hbnd_left : HasBoundedPole q.val M (1 / (2 * (B : ℚ))) := by
    have hcast : (2 * (B : ℚ)) = ((2 * B : ℕ) : ℚ) := by push_cast; ring
    rw [hcast]
    exact hasBoundedPole_inv_of_not_dvd q hM1 (by omega) hnot_2B
  have hbnd_right : HasBoundedPole q.val M (1 / (2 * ((p.val * B : ℕ) : ℚ))) := by
    have hcast : (2 * ((p.val * B : ℕ) : ℚ)) = ((2 * (p.val * B) : ℕ) : ℚ) := by
      push_cast; ring
    rw [hcast]
    exact hasBoundedPole_inv_of_not_dvd q hM1 (by omega) hnot_2pB
  have hbnd_sum1 :
      HasBoundedPole q.val M
        (intervalSum (fun k => 1 / (k : ℚ)) (B + 1) (q.val ^ M)) := by
    apply hasBoundedPole_intervalSum
    intro k hk1 hk2
    apply hasBoundedPole_inv_of_not_dvd q hM1 (by omega)
    intro hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hbnd_sum2 :
      HasBoundedPole q.val M
        (intervalSum (fun k => 1 / (k : ℚ)) (q.val ^ M + 1) (p.val * B)) := by
    apply hasBoundedPole_intervalSum
    intro k hk1 hk2
    apply hasBoundedPole_inv_of_not_dvd q hM1 (by omega)
    intro hdvd
    obtain ⟨c, rfl⟩ := hdvd
    rcases c with _ | _ | c'
    · omega
    · rw [Nat.mul_one] at hk1; omega
    · have hge2 : 2 * q.val ^ M ≤ q.val ^ M * (c' + 1 + 1) := by
        calc
          2 * q.val ^ M = q.val ^ M * 2 := Nat.mul_comm _ _
          _ ≤ q.val ^ M * (c' + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
      exact absurd (lt_of_lt_of_le (lt_trans hk2 hpB_lt_2qM) hge2) (lt_irrefl _)
  exact hasBoundedPole_add
    (hasBoundedPole_add (hasBoundedPole_add hbnd_left hbnd_sum1) hbnd_sum2)
    hbnd_right

/-- **Turnkey Exact-Order Pole Hook for `DiscreteLog.lean`**:
For every budget `B ≥ 1`, prime `q`, and target order `m : ℕ` (including `m = 0`), there exist
a state `v : PrimeVec` and an integer `r : ℤ` coprime to `q` such that
`wtLog B v = r / q^m`. -/
theorem exists_wtLog_eq_div_prime_pow {B : ℕ} (hB : 0 < B) (q : Primes) (m : ℕ) :
    ∃ v : PrimeVec, ∃ r : ℤ,
      Nat.Coprime r.natAbs q.val ∧
      wtLog B v = (r : ℚ) / ((q.val ^ m : ℕ) : ℚ) := by
  obtain ⟨M, p, hM_ge, r, s, hs_pos, hr_cop, _, hpole⟩ :=
    exists_prime_wtLogPrime_exactPole hB q (show 1 ≤ m + 1 by omega)
  have hm_le_M : m ≤ M := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm_le_M
  let z : ℤ := ((q.val ^ d * s : ℕ) : ℤ)
  refine ⟨PrimeVec.single p z, r, hr_cop, ?_⟩
  have hq0 : (q.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt q.prop.pos)
  have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs_pos)
  rw [wtLog_single, hpole, hd, pow_add]
  dsimp only [z]
  push_cast
  field_simp [hq0, hs0]

end Valuation

end ConstructiveContinuum
