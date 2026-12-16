/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Valuation.LogCalibration
public import ConstructiveContinuum.Valuation.ChebyshevPole
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Bézout Subgroup Criterion and Exact Pre-Limit Surjectivity (`DiscreteLog`)

File path: `ConstructiveContinuum/Valuation/DiscreteLog.lean`

This file serves as the top-level facade of the `DiscreteLog` subsystem and completes Steps 2
and 3 of Theorem 5.3 of the manuscript:
1. **General Bézout Surjectivity Criterion (`surjective_of_pos_and_prime_pow_poles`,
   `surjective_of_pos_and_exactPoles`)**: Any additive group homomorphism `f : A →+ ℚ` admitting
   a positive value and isolated `q`-adic poles at all orders satisfies `1 ∈ range f` (Step 2)
   and `1 / D ∈ range f` for every `D ≥ 1` via partial-fraction Bézout decomposition (Step 3),
   hence is strictly surjective onto `ℚ`.
2. **Pre-Limit Exact Surjectivity (`wtLog_surjective`, `dLog_surjective`,
   `haarMeasure_surjective`)**: Combining `LogCalibration` (`0 < wtLog B (dEVec B)`) and
   `ChebyshevPole` (`exists_wtLog_eq_div_prime_pow`) proves `dLog B : PrimeVec → ℚ` is strictly
   surjective for every finite budget `B ≥ 1`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Valuation

/-! ### 1. General Bézout Subgroup Surjectivity Criterion -/

/-- Linear combination rule for additive homomorphisms `f : A →+ ℚ`. -/
theorem hom_linear_comb {A : Type*} [AddCommGroup A] (f : A →+ ℚ)
    (u v : ℤ) (a b : A) :
    f (u • a + v • b) = (u : ℚ) * f a + (v : ℚ) * f b := by
  simp only [map_add, map_zsmul, zsmul_eq_mul]

/-- Normalize the numerator `r : ℤ` of a prime-power pole `r / q^m` to a natural number `k : ℕ`
coprime to `q` by negating the group element when `r < 0`. -/
theorem exists_nat_div_prime_pow {A : Type*} [AddCommGroup A] (f : A →+ ℚ)
    (hpole : ∀ (q : Primes) (m : ℕ), ∃ a : A, ∃ r : ℤ,
      Nat.Coprime r.natAbs q.val ∧ f a = (r : ℚ) / ((q.val ^ m : ℕ) : ℚ))
    (q : Primes) (m : ℕ) :
    ∃ a : A, ∃ k : ℕ,
      Nat.Coprime k q.val ∧ f a = (k : ℚ) / ((q.val ^ m : ℕ) : ℚ) := by
  obtain ⟨a, r, hcop, hfa⟩ := hpole q m
  rcases le_or_gt 0 r with hr | hr
  · refine ⟨a, r.natAbs, hcop, ?_⟩
    have hr_eq : (r.natAbs : ℤ) = r := by omega
    have hr_q : (r.natAbs : ℚ) = (r : ℚ) := by
      rw [← Int.cast_natCast, hr_eq]
    rw [hr_q, hfa]
  · refine ⟨-a, r.natAbs, hcop, ?_⟩
    have hr_eq : (r.natAbs : ℤ) = -r := by omega
    have hr_q : (r.natAbs : ℚ) = -(r : ℚ) := by
      rw [← Int.cast_natCast, hr_eq, Int.cast_neg]
    rw [map_neg, hfa, hr_q, neg_div]

/-- Clear the denominator of a positive rational image `0 < f a₀` to obtain a strictly positive
natural number `n₀ > 0` in `range f`. -/
theorem exists_pos_nat_in_range {A : Type*} [AddCommGroup A] (f : A →+ ℚ)
    (hpos : ∃ a₀ : A, 0 < f a₀) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∃ a₁ : A, f a₁ = (n₀ : ℚ) := by
  rcases hpos with ⟨a₀, ha₀⟩
  let q₀ : ℚ := f a₀
  have hden_pos : 0 < q₀.den := Nat.pos_of_ne_zero q₀.den_nz
  have hden_q_pos : (0 : ℚ) < (q₀.den : ℚ) := Nat.cast_pos.mpr hden_pos
  have hden_q_ne : (q₀.den : ℚ) ≠ 0 := ne_of_gt hden_q_pos
  have hmul_eq : (q₀.den : ℚ) * q₀ = (q₀.num : ℚ) := by
    calc
      (q₀.den : ℚ) * q₀ = ((q₀.num : ℚ) / (q₀.den : ℚ)) * (q₀.den : ℚ) := by
        rw [Rat.num_div_den q₀, mul_comm]
      _ = (q₀.num : ℚ) := div_mul_cancel₀ (q₀.num : ℚ) hden_q_ne
  have hnum_q_pos : (0 : ℚ) < (q₀.num : ℚ) := by
    rw [← hmul_eq]
    exact mul_pos hden_q_pos ha₀
  have hnum_pos : 0 < q₀.num := by exact_mod_cast hnum_q_pos
  refine ⟨q₀.num.natAbs, by omega, ((q₀.den : ℕ) : ℤ) • a₀, ?_⟩
  have hn₀_eq : (q₀.num.natAbs : ℤ) = q₀.num := by omega
  have hn₀_q : (q₀.num.natAbs : ℚ) = (q₀.num : ℚ) := by
    rw [← Int.cast_natCast, hn₀_eq]
  simp only [map_zsmul, zsmul_eq_mul, Int.cast_natCast]
  change (q₀.den : ℚ) * q₀ = (q₀.num.natAbs : ℚ)
  rw [hmul_eq, hn₀_q]

/-- **Step 2 of Theorem 5.3 (Bézout Descent to `1 ∈ range f`)**:
Starting from any positive integer `n ∈ range f`, taking `q = n.minFac` and combining `n` with
an `m = 0` coprime integer `k ∈ range f` strictly reduces `n` to `gcd(n, k) < n`, terminating
at `1 ∈ range f`. -/
theorem exists_one_of_pos_nat_and_poles {A : Type*} [AddCommGroup A] (f : A →+ ℚ)
    (hpole : ∀ (q : Primes) (m : ℕ), ∃ a : A, ∃ r : ℤ,
      Nat.Coprime r.natAbs q.val ∧ f a = (r : ℚ) / ((q.val ^ m : ℕ) : ℚ)) :
    ∀ n : ℕ, 0 < n → (∃ a : A, f a = (n : ℚ)) → ∃ e₁ : A, f e₁ = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn ⟨a, ha⟩
    by_cases hn2 : 2 ≤ n
    · have hp : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
      let q : Primes := ⟨n.minFac, hp⟩
      obtain ⟨b, k, hcop, hb⟩ := exists_nat_div_prime_pow f hpole q 0
      simp only [pow_zero, Nat.cast_one, div_one] at hb
      let g : ℕ := Nat.gcd n k
      have hg_pos : 0 < g := by
        rcases Nat.eq_zero_or_pos g with hg0 | hpos
        · obtain ⟨c, hc⟩ := Nat.gcd_dvd_left n k
          dsimp only [g] at hg0
          rw [hg0, Nat.zero_mul] at hc
          omega
        · exact hpos
      have hg_le : g ≤ n := Nat.le_of_dvd hn (Nat.gcd_dvd_left n k)
      have hg_ne : g ≠ n := by
        intro heq
        have hq_dvd_n : q.val ∣ n := Nat.minFac_dvd n
        have hn_dvd_k : n ∣ k := heq ▸ Nat.gcd_dvd_right n k
        have hq_dvd_k : q.val ∣ k := dvd_trans hq_dvd_n hn_dvd_k
        exact (q.prop.coprime_iff_not_dvd.mp hcop.symm) hq_dvd_k
      have hg_lt : g < n := by omega
      let u : ℤ := Nat.gcdA n k
      let v : ℤ := Nat.gcdB n k
      have hbez_q : (g : ℚ) = (n : ℚ) * (u : ℚ) + (k : ℚ) * (v : ℚ) := by
        have h := congrArg (fun z : ℤ => (z : ℚ)) (Nat.gcd_eq_gcd_ab n k)
        dsimp only [g, u, v]
        push_cast at h
        exact h
      have hc_ex : ∃ c : A, f c = (g : ℚ) := by
        refine ⟨u • a + v • b, ?_⟩
        rw [hom_linear_comb, ha, hb, hbez_q]
        ring
      exact ih g hg_lt hg_pos hc_ex
    · have hn1 : n = 1 := by omega
      subst hn1
      rw [Nat.cast_one] at ha
      exact ⟨a, ha⟩

/-- **Step 3a of Theorem 5.3 (Prime-Power Reciprocals `1 / q^m ∈ range f`)**:
Bézout combination of `k / q^m` (`gcd(k, q^m) = 1`) with `1 ∈ range f` isolates `1 / q^m`. -/
theorem exists_inv_prime_pow_of_one_and_poles {A : Type*} [AddCommGroup A] (f : A →+ ℚ)
    (he₁ : ∃ e₁ : A, f e₁ = 1)
    (hpole : ∀ (q : Primes) (m : ℕ), ∃ a : A, ∃ r : ℤ,
      Nat.Coprime r.natAbs q.val ∧ f a = (r : ℚ) / ((q.val ^ m : ℕ) : ℚ))
    (q : Primes) (m : ℕ) :
    ∃ a : A, f a = 1 / ((q.val ^ m : ℕ) : ℚ) := by
  rcases he₁ with ⟨e₁, he₁_eq⟩
  obtain ⟨b, k, hcop, hb⟩ := exists_nat_div_prime_pow f hpole q m
  let Q : ℕ := q.val ^ m
  have hcop_pow : Nat.Coprime k Q := hcop.pow_right m
  have hgcd_one : Nat.gcd k Q = 1 := hcop_pow
  let u : ℤ := Nat.gcdA k Q
  let v : ℤ := Nat.gcdB k Q
  have hbez_q : (1 : ℚ) = (k : ℚ) * (u : ℚ) + (Q : ℚ) * (v : ℚ) := by
    have h := congrArg (fun z : ℤ => (z : ℚ)) (Nat.gcd_eq_gcd_ab k Q)
    rw [hgcd_one] at h
    dsimp only [u, v]
    push_cast at h
    exact h
  have hQ_pos : 0 < Q := pow_pos q.prop.pos m
  have hQ0 : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQ_pos)
  refine ⟨u • b + v • e₁, ?_⟩
  change f (u • b + v • e₁) = 1 / (Q : ℚ)
  rw [hom_linear_comb, hb]
  change (u : ℚ) * ((k : ℚ) / (Q : ℚ)) + (v : ℚ) * f e₁ = 1 / (Q : ℚ)
  rw [he₁_eq, eq_div_iff hQ0]
  calc
    ((u : ℚ) * ((k : ℚ) / (Q : ℚ)) + (v : ℚ) * 1) * (Q : ℚ)
      = (u : ℚ) * (((k : ℚ) / (Q : ℚ)) * (Q : ℚ)) + (Q : ℚ) * (v : ℚ) := by ring
    _ = (u : ℚ) * (k : ℚ) + (Q : ℚ) * (v : ℚ) := by rw [div_mul_cancel₀ (k : ℚ) hQ0]
    _ = (k : ℚ) * (u : ℚ) + (Q : ℚ) * (v : ℚ) := by ring
    _ = 1 := hbez_q.symm

/-- **Step 3b of Theorem 5.3 (Arbitrary Unit Fractions `1 / D ∈ range f`)**:
Splitting `D = q^e * b` with `gcd(b, q) = 1` via `factor_prime_power_bound` and applying
partial-fraction Bézout synthesis `u / q^e + v / b = 1 / D` yields every unit fraction. -/
theorem exists_inv_pos_nat_of_one_and_poles {A : Type*} [AddCommGroup A] (f : A →+ ℚ)
    (he₁ : ∃ e₁ : A, f e₁ = 1)
    (hpole : ∀ (q : Primes) (m : ℕ), ∃ a : A, ∃ r : ℤ,
      Nat.Coprime r.natAbs q.val ∧ f a = (r : ℚ) / ((q.val ^ m : ℕ) : ℚ)) :
    ∀ D : ℕ, 0 < D → ∃ a : A, f a = 1 / (D : ℚ) := by
  intro D
  induction D using Nat.strongRecOn with
  | ind D ih =>
    intro hD
    by_cases hD2 : 2 ≤ D
    · have hp : Nat.Prime D.minFac := Nat.minFac_prime (by omega)
      let q : Primes := ⟨D.minFac, hp⟩
      obtain ⟨e, b, hb_pos, hb_cop, hD_eq⟩ := factor_prime_power_bound q hD
      have he_pos : 1 ≤ e := by
        rcases Nat.eq_zero_or_pos e with rfl | hpos
        · exfalso
          rw [pow_zero, Nat.one_mul] at hD_eq
          have hdvd_D : q.val ∣ D := Nat.minFac_dvd D
          rw [hD_eq] at hdvd_D
          exact (q.prop.coprime_iff_not_dvd.mp hb_cop.symm) hdvd_D
        · exact hpos
      obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le he_pos
      let Q : ℕ := q.val ^ (1 + e')
      have hpow_pos : 0 < q.val ^ e' := pow_pos q.prop.pos e'
      have hqe_ge2 : 2 ≤ Q := by
        dsimp only [Q]
        calc
          2 = 2 * 1 := (Nat.mul_one 2).symm
          _ ≤ q.val * q.val ^ e' := Nat.mul_le_mul q.prop.two_le hpow_pos
          _ = q.val ^ (1 + e') := by rw [pow_add, pow_one]
      have hb_lt : b < D := by
        calc
          b < 2 * b := by omega
          _ ≤ Q * b := Nat.mul_le_mul_right b hqe_ge2
          _ = D := hD_eq.symm
      obtain ⟨a_b, ha_b⟩ := ih b hb_lt hb_pos
      obtain ⟨a_q, ha_q⟩ := exists_inv_prime_pow_of_one_and_poles f he₁ hpole q (1 + e')
      have hcop_Q : Nat.Coprime b Q := hb_cop.pow_right (1 + e')
      have hgcd_one : Nat.gcd b Q = 1 := hcop_Q
      let u : ℤ := Nat.gcdA b Q
      let v : ℤ := Nat.gcdB b Q
      have hbez_q : (1 : ℚ) = (b : ℚ) * (u : ℚ) + (Q : ℚ) * (v : ℚ) := by
        have h := congrArg (fun z : ℤ => (z : ℚ)) (Nat.gcd_eq_gcd_ab b Q)
        rw [hgcd_one] at h
        dsimp only [u, v]
        push_cast at h
        exact h
      have hQ0 : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < Q))
      have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb_pos)
      have hQb0 : (Q : ℚ) * (b : ℚ) ≠ 0 := mul_ne_zero hQ0 hb0
      refine ⟨u • a_q + v • a_b, ?_⟩
      have hD_cast : (D : ℚ) = (Q : ℚ) * (b : ℚ) := by
        have hQ_eq : D = Q * b := hD_eq
        rw [hQ_eq, Nat.cast_mul]
      have ha_q' : f a_q = 1 / (Q : ℚ) := ha_q
      rw [hom_linear_comb, ha_q', ha_b, hD_cast, eq_div_iff hQb0]
      calc
        ((u : ℚ) * (1 / (Q : ℚ)) + (v : ℚ) * (1 / (b : ℚ))) * ((Q : ℚ) * (b : ℚ))
          = (u : ℚ) * (1 / (Q : ℚ) * (Q : ℚ)) * (b : ℚ) +
              (v : ℚ) * (1 / (b : ℚ) * (b : ℚ)) * (Q : ℚ) := by ring
        _ = (u : ℚ) * 1 * (b : ℚ) + (v : ℚ) * 1 * (Q : ℚ) := by
            rw [one_div_mul_cancel hQ0, one_div_mul_cancel hb0]
        _ = (b : ℚ) * (u : ℚ) + (Q : ℚ) * (v : ℚ) := by ring
        _ = 1 := hbez_q.symm
    · have hD1 : D = 1 := by omega
      subst hD1
      rcases he₁ with ⟨e₁, he₁_eq⟩
      refine ⟨e₁, ?_⟩
      rw [he₁_eq, Nat.cast_one, div_one]

/-- **General Bézout Subgroup Surjectivity Criterion**:
If an additive homomorphism `f : A →+ ℚ` admits at least one strictly positive value and
realizes coprime fractions `r / q^m` for every prime `q` and order `m : ℕ`, then `f` is
strictly surjective onto `ℚ`. -/
theorem surjective_of_pos_and_prime_pow_poles {A : Type*} [AddCommGroup A] (f : A →+ ℚ)
    (hpos : ∃ a₀ : A, 0 < f a₀)
    (hpole : ∀ (q : Primes) (m : ℕ), ∃ a : A, ∃ r : ℤ,
      Nat.Coprime r.natAbs q.val ∧ f a = (r : ℚ) / ((q.val ^ m : ℕ) : ℚ)) :
    Function.Surjective f := by
  obtain ⟨n₀, hn₀_pos, ha₁⟩ := exists_pos_nat_in_range f hpos
  have he₁ : ∃ e₁ : A, f e₁ = 1 :=
    exists_one_of_pos_nat_and_poles f hpole n₀ hn₀_pos ha₁
  intro y
  have hden_pos : 0 < y.den := Nat.pos_of_ne_zero y.den_nz
  obtain ⟨a_D, ha_D⟩ := exists_inv_pos_nat_of_one_and_poles f he₁ hpole y.den hden_pos
  refine ⟨y.num • a_D, ?_⟩
  have hsmul : f (y.num • a_D) = (y.num : ℚ) * f a_D := by
    simp only [map_zsmul, zsmul_eq_mul]
  have hdiv : (y.num : ℚ) * (1 / (y.den : ℚ)) = (y.num : ℚ) / (y.den : ℚ) := by ring
  rw [hsmul, ha_D, hdiv, Rat.num_div_den]

/-- **General Surjectivity Criterion via `HasExactPole`** (matching Theorem 5.3 verbatim):
If `f : A →+ ℚ` admits a positive value and arbitrarily deep `HasExactPole q M` elements for
every prime `q`, then `f` is strictly surjective onto `ℚ`. -/
theorem surjective_of_pos_and_exactPoles {A : Type*} [AddCommGroup A] (f : A →+ ℚ)
    (hpos : ∃ a₀ : A, 0 < f a₀)
    (hpole : ∀ (q : Primes) {m : ℕ}, 1 ≤ m →
      ∃ M : ℕ, ∃ a : A, m ≤ M ∧ HasExactPole q.val M (f a)) :
    Function.Surjective f := by
  apply surjective_of_pos_and_prime_pow_poles f hpos
  intro q m
  obtain ⟨M, a, hM_ge, r, s, hs_pos, hr_cop, _, hfa⟩ :=
    hpole q (show 1 ≤ m + 1 by omega)
  have hm_le_M : m ≤ M := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm_le_M
  let z : ℤ := ((q.val ^ d * s : ℕ) : ℤ)
  refine ⟨z • a, r, hr_cop, ?_⟩
  have hq0 : (q.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt q.prop.pos)
  have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs_pos)
  have hsmul : f (z • a) = (z : ℚ) * f a := by
    simp only [map_zsmul, zsmul_eq_mul]
  rw [hsmul, hfa, hd, pow_add]
  dsimp only [z]
  push_cast
  field_simp [hq0, hs0]

/-! ### 2. Exact Pre-Limit Surjectivity of `wtLog`, `dLog`, and `haarMeasure` -/

/-- Canonical `AddMonoidHom` bundle `PrimeVec →+ ℚ` for the unnormalized logarithm `wtLog B`. -/
def wtLogHom (B : ℕ) : PrimeVec →+ ℚ where
  toFun := wtLog B
  map_zero' := wtLog_zero B
  map_add' := wtLog_add B

/-- **Exact Surjectivity of Unnormalized Hyperbolic Shoelace Logarithm**:
For every finite budget `B ≥ 1`, `wtLog B : PrimeVec → ℚ` is strictly surjective. -/
theorem wtLog_surjective {B : ℕ} (hB : 0 < B) : Function.Surjective (wtLog B) :=
  surjective_of_pos_and_prime_pow_poles (wtLogHom B)
    ⟨dEVec B, wtLog_dEVec_pos hB⟩
    (exists_wtLog_eq_div_prime_pow hB)

/-- **Main Theorem (Theorem 5.3 — Pre-Limit Exact Surjectivity of `dLog B`)**:
At every finite computational budget `B ≥ 1`, the constructive prime-basis discrete logarithm
`dLog B : PrimeVec → ℚ` maps `PrimeVec` (`≅ (ℚ_{>0}, ×)`) **onto all of `ℚ`** with zero gap. -/
theorem dLog_surjective {B : ℕ} (hB : 0 < B) : Function.Surjective (dLog B) := by
  intro y
  have hc : wtLog B (dEVec B) ≠ 0 := wtLog_dEVec_ne_zero hB
  obtain ⟨v, hv⟩ := wtLog_surjective hB (y * wtLog B (dEVec B))
  refine ⟨v, ?_⟩
  unfold dLog
  rw [hv, mul_div_assoc, div_self hc, mul_one]

/-- Homomorphism-bundled version of `dLog_surjective`. -/
theorem dLogHom_surjective {B : ℕ} (hB : 0 < B) : Function.Surjective (dLogHom B) :=
  dLog_surjective hB

/-- **Exact Surjectivity of Rational Haar Valuation**:
From any starting point `x₁ : PrimeVec`, every rational measure `y ∈ ℚ` is achieved exactly
by some endpoint `x₂ : PrimeVec` at every finite budget `B ≥ 1`. -/
theorem haarMeasure_surjective {B : ℕ} (hB : 0 < B) (x₁ : PrimeVec) :
    Function.Surjective (haarMeasure B x₁) := by
  intro y
  obtain ⟨v, hv⟩ := dLog_surjective hB y
  refine ⟨x₁ + v, ?_⟩
  unfold haarMeasure
  have hsub : (x₁ + v) - x₁ = v := by
    ext p
    simp only [PrimeVec.sub_apply, PrimeVec.add_apply]
    omega
  rw [hsub, hv]

/-- Sub-pixel kernel characterization hook for `PreLimitField.lean`:
for `B ≥ 1`, `dLog B v = 0` if and only if `wtLog B v = 0`. -/
theorem dLog_eq_zero_iff {B : ℕ} (hB : 0 < B) (v : PrimeVec) :
    dLog B v = 0 ↔ wtLog B v = 0 := by
  have hc : wtLog B (dEVec B) ≠ 0 := wtLog_dEVec_ne_zero hB
  unfold dLog
  constructor
  · intro h
    have hmul : wtLog B v / wtLog B (dEVec B) * wtLog B (dEVec B) = 0 := by
      rw [h, zero_mul]
    rwa [div_mul_cancel₀ _ hc] at hmul
  · intro h
    rw [h, zero_div]

/-- Two `PrimeVec` states have equal `dLog B` iff their difference lies in the sub-pixel kernel. -/
theorem dLog_eq_iff_sub_eq_zero (B : ℕ) (v w : PrimeVec) :
    dLog B v = dLog B w ↔ dLog B (v - w) = 0 := by
  rw [dLog_sub]
  constructor
  · intro h
    rw [h, sub_self]
  · intro h
    calc
      dLog B v = dLog B v - dLog B w + dLog B w := by ring
      _ = 0 + dLog B w := by rw [h]
      _ = dLog B w := zero_add _

end Valuation

end ConstructiveContinuum
