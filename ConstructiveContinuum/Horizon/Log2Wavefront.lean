/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Horizon.ExteriorFlux
public import ConstructiveContinuum.Horizon.TelescopingKernel
public import ConstructiveContinuum.Valuation.ChebyshevPole
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted Legendre Wavefront and `lcm(1..B)` Compression for `log 2` (`Log2Wavefront`)

File path: `ConstructiveContinuum/Horizon/Log2Wavefront.lean`

This file constructs the purely rational/integer Padé-compressed wavefront for `ln 2`
(100% computable via `#eval`, zero `Real`, zero `Classical.choice`, zero Prime Number Theorem):
1. **Common Denominator `lcmUpTo B` & Elementary Sub-Exponential Bound**:
   Proves `∀ k ∈ [1, B], k ∣ lcmUpTo B` and establishes purely by structural recursion in `ℕ`
   via central binomial divisibility (`choose (2m + 1) m ≤ 4^m`) that
   `lcmUpTo B ≤ 4^B * B^(Nat.sqrt B)` — completely avoiding analytic PNT machinery!
2. **Shifted Legendre Superposition (`legendreCoeff`, `log2WeightA`, `log2RatB`)**:
   Constructs `A_B = ∑_{k=0}^B choose(B, k) choose(B + k, k) ∈ ℕ_{>0}` and the paired
   alternating harmonic sum `B_B ∈ ℚ` whose denominators divide `lcmUpTo B`.
3. **Exact Integer Horizon State (`log2Wavefront B : HorizonVec 1`)**:
   Proves that scaling `(A_B, B_B)` by the single shared denominator `lcmUpTo B` clears all
   rational denominators identically (`(log2NumInt B : ℚ) = lcmUpTo B * log2RatB B`).
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Horizon

open Valuation

private theorem ite_true {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split
  · rfl
  · next hn => exact absurd h hn

private theorem ite_false {α : Type*} {P : Prop} [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b := by
  split
  · next hp => exact absurd hp h
  · rfl

/-! ### 1. Common Denominator `lcmUpTo B` and Recursive Primorial Bound -/

/-- Least common multiple `L_B = lcm(1, 2, ..., B)` defined by structural recursion. -/
def lcmUpTo : ℕ → ℕ
  | 0 => 1
  | k + 1 => Nat.lcm (lcmUpTo k) (k + 1)

@[simp] theorem lcmUpTo_zero : lcmUpTo 0 = 1 := rfl
theorem lcmUpTo_succ (k : ℕ) : lcmUpTo (k + 1) = Nat.lcm (lcmUpTo k) (k + 1) := rfl

theorem lcmUpTo_pos (B : ℕ) : 0 < lcmUpTo B := by
  induction B with
  | zero => exact Nat.one_pos
  | succ k ih =>
    rw [lcmUpTo_succ]
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt ih) (by omega))

/-- Every integer `k` with `1 ≤ k ≤ B` divides `lcmUpTo B`. -/
theorem dvd_lcmUpTo {k B : ℕ} (hk1 : 1 ≤ k) (hkB : k ≤ B) : k ∣ lcmUpTo B := by
  induction B with
  | zero => omega
  | succ m ih =>
    rw [lcmUpTo_succ]
    rcases eq_or_lt_of_le hkB with rfl | hlt
    · exact Nat.dvd_lcm_right (lcmUpTo m) (m + 1)
    · exact dvd_trans (ih (by omega)) (Nat.dvd_lcm_left (lcmUpTo m) (m + 1))

/-- Universal divisibility property of `lcmUpTo B`. -/
theorem lcmUpTo_dvd_of_forall {B M : ℕ} (h : ∀ k, 1 ≤ k → k ≤ B → k ∣ M) :
    lcmUpTo B ∣ M := by
  induction B with
  | zero => exact one_dvd M
  | succ m ih =>
    rw [lcmUpTo_succ]
    exact Nat.lcm_dvd
      (ih fun k hk1 hkm => h k hk1 (by omega))
      (h (m + 1) (by omega) (Nat.le_refl _))

/-- Product of all primes in `(a, b]` (`a < p ≤ b`), defined by structural recursion on `b`. -/
def primeRangeProd (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 =>
    if a < m + 1 ∧ Nat.Prime (m + 1) then
      primeRangeProd a m * (m + 1)
    else
      primeRangeProd a m

@[simp] theorem primeRangeProd_zero (a : ℕ) : primeRangeProd a 0 = 1 := rfl

theorem primeRangeProd_succ (a m : ℕ) :
    primeRangeProd a (m + 1) =
      if a < m + 1 ∧ Nat.Prime (m + 1) then
        primeRangeProd a m * (m + 1)
      else
        primeRangeProd a m := rfl

/-- Primorial `∏_{p ≤ n} p = primeRangeProd 0 n`. -/
def primorialNat (n : ℕ) : ℕ :=
  primeRangeProd 0 n

@[simp] theorem primorialNat_zero : primorialNat 0 = 1 := rfl

theorem primorialNat_succ (m : ℕ) :
    primorialNat (m + 1) =
      if Nat.Prime (m + 1) then primorialNat m * (m + 1) else primorialNat m := by
  unfold primorialNat
  rw [primeRangeProd_succ]
  by_cases hp : Nat.Prime (m + 1)
  · have hc : 0 < m + 1 ∧ Nat.Prime (m + 1) := ⟨Nat.succ_pos m, hp⟩
    rw [ite_true hc, ite_true hp]
  · have hc : ¬(0 < m + 1 ∧ Nat.Prime (m + 1)) := fun h => hp h.2
    rw [ite_false hc, ite_false hp]

theorem primeRangeProd_eq_one_of_le {a b : ℕ} (h : b ≤ a) : primeRangeProd a b = 1 := by
  induction b with
  | zero => rfl
  | succ m ih =>
    rw [primeRangeProd_succ]
    have hnot : ¬(a < m + 1 ∧ Nat.Prime (m + 1)) := fun hc => by omega
    rw [ite_false hnot]
    exact ih (by omega)

theorem coprime_primeRangeProd_of_gt {a b q : ℕ} (hq : Nat.Prime q) (hgt : b < q) :
    Nat.Coprime (primeRangeProd a b) q := by
  induction b with
  | zero => exact Nat.coprime_one_left q
  | succ m ih =>
    have ihm : Nat.Coprime (primeRangeProd a m) q := ih (by omega)
    rw [primeRangeProd_succ]
    split
    · have hmq : Nat.Coprime (m + 1) q :=
        (hq.coprime_iff_not_dvd.mpr fun hd => by
          have hle := Nat.le_of_dvd (by omega) hd
          omega).symm
      exact ihm.mul_left hmq
    · exact ihm

theorem primeRangeProd_dvd_of_forall {a b M : ℕ}
    (hd : ∀ p, a < p → p ≤ b → Nat.Prime p → p ∣ M) :
    primeRangeProd a b ∣ M := by
  induction b with
  | zero => exact one_dvd M
  | succ m ih =>
    have ihm : primeRangeProd a m ∣ M :=
      ih fun p hp1 hp2 hpp => hd p hp1 (by omega) hpp
    rw [primeRangeProd_succ]
    split
    · next hc =>
      have hm_dvd : (m + 1) ∣ M := hd (m + 1) hc.1 (Nat.le_refl _) hc.2
      have hcop : Nat.Coprime (primeRangeProd a m) (m + 1) :=
        coprime_primeRangeProd_of_gt hc.2 (by omega)
      exact hcop.mul_dvd_of_dvd_of_dvd ihm hm_dvd
    · exact ihm

theorem primeRangeProd_le_primorialNat (a b : ℕ) :
    primeRangeProd a b ≤ primorialNat b := by
  induction b with
  | zero => exact Nat.le_refl 1
  | succ m ih =>
    rw [primeRangeProd_succ, primorialNat_succ]
    by_cases hp : Nat.Prime (m + 1)
    · rw [ite_true hp]
      split
      · exact Nat.mul_le_mul_right (m + 1) ih
      · calc
          primeRangeProd a m = primeRangeProd a m * 1 := (Nat.mul_one _).symm
          _ ≤ primorialNat m * (m + 1) := Nat.mul_le_mul ih (by omega)
    · have hnot : ¬(a < m + 1 ∧ Nat.Prime (m + 1)) := fun hc => hp hc.2
      rw [ite_false hnot, ite_false hp]
      exact ih

theorem primorialNat_split {m c : ℕ} (hmc : m + 1 ≤ c) :
    primorialNat c = primorialNat (m + 1) * primeRangeProd (m + 1) c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmc
  clear hmc
  induction d with
  | zero =>
    rw [Nat.add_zero, primeRangeProd_eq_one_of_le (Nat.le_refl _), Nat.mul_one]
  | succ k ih =>
    let n : ℕ := m + 1 + k
    have hstep : m + 1 + (k + 1) = n + 1 := by dsimp only [n]; omega
    rw [hstep, primorialNat_succ, primeRangeProd_succ]
    by_cases hp : Nat.Prime (n + 1)
    · have hc : m + 1 < n + 1 ∧ Nat.Prime (n + 1) := ⟨by dsimp only [n]; omega, hp⟩
      rw [ite_true hp, ite_true hc, ih, Nat.mul_assoc]
    · have hc : ¬(m + 1 < n + 1 ∧ Nat.Prime (n + 1)) := fun h => hp h.2
      rw [ite_false hp, ite_false hc, ih]

/-- Central odd binomial bound: `choose (2m + 1) m ≤ 4^m`, proved by multiplicative induction. -/
theorem choose_two_mul_succ_le_four_pow (m : ℕ) :
    Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : Nat.choose (2 * k + 1) k * Nat.factorial k * Nat.factorial (k + 1) =
        Nat.factorial (2 * k + 1) := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k + 1)
      have hsub : 2 * k + 1 - k = k + 1 := by omega
      rwa [hsub] at h
    have h2 : Nat.choose (2 * (k + 1) + 1) (k + 1) *
        Nat.factorial (k + 1) * Nat.factorial (k + 2) =
        Nat.factorial (2 * (k + 1) + 1) := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ 2 * (k + 1) + 1)
      have hsub : 2 * (k + 1) + 1 - (k + 1) = k + 2 := by omega
      rwa [hsub] at h
    have hf_top : Nat.factorial (2 * (k + 1) + 1) =
        (2 * k + 3) * (2 * k + 2) * Nat.factorial (2 * k + 1) := by
      have heq : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
      rw [heq, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hf1 : Nat.factorial (k + 1) = (k + 1) * Nat.factorial k := Nat.factorial_succ k
    have hf2 : Nat.factorial (k + 2) = (k + 2) * Nat.factorial (k + 1) :=
      Nat.factorial_succ (k + 1)
    have hf_bot : Nat.factorial (k + 1) * Nat.factorial (k + 2) =
        ((k + 1) * (k + 2)) * (Nat.factorial k * Nat.factorial (k + 1)) := by
      rw [hf2, hf1]
      ring
    let F : ℕ := Nat.factorial k * Nat.factorial (k + 1)
    have hF_pos : 0 < F := Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (k + 1))
    have hrel_F : (Nat.choose (2 * (k + 1) + 1) (k + 1) * ((k + 1) * (k + 2))) * F =
        (Nat.choose (2 * k + 1) k * ((2 * k + 3) * (2 * k + 2))) * F := by
      dsimp only [F]
      calc
        (Nat.choose (2 * (k + 1) + 1) (k + 1) * ((k + 1) * (k + 2))) *
            (Nat.factorial k * Nat.factorial (k + 1))
          = Nat.choose (2 * (k + 1) + 1) (k + 1) *
              (Nat.factorial (k + 1) * Nat.factorial (k + 2)) := by
              rw [hf_bot]; ring
        _ = Nat.choose (2 * (k + 1) + 1) (k + 1) *
              Nat.factorial (k + 1) * Nat.factorial (k + 2) :=
              (Nat.mul_assoc _ _ _).symm
        _ = Nat.factorial (2 * (k + 1) + 1) := h2
        _ = (2 * k + 3) * (2 * k + 2) * Nat.factorial (2 * k + 1) := hf_top
        _ = (2 * k + 3) * (2 * k + 2) *
              (Nat.choose (2 * k + 1) k * Nat.factorial k * Nat.factorial (k + 1)) := by
              rw [← h1]
        _ = (Nat.choose (2 * k + 1) k * ((2 * k + 3) * (2 * k + 2))) *
              (Nat.factorial k * Nat.factorial (k + 1)) := by ring
    have hrel : Nat.choose (2 * (k + 1) + 1) (k + 1) * ((k + 1) * (k + 2)) =
        Nat.choose (2 * k + 1) k * ((2 * k + 3) * (2 * k + 2)) :=
      Nat.eq_of_mul_eq_mul_right hF_pos hrel_F
    have hpoly : (2 * k + 3) * (2 * k + 2) ≤ 4 * ((k + 1) * (k + 2)) := by
      nlinarith
    have hle_mul : Nat.choose (2 * (k + 1) + 1) (k + 1) * ((k + 1) * (k + 2)) ≤
        4 ^ (k + 1) * ((k + 1) * (k + 2)) := by
      calc
        Nat.choose (2 * (k + 1) + 1) (k + 1) * ((k + 1) * (k + 2))
          = Nat.choose (2 * k + 1) k * ((2 * k + 3) * (2 * k + 2)) := hrel
        _ ≤ Nat.choose (2 * k + 1) k * (4 * ((k + 1) * (k + 2))) :=
          Nat.mul_le_mul_left _ hpoly
        _ ≤ 4 ^ k * (4 * ((k + 1) * (k + 2))) :=
          Nat.mul_le_mul_right _ ih
        _ = 4 ^ (k + 1) * ((k + 1) * (k + 2)) := by
          rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_right hle_mul (by positivity)

/-- Self-contained prime divisibility of factorials: `p ∣ n! → p ≤ n` for `Nat.Prime p`. -/
theorem prime_le_of_dvd_factorial {p n : ℕ} (hp : Nat.Prime p) (hd : p ∣ Nat.factorial n) :
    p ≤ n := by
  induction n with
  | zero =>
    rw [Nat.factorial_zero] at hd
    have hle1 := Nat.le_of_dvd Nat.one_pos hd
    have hp2 := hp.two_le
    omega
  | succ m ih =>
    rw [Nat.factorial_succ] at hd
    rcases hp.dvd_mul.mp hd with hd_m1 | hd_fact
    · exact Nat.le_of_dvd (by omega) hd_m1
    · exact le_trans (ih hd_fact) (Nat.le_succ m)

/-- Every prime `p ∈ (m + 1, 2m + 1]` divides `choose (2m + 1) m`. -/
theorem primeRangeProd_dvd_choose (m : ℕ) :
    primeRangeProd (m + 1) (2 * m + 1) ∣ Nat.choose (2 * m + 1) m := by
  apply primeRangeProd_dvd_of_forall
  intro p hgt hp_le hp_prime
  have hfact_eq : Nat.choose (2 * m + 1) m * Nat.factorial m * Nat.factorial (m + 1) =
      Nat.factorial (2 * m + 1) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m + 1)
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rwa [hsub] at h
  have hdvd_top : p ∣ Nat.factorial (2 * m + 1) :=
    Nat.dvd_factorial hp_prime.pos hp_le
  rw [← hfact_eq, Nat.mul_assoc] at hdvd_top
  rcases hp_prime.dvd_mul.mp hdvd_top with hdvd_ch | hdvd_bot
  · exact hdvd_ch
  · exfalso
    rcases hp_prime.dvd_mul.mp hdvd_bot with hd1 | hd2
    · have hle1 := prime_le_of_dvd_factorial hp_prime hd1
      omega
    · have hle2 := prime_le_of_dvd_factorial hp_prime hd2
      omega

/-- **Erdős--Hanson Primorial Bound**: `∏_{p ≤ n} p ≤ 4^n` for every `n : ℕ`. -/
theorem primorialNat_le_four_pow (n : ℕ) : primorialNat n ≤ 4 ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | n'
    · rw [primorialNat_zero]; norm_num
    · have h1 : primorialNat 1 = 1 := by decide
      rw [h1]; norm_num
    · rcases Nat.even_or_odd' (n' + 2) with ⟨m, heven | hodd⟩
      · by_cases hm1 : m = 1
        · have h2 : n' + 2 = 2 := by omega
          rw [h2]
          have hp2 : primorialNat 2 = 2 := by decide
          rw [hp2]; norm_num
        · have hnot_p : ¬Nat.Prime (n' + 2) := by
            rw [heven]
            intro hp
            rcases hp.eq_one_or_self_of_dvd 2 (dvd_mul_right 2 m) with h1 | h2
            · omega
            · omega
          have hsame : primorialNat (n' + 2) = primorialNat (n' + 1) := by
            rw [primorialNat_succ, ite_false hnot_p]
          rw [hsame]
          exact le_trans (ih (n' + 1) (by omega))
            (Nat.pow_le_pow_right (by omega) (by omega))
      · have hlt_m1 : m + 1 < n' + 2 := by omega
        have h1 : primorialNat (m + 1) ≤ 4 ^ (m + 1) := ih (m + 1) hlt_m1
        have h2 : primeRangeProd (m + 1) (2 * m + 1) ≤ 4 ^ m := by
          have hch_pos : 0 < Nat.choose (2 * m + 1) m := Nat.choose_pos (by omega)
          exact le_trans (Nat.le_of_dvd hch_pos (primeRangeProd_dvd_choose m))
            (choose_two_mul_succ_le_four_pow m)
        rw [hodd, primorialNat_split (by omega : m + 1 ≤ 2 * m + 1)]
        calc
          primorialNat (m + 1) * primeRangeProd (m + 1) (2 * m + 1)
            ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul h1 h2
          _ = 4 ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega

/-! ### 2. Prime-Power Projection `maxPrimePowLe` and `lcmUpTo B ≤ 4^B * B^(√B)` -/

/-- Largest power `p^e ≤ B` (`1` if `p < 2` or `p > B`), defined on `ℕ`. -/
def maxPrimePowLe (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    if h : 2 ≤ p ∧ p ≤ k + 1 then
      have hlt : (k + 1) / p < k + 1 := Nat.div_lt_self (by omega) h.1
      p * maxPrimePowLe p ((k + 1) / p)
    else 1
termination_by B => B
decreasing_by exact hlt

@[simp]
theorem maxPrimePowLe_zero (p : ℕ) : maxPrimePowLe p 0 = 1 := by
  rw [maxPrimePowLe]

theorem maxPrimePowLe_step_pos {p k : ℕ} (hp2 : 2 ≤ p) (hpk : p ≤ k + 1) :
    maxPrimePowLe p (k + 1) = p * maxPrimePowLe p ((k + 1) / p) := by
  rw [maxPrimePowLe]
  split
  · rfl
  · next hn => exact absurd ⟨hp2, hpk⟩ hn

theorem maxPrimePowLe_step_neg {p k : ℕ} (hnot : ¬(2 ≤ p ∧ p ≤ k + 1)) :
    maxPrimePowLe p (k + 1) = 1 := by
  rw [maxPrimePowLe]
  split
  · next hy => exact absurd hy hnot
  · rfl

theorem maxPrimePowLe_pos (p B : ℕ) : 0 < maxPrimePowLe p B := by
  induction B using Nat.strongRecOn with
  | ind B ih =>
    rcases B with _ | k
    · rw [maxPrimePowLe_zero]
      exact Nat.one_pos
    · by_cases h : 2 ≤ p ∧ p ≤ k + 1
      · rw [maxPrimePowLe_step_pos h.1 h.2]
        have hlt : (k + 1) / p < k + 1 := Nat.div_lt_self (by omega) h.1
        exact Nat.mul_pos (by omega) (ih ((k + 1) / p) hlt)
      · rw [maxPrimePowLe_step_neg h]
        exact Nat.one_pos

theorem maxPrimePowLe_eq_one_of_lt {p B : ℕ} (hlt : B < p) :
    maxPrimePowLe p B = 1 := by
  rcases B with _ | k
  · exact maxPrimePowLe_zero p
  · exact maxPrimePowLe_step_neg (by omega)

theorem maxPrimePowLe_le {p B : ℕ} (hp : Nat.Prime p) (hB : 1 ≤ B) :
    maxPrimePowLe p B ≤ B := by
  induction B using Nat.strongRecOn with
  | ind B ih =>
    rcases B with _ | k
    · omega
    · by_cases hpk : p ≤ k + 1
      · rw [maxPrimePowLe_step_pos hp.two_le hpk]
        have hdiv := Nat.div_add_mod (k + 1) p
        have hrem : (k + 1) % p < p := Nat.mod_lt (k + 1) hp.pos
        have hq_pos : 1 ≤ (k + 1) / p := by
          rcases Nat.eq_zero_or_pos ((k + 1) / p) with h0 | hpos
          · rw [h0, Nat.mul_zero, Nat.zero_add] at hdiv
            omega
          · exact hpos
        have hq_lt : (k + 1) / p < k + 1 := Nat.div_lt_self (by omega) hp.one_lt
        have ihq := ih ((k + 1) / p) hq_lt hq_pos
        calc
          p * maxPrimePowLe p ((k + 1) / p)
            ≤ p * ((k + 1) / p) := Nat.mul_le_mul_left p ihq
          _ ≤ k + 1 := Nat.mul_div_le (k + 1) p
      · rw [maxPrimePowLe_step_neg (by omega)]
        omega

theorem pow_dvd_maxPrimePowLe {p e B : ℕ} (hp : Nat.Prime p) (hpe : p ^ e ≤ B) :
    p ^ e ∣ maxPrimePowLe p B := by
  induction e generalizing B with
  | zero =>
    rw [pow_zero]
    exact one_dvd _
  | succ d ih =>
    have hp_pos : 1 ≤ p ^ d := pow_pos hp.pos d
    have hp_le_B : p ≤ B := by
      calc
        p = p * 1 := (Nat.mul_one p).symm
        _ ≤ p * p ^ d := Nat.mul_le_mul_left p hp_pos
        _ = p ^ (d + 1) := (pow_succ' p d).symm
        _ ≤ B := hpe
    rcases B with _ | k
    · have hp2 := hp.two_le
      omega
    · rw [maxPrimePowLe_step_pos hp.two_le hp_le_B, pow_succ' p d]
      apply Nat.mul_dvd_mul_left p
      apply ih
      have hdiv := Nat.div_add_mod (k + 1) p
      have hrem : (k + 1) % p < p := Nat.mod_lt (k + 1) hp.pos
      have hmul_le : p * p ^ d ≤ k + 1 := by rw [← pow_succ' p d]; exact hpe
      by_contra hnot
      have hgt : p ^ d ≥ (k + 1) / p + 1 := by omega
      have hm := Nat.mul_le_mul_left p hgt
      nlinarith [hdiv, hrem, hmul_le, hm]

theorem maxPrimePowLe_eq_self_of_sq_gt {p B : ℕ} (hp : Nat.Prime p) (hpB : p ≤ B)
    (hsq : B < p * p) : maxPrimePowLe p B = p := by
  rcases B with _ | k
  · have hp2 := hp.two_le
    omega
  · rw [maxPrimePowLe_step_pos hp.two_le hpB]
    have hq_lt_p : (k + 1) / p < p := by
      by_contra hge
      have hle : p ≤ (k + 1) / p := by omega
      have hm : p * p ≤ p * ((k + 1) / p) := Nat.mul_le_mul_left p hle
      have hmul_le : p * ((k + 1) / p) ≤ k + 1 := Nat.mul_div_le (k + 1) p
      omega
    rw [maxPrimePowLe_eq_one_of_lt hq_lt_p, Nat.mul_one]

/-- Cumulative product of `maxPrimePowLe p B` over all primes `p ≤ m`. -/
def primePowProd (B : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 =>
    if Nat.Prime (m + 1) then
      primePowProd B m * maxPrimePowLe (m + 1) B
    else
      primePowProd B m

@[simp] theorem primePowProd_zero (B : ℕ) : primePowProd B 0 = 1 := rfl

theorem primePowProd_succ (B m : ℕ) :
    primePowProd B (m + 1) =
      if Nat.Prime (m + 1) then
        primePowProd B m * maxPrimePowLe (m + 1) B
      else
        primePowProd B m := rfl

theorem primePowProd_pos (B m : ℕ) : 0 < primePowProd B m := by
  induction m with
  | zero => exact Nat.one_pos
  | succ k ih =>
    rw [primePowProd_succ]
    split
    · exact Nat.mul_pos ih (maxPrimePowLe_pos (k + 1) B)
    · exact ih

theorem maxPrimePowLe_dvd_primePowProd {B p m : ℕ} (hp : Nat.Prime p) (hpm : p ≤ m) :
    maxPrimePowLe p B ∣ primePowProd B m := by
  induction m with
  | zero =>
    have hp2 := hp.two_le
    omega
  | succ k ih =>
    rcases eq_or_lt_of_le hpm with rfl | hlt
    · rw [primePowProd_succ, ite_true hp]
      exact dvd_mul_left _ _
    · have ihk := ih (by omega)
      rw [primePowProd_succ]
      split
      · exact dvd_mul_of_dvd_left ihk _
      · exact ihk

theorem lcmUpTo_dvd_primePowProd (B : ℕ) : lcmUpTo B ∣ primePowProd B B := by
  apply lcmUpTo_dvd_of_forall
  intro k hk1 hkB
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk_one : k = 1
    · rw [hk_one]
      exact one_dvd _
    · have hk2 : 2 ≤ k := by omega
      let q : Primes := ⟨k.minFac, Nat.minFac_prime (by omega)⟩
      have hq_dvd : q.val ∣ k := Nat.minFac_dvd k
      obtain ⟨e, b, hb_pos, hb_cop, hk_eq⟩ :=
        factor_prime_power_bound q (by omega : 0 < k)
      have he1 : 1 ≤ e := by
        rcases Nat.eq_zero_or_pos e with rfl | hpos
        · rw [pow_zero, Nat.one_mul] at hk_eq
          rw [hk_eq] at hq_dvd
          exact absurd hq_dvd (q.prop.coprime_iff_not_dvd.mp hb_cop.symm)
        · exact hpos
      have hqe_ge2 : 2 ≤ q.val ^ e := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he1
        calc
          2 ≤ q.val * 1 := by have h2 := q.prop.two_le; omega
          _ ≤ q.val * q.val ^ d := Nat.mul_le_mul_left _ (pow_pos q.prop.pos d)
          _ = q.val ^ (1 + d) := by rw [pow_add, pow_one]
      have hqe_le_k : q.val ^ e ≤ k := by
        calc
          q.val ^ e = q.val ^ e * 1 := (Nat.mul_one _).symm
          _ ≤ q.val ^ e * b := Nat.mul_le_mul_left _ hb_pos
          _ = k := hk_eq.symm
      have hq_le_B : q.val ≤ B := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he1
        have h1 : q.val ≤ q.val ^ (1 + d) := by
          calc
            q.val = q.val * 1 := (Nat.mul_one _).symm
            _ ≤ q.val * q.val ^ d := Nat.mul_le_mul_left _ (pow_pos q.prop.pos d)
            _ = q.val ^ (1 + d) := by rw [pow_add, pow_one]
        omega
      have hd_qe : q.val ^ e ∣ primePowProd B B :=
        dvd_trans
          (pow_dvd_maxPrimePowLe q.prop (le_trans hqe_le_k hkB))
          (maxPrimePowLe_dvd_primePowProd q.prop hq_le_B)
      have hb_lt : b < k := by
        calc
          b = 1 * b := (Nat.one_mul b).symm
          _ < 2 * b := by omega
          _ ≤ q.val ^ e * b := Nat.mul_le_mul_right b hqe_ge2
          _ = k := hk_eq.symm
      have hd_b : b ∣ primePowProd B B := ih b hb_lt hb_pos (by omega)
      have hcop_pow : Nat.Coprime (q.val ^ e) b := (hb_cop.pow_right e).symm
      rw [hk_eq]
      exact hcop_pow.mul_dvd_of_dvd_of_dvd hd_qe hd_b

theorem primePowProd_le_aux {B : ℕ} (hB : 1 ≤ B) (m : ℕ) (hmB : m ≤ B) :
    primePowProd B m ≤
      primeRangeProd (Nat.sqrt B) m * (B ^ min m (Nat.sqrt B)) := by
  induction m with
  | zero =>
    have hmin : min 0 (Nat.sqrt B) = 0 := by omega
    rw [hmin]
    simp
  | succ k ih =>
    have ihk := ih (by omega)
    by_cases hle_sq : k + 1 ≤ Nat.sqrt B
    · have hmin : min (k + 1) (Nat.sqrt B) = min k (Nat.sqrt B) + 1 := by omega
      have hnot : ¬(Nat.sqrt B < k + 1 ∧ Nat.Prime (k + 1)) := fun hc => by omega
      have hpr : primeRangeProd (Nat.sqrt B) (k + 1) =
          primeRangeProd (Nat.sqrt B) k := by
        rw [primeRangeProd_succ, ite_false hnot]
      rw [hmin, hpr, pow_succ, primePowProd_succ]
      split
      · next hp =>
        have hmp : maxPrimePowLe (k + 1) B ≤ B := maxPrimePowLe_le hp hB
        calc
          primePowProd B k * maxPrimePowLe (k + 1) B
            ≤ (primeRangeProd (Nat.sqrt B) k * B ^ min k (Nat.sqrt B)) * B :=
              Nat.mul_le_mul ihk hmp
          _ = primeRangeProd (Nat.sqrt B) k * (B ^ min k (Nat.sqrt B) * B) :=
              Nat.mul_assoc _ _ _
      · calc
          primePowProd B k
            = (primePowProd B k) * 1 := (Nat.mul_one _).symm
          _ ≤ (primeRangeProd (Nat.sqrt B) k * B ^ min k (Nat.sqrt B)) * B :=
              Nat.mul_le_mul ihk hB
          _ = primeRangeProd (Nat.sqrt B) k * (B ^ min k (Nat.sqrt B) * B) :=
              Nat.mul_assoc _ _ _
    · have hgt_sq : Nat.sqrt B < k + 1 := by omega
      have hsq_gt : B < (k + 1) * (k + 1) := Nat.sqrt_lt.mp hgt_sq
      have hmin : min (k + 1) (Nat.sqrt B) = min k (Nat.sqrt B) := by omega
      rw [hmin, primePowProd_succ, primeRangeProd_succ]
      by_cases hp : Nat.Prime (k + 1)
      · have hc : Nat.sqrt B < k + 1 ∧ Nat.Prime (k + 1) := ⟨hgt_sq, hp⟩
        have hmp_eq : maxPrimePowLe (k + 1) B = k + 1 :=
          maxPrimePowLe_eq_self_of_sq_gt hp hmB hsq_gt
        rw [ite_true hp, ite_true hc, hmp_eq]
        calc
          primePowProd B k * (k + 1)
            ≤ (primeRangeProd (Nat.sqrt B) k * B ^ min k (Nat.sqrt B)) * (k + 1) :=
              Nat.mul_le_mul_right (k + 1) ihk
          _ = primeRangeProd (Nat.sqrt B) k * (k + 1) * B ^ min k (Nat.sqrt B) := by
              ring
      · have hc : ¬(Nat.sqrt B < k + 1 ∧ Nat.Prime (k + 1)) := fun h => hp h.2
        rw [ite_false hp, ite_false hc]
        exact ihk

/-- **Elementary Sub-Exponential Bound on `lcm(1, ..., B)`**:
For every `B ≥ 1`, `lcmUpTo B ≤ 4^B * B^(Nat.sqrt B)` (proved purely in `ℕ` without `Real`
or the Prime Number Theorem). -/
theorem lcmUpTo_le_four_pow_mul_sqrt {B : ℕ} (hB : 1 ≤ B) :
    lcmUpTo B ≤ (4 ^ B) * (B ^ Nat.sqrt B) := by
  have hdvd : lcmUpTo B ≤ primePowProd B B :=
    Nat.le_of_dvd (primePowProd_pos B B) (lcmUpTo_dvd_primePowProd B)
  have haux := primePowProd_le_aux hB B (Nat.le_refl B)
  have hpr : primeRangeProd (Nat.sqrt B) B ≤ 4 ^ B :=
    le_trans (primeRangeProd_le_primorialNat (Nat.sqrt B) B) (primorialNat_le_four_pow B)
  have hpow : B ^ min B (Nat.sqrt B) ≤ B ^ Nat.sqrt B :=
    Nat.pow_le_pow_right hB (Nat.min_le_right B (Nat.sqrt B))
  exact le_trans hdvd (le_trans haux (Nat.mul_le_mul hpr hpow))

/-! ### 3. Shifted Legendre Superposition and Integer Horizon Vector `log2Wavefront` -/

/-- Unsigned shifted Legendre binomial coefficient `choose(B, k) * choose(B + k, k) ∈ ℕ`. -/
def legendreBinom (B k : ℕ) : ℕ :=
  Nat.choose B k * Nat.choose (B + k) k

/-- Signed shifted Legendre coefficient `(-1)^k * choose(B, k) * choose(B + k, k) ∈ ℤ`. -/
def legendreCoeff (B k : ℕ) : ℤ :=
  ((-1 : ℤ) ^ k) * (legendreBinom B k : ℤ)

/-- Positive integer `ln 2` multiplier `A_B = ∑_{k=0}^B choose(B, k) * choose(B + k, k)`. -/
def log2WeightA (B : ℕ) : ℕ :=
  (Finset.range (B + 1)).sum (fun k => legendreBinom B k)

theorem log2WeightA_pos (B : ℕ) : 0 < log2WeightA B := by
  unfold log2WeightA
  rw [Finset.sum_range_succ']
  have h0 : legendreBinom B 0 = 1 := by simp [legendreBinom]
  omega

/-- Polynomial quotient integral `∫_0^1 (t^k - (-1)^k)/(1 + t) dt = ∑_{j=1}^k (-1)^(k-j)/j`. -/
def polyQuotientIntegral (k : ℕ) : ℚ :=
  intervalSum (fun j => ((-1 : ℚ) ^ (k - j)) / (j : ℚ)) 1 (k + 1)

/-- Rational constant term `B_B = - ∑_{k=0}^B legendreCoeff B k * polyQuotientIntegral k`
satisfying `∑_{k=0}^B legendreCoeff B k * ∫_0^1 t^k/(1 + t) dt = A_B * ln 2 - B_B`. -/
def log2RatB (B : ℕ) : ℚ :=
  -(Finset.range (B + 1)).sum (fun k => (legendreCoeff B k : ℚ) * polyQuotientIntegral k)

/-- Exact integer numerator of `lcmUpTo B * polyQuotientIntegral k` (`k ≤ B`). -/
def polyQuotientScaledInt (B k : ℕ) : ℤ :=
  (Finset.range k).sum fun i =>
    ((-1 : ℤ) ^ (k - (1 + i))) * ((lcmUpTo B / (1 + i) : ℕ) : ℤ)

/-- Exact integer numerator `w_{B, 1} ∈ ℤ` of the Padé-compressed `ln 2` wavefront. -/
def log2NumInt (B : ℕ) : ℤ :=
  -(Finset.range (B + 1)).sum (fun k => legendreCoeff B k * polyQuotientScaledInt B k)

/-- Exact positive integer shared denominator `w_{B, 0} = lcmUpTo B * A_B ∈ ℤ`. -/
def log2DenInt (B : ℕ) : ℤ :=
  ((lcmUpTo B * log2WeightA B : ℕ) : ℤ)

/-- **Padé-Compressed Horizon State `log2Wavefront B : HorizonVec 1`**:
`w_B = (w_{B, 0}, w_{B, 1}) = (L_B * A_B, L_B * B_B) ∈ ℤ²`. -/
def log2Wavefront (B : ℕ) : HorizonVec 1 :=
  vec2 (log2DenInt B) (log2NumInt B)

theorem log2DenInt_pos (B : ℕ) : 0 < log2DenInt B := by
  unfold log2DenInt
  exact_mod_cast Nat.mul_pos (lcmUpTo_pos B) (log2WeightA_pos B)

private theorem int_cast_sum_range (n : ℕ) (f : ℕ → ℤ) :
    (((Finset.range n).sum f : ℤ) : ℚ) = (Finset.range n).sum (fun i => (f i : ℚ)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Int.cast_add, ih]

/-- **Denominator Compression Theorem**:
Scaling `polyQuotientIntegral k` (`k ≤ B`) by `lcmUpTo B` clears all denominators `1 .. k`
with **zero remainder**, matching `polyQuotientScaledInt B k` identically in `ℚ`! -/
theorem lcmUpTo_mul_polyQuotientIntegral {k B : ℕ} (hkB : k ≤ B) :
    (lcmUpTo B : ℚ) * polyQuotientIntegral k = (polyQuotientScaledInt B k : ℚ) := by
  unfold polyQuotientIntegral polyQuotientScaledInt intervalSum
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub, Finset.mul_sum, int_cast_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  have hi_lt : i < k := Finset.mem_range.mp hi
  dsimp only
  have hdvd : (1 + i) ∣ lcmUpTo B := dvd_lcmUpTo (by omega) (by omega)
  have hmul_nat : (lcmUpTo B / (1 + i)) * (1 + i) = lcmUpTo B := Nat.div_mul_cancel hdvd
  have hj0 : ((1 + i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv_q : (lcmUpTo B : ℚ) / ((1 + i : ℕ) : ℚ) =
      ((lcmUpTo B / (1 + i) : ℕ) : ℚ) := by
    rw [div_eq_iff hj0]
    exact_mod_cast hmul_nat.symm
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  calc
    (lcmUpTo B : ℚ) * (((-1 : ℚ) ^ (k - (1 + i))) / ((1 + i : ℕ) : ℚ))
      = ((-1 : ℚ) ^ (k - (1 + i))) * ((lcmUpTo B : ℚ) / ((1 + i : ℕ) : ℚ)) := by ring
    _ = ((-1 : ℚ) ^ (k - (1 + i))) * ((lcmUpTo B / (1 + i) : ℕ) : ℚ) := by rw [hdiv_q]

/-- Exact rational identity `(log2NumInt B : ℚ) = lcmUpTo B * log2RatB B`. -/
theorem log2NumInt_cast_eq (B : ℕ) :
    (log2NumInt B : ℚ) = (lcmUpTo B : ℚ) * log2RatB B := by
  unfold log2NumInt log2RatB
  rw [Int.cast_neg, int_cast_sum_range, mul_neg, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk_le : k ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Int.cast_mul, ← lcmUpTo_mul_polyQuotientIntegral hk_le]
  ring

end Horizon

end ConstructiveContinuum
