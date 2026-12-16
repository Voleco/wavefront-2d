/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Core.WordMetric
public import ConstructiveContinuum.Valuation.TwinConstants
public import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive Factorization and Unnormalized Harmonic-Shoelace Logarithm (`HarmonicLog`)

File path: `ConstructiveContinuum/Valuation/HarmonicLog.lean`

This file establishes the arithmetic and geometric base of Section 5.1 of the manuscript:
1. **Constructive Interval Sums (`intervalSum`)**: Choice-free finite summation and splitting.
2. **Multiplicative Evaluation (`PrimeVec.toRat`)**: Homomorphism `(PrimeVec, +) → ℚ_{>0}`.
3. **Constructive Factorization (`ofPosNat`, `dEVec`)**: `minFac`-driven integer factorization
   and `(dEVec B).toRat = dE B`.
4. **Hyperbolic Shoelace Logarithm (`wtLog`)**: Equivalence between hyperbolic Shoelace area
   and the trapezoidal harmonic sum (Equation 10), extended `ℤ`-linearly to `PrimeVec`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Valuation

/-! ### 1. Constructive Interval Sums and Rational Inequalities -/

/-- Constructive sum of `f k` over `k ∈ [a, b)` (`k = a, a + 1, ..., b - 1`). -/
def intervalSum (f : ℕ → ℚ) (a b : ℕ) : ℚ :=
  (Finset.range (b - a)).sum fun j => f (a + j)

@[simp]
theorem intervalSum_self (f : ℕ → ℚ) (a : ℕ) : intervalSum f a a = 0 := by
  simp [intervalSum]

theorem intervalSum_eq_zero_of_le {a b : ℕ} (h : b ≤ a) (f : ℕ → ℚ) :
    intervalSum f a b = 0 := by
  unfold intervalSum
  rw [Nat.sub_eq_zero_of_le h, Finset.sum_range_zero]

theorem intervalSum_add_adjacent {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℚ) :
    intervalSum f a b + intervalSum f b c = intervalSum f a c := by
  have hsub : c - a = (b - a) + (c - b) := by omega
  unfold intervalSum
  rw [hsub, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  omega

theorem intervalSum_succ_right {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℚ) :
    intervalSum f a (b + 1) = intervalSum f a b + f b := by
  have hsub : b + 1 - a = (b - a) + 1 := by omega
  unfold intervalSum
  rw [hsub, Finset.sum_range_succ]
  have hidx : a + (b - a) = b := by omega
  rw [hidx]

theorem intervalSum_succ_left {a b : ℕ} (hab : a < b) (f : ℕ → ℚ) :
    intervalSum f a b = f a + intervalSum f (a + 1) b := by
  rw [← intervalSum_add_adjacent (Nat.le_succ a) hab f,
      intervalSum_succ_right (Nat.le_refl a), intervalSum_self, zero_add]

theorem intervalSum_shift_one (f : ℕ → ℚ) (a b : ℕ) :
    intervalSum (fun k => f (k + 1)) a b = intervalSum f (a + 1) (b + 1) := by
  unfold intervalSum
  have hsub : (b + 1) - (a + 1) = b - a := by omega
  rw [hsub]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [Nat.add_right_comm]

theorem intervalSum_add_distrib (a b : ℕ) (f g : ℕ → ℚ) :
    intervalSum (fun k => f k + g k) a b = intervalSum f a b + intervalSum g a b := by
  unfold intervalSum
  exact Finset.sum_add_distrib

theorem intervalSum_sub_eq (a b : ℕ) (f g : ℕ → ℚ) :
    intervalSum (fun k => f k - g k) a b = intervalSum f a b - intervalSum g a b := by
  unfold intervalSum
  exact Finset.sum_sub_distrib _ _

theorem intervalSum_mul_const (a b : ℕ) (c : ℚ) (f : ℕ → ℚ) :
    intervalSum (fun k => c * f k) a b = c * intervalSum f a b := by
  unfold intervalSum
  rw [Finset.mul_sum]

theorem intervalSum_sub_telescope {a b : ℕ} (hab : a ≤ b) (g : ℕ → ℚ) :
    intervalSum (fun k => g k - g (k + 1)) a b = g a - g b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    rw [Nat.add_zero, intervalSum_self, sub_self]
  | succ m ih =>
    rw [← Nat.add_assoc, intervalSum_succ_right (by omega), ih (by omega)]
    ring

theorem intervalSum_le_intervalSum {a b : ℕ} {f g : ℕ → ℚ}
    (h : ∀ k, a ≤ k → k < b → f k ≤ g k) :
    intervalSum f a b ≤ intervalSum g a b := by
  by_cases hab : a ≤ b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero =>
      simp [intervalSum_self]
    | succ m ih =>
      rw [← Nat.add_assoc, intervalSum_succ_right (by omega),
          intervalSum_succ_right (by omega)]
      have hhead : intervalSum f a (a + m) ≤ intervalSum g a (a + m) :=
        ih fun k hk1 hk2 => h k hk1 (by omega)
      have hlast : f (a + m) ≤ g (a + m) := h (a + m) (by omega) (by omega)
      exact add_le_add hhead hlast
  · have hba : b ≤ a := by omega
    rw [intervalSum_eq_zero_of_le hba, intervalSum_eq_zero_of_le hba]

theorem intervalSum_lt_intervalSum {a b : ℕ} (hab : a < b) {f g : ℕ → ℚ}
    (h : ∀ k, a ≤ k → k < b → f k < g k) :
    intervalSum f a b < intervalSum g a b := by
  rw [intervalSum_succ_left hab, intervalSum_succ_left hab]
  have hhead : f a < g a := h a (Nat.le_refl a) hab
  have htail : intervalSum f (a + 1) b ≤ intervalSum g (a + 1) b :=
    intervalSum_le_intervalSum fun k hk1 hk2 => le_of_lt (h k (by omega) hk2)
  linarith

theorem intervalSum_nonneg {a b : ℕ} {f : ℕ → ℚ}
    (hf : ∀ k, a ≤ k → k < b → 0 ≤ f k) : 0 ≤ intervalSum f a b := by
  have h0 : intervalSum (fun _ => 0) a b = 0 := by
    unfold intervalSum
    simp
  rw [← h0]
  exact intervalSum_le_intervalSum hf

theorem intervalSum_const {a b : ℕ} (hab : a ≤ b) (c : ℚ) :
    intervalSum (fun _ => c) a b = ((b - a : ℕ) : ℚ) * c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hsub : a + d - a = d := by omega
  rw [hsub]
  clear hab hsub
  induction d with
  | zero =>
    simp [intervalSum_self]
  | succ m ih =>
    rw [← Nat.add_assoc, intervalSum_succ_right (by omega), ih]
    push_cast
    ring

theorem intervalSum_mul_block {a c : ℕ} (hac : a ≤ c) (p : ℕ) (f : ℕ → ℚ) :
    intervalSum f (p * a) (p * c) =
      intervalSum (fun k => intervalSum f (p * k) (p * (k + 1))) a c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hac
  induction d with
  | zero =>
    simp [intervalSum_self]
  | succ m ih =>
    have h1 : p * a ≤ p * (a + m) := Nat.mul_le_mul_left p (by omega)
    have h2 : p * (a + m) ≤ p * (a + m + 1) := Nat.mul_le_mul_left p (by omega)
    rw [← Nat.add_assoc, ← intervalSum_add_adjacent h1 h2,
        intervalSum_succ_right (by omega), ih (by omega)]

end Valuation

/-! ### 2. Multiplicative Evaluation Homomorphism on `PrimeVec` -/

namespace PrimeVec

/-- Choice-free `prod_subset` on `Finset Primes`. -/
theorem prod_primes_subset {M : Type*} [CommMonoid M] {s₁ s₂ : Finset Primes}
    (h : s₁ ⊆ s₂) (f : Primes → M) (hf : ∀ p ∈ s₂, p ∉ s₁ → f p = 1) :
    s₁.prod f = s₂.prod f := by
  have hfilter : s₂.filter (fun p => p ∈ s₁) = s₁ := by
    ext p
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hp => h hp
  rw [← hfilter]
  clear h hfilter
  revert hf
  refine Finset.induction_on s₂ (by simp) ?_
  intro a t ha ih hf
  have hft : ∀ p ∈ t, p ∉ s₁ → f p = 1 := fun p hpt hpnot =>
    hf p (Finset.mem_insert_of_mem hpt) hpnot
  rw [Finset.filter_insert, Finset.prod_insert ha]
  change (if a ∈ s₁ then insert a (t.filter fun p => p ∈ s₁)
    else t.filter fun p => p ∈ s₁).prod f = f a * t.prod f
  split
  · next has₁ =>
    have ha_not : a ∉ t.filter (fun p => p ∈ s₁) := fun hmem =>
      ha (Finset.mem_filter.mp hmem).1
    rw [Finset.prod_insert ha_not]
    change f a * (t.filter fun p => p ∈ s₁).prod f = f a * t.prod f
    rw [ih hft]
  · next has₁ =>
    rw [hf a (Finset.mem_insert_self a t) has₁, one_mul, ih hft]

theorem toRat_eq_prod_of_subset (v : PrimeVec) (S : Finset Primes) (hS : v.support ⊆ S) :
    v.toRat = S.prod (fun p => (p.val : ℚ) ^ (v p)) := by
  apply prod_primes_subset hS
  intro p _ hpnot
  rw [not_mem_support.mp hpnot, zpow_zero]

theorem rat_zpow_pos {a : ℚ} (ha : 0 < a) (z : ℤ) : 0 < a ^ z := by
  cases z with
  | ofNat n =>
    change 0 < a ^ n
    positivity
  | negSucc n =>
    rw [zpow_negSucc]
    exact inv_pos.mpr (pow_pos ha (n + 1))

/-- Every `PrimeVec` evaluates to a strictly positive rational in `ℚ_{>0}`. -/
theorem toRat_pos (v : PrimeVec) : 0 < v.toRat := by
  unfold toRat
  refine Finset.induction_on v.support (by simp) ?_
  intro a t ha ih
  rw [Finset.prod_insert ha]
  have hap : (0 : ℚ) < (a.val : ℚ) := Nat.cast_pos.mpr a.prop.pos
  exact mul_pos (rat_zpow_pos hap (v a)) ih

theorem toRat_ne_zero (v : PrimeVec) : v.toRat ≠ 0 :=
  ne_of_gt (toRat_pos v)

/-- Multiplicative homomorphism property: `(v + w).toRat = v.toRat * w.toRat`. -/
theorem toRat_add (v w : PrimeVec) : (v + w).toRat = v.toRat * w.toRat := by
  let S := v.support ∪ w.support
  have hvS : v.support ⊆ S := Finset.subset_union_left
  have hwS : w.support ⊆ S := Finset.subset_union_right
  have hvwS : (v + w).support ⊆ S := fun p hp => (Finset.mem_filter.mp hp).1
  rw [toRat_eq_prod_of_subset (v + w) S hvwS,
      toRat_eq_prod_of_subset v S hvS,
      toRat_eq_prod_of_subset w S hwS,
      ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  have hp0 : (p.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt p.prop.pos)
  rw [add_apply]
  exact zpow_add₀ hp0 (v p) (w p)

theorem toRat_neg (v : PrimeVec) : (-v).toRat = (v.toRat)⁻¹ := by
  have hmul : v.toRat * (-v).toRat = 1 := by
    rw [← toRat_add, add_neg_cancel, toRat_zero]
  have hv0 : v.toRat ≠ 0 := toRat_ne_zero v
  calc
    (-v).toRat = 1 * (-v).toRat := (one_mul _).symm
    _ = ((v.toRat)⁻¹ * v.toRat) * (-v).toRat := by rw [inv_mul_cancel₀ hv0]
    _ = (v.toRat)⁻¹ * (v.toRat * (-v).toRat) := mul_assoc _ _ _
    _ = (v.toRat)⁻¹ * 1 := by rw [hmul]
    _ = (v.toRat)⁻¹ := mul_one _

theorem toRat_sub (v w : PrimeVec) : (v - w).toRat = v.toRat / w.toRat := by
  rw [sub_eq_add_neg, toRat_add, toRat_neg, div_eq_mul_inv]

theorem toRat_nsmul (n : ℕ) (v : PrimeVec) : (n • v).toRat = v.toRat ^ n := by
  induction n with
  | zero =>
    rw [zero_nsmul, toRat_zero, pow_zero]
  | succ m ih =>
    rw [succ_nsmul, toRat_add, ih, pow_succ]

theorem negSucc_zsmul (n : ℕ) (v : PrimeVec) :
    (Int.negSucc n) • v = -((n + 1) • v) :=
  SubNegMonoid.zsmul_neg' n v

theorem toRat_zsmul (z : ℤ) (v : PrimeVec) : (z • v).toRat = v.toRat ^ z := by
  cases z with
  | ofNat n =>
    change (n • v).toRat = v.toRat ^ (n : ℤ)
    rw [toRat_nsmul, zpow_natCast]
  | negSucc n =>
    rw [negSucc_zsmul, toRat_neg, toRat_nsmul, zpow_negSucc]

/-- Word length is strictly additive for vectors with non-negative exponents. -/
theorem wordLen_add_of_nonneg {v w : PrimeVec}
    (hv : ∀ p, 0 ≤ v p) (hw : ∀ p, 0 ≤ w p) :
    wordLen (v + w) = wordLen v + wordLen w := by
  have hcanc : cancelFactor v w = 0 := by
    unfold cancelFactor
    apply sum_primes_eq_zero_iff.mpr
    intro p _
    have hvp := hv p
    have hwp := hw p
    unfold intCancel
    split <;> omega
  have heq := wordLen_add_add_two_mul_cancelFactor v w
  rw [hcanc] at heq
  omega

/-- Natural-number evaluation of non-negative exponents `∏_{p ∈ S} p^(f p) ∈ ℕ`. -/
theorem dvd_prod_pow_primes {S : Finset Primes} {f : Primes → ℕ} {q : Primes}
    (hdvd : q.val ∣ S.prod (fun p => p.val ^ (f p))) :
    ∃ p ∈ S, p = q ∧ 0 < f p := by
  revert hdvd
  refine Finset.induction_on S ?_ ?_
  · intro h
    exfalso
    have hle := Nat.le_of_dvd Nat.one_pos h
    have hq2 := q.prop.two_le
    omega
  · intro a t ha ih hdvd
    rw [Finset.prod_insert ha] at hdvd
    rcases q.prop.dvd_mul.mp hdvd with hda | hdt
    · rcases Nat.eq_zero_or_pos (f a) with h0 | hpos
      · rw [h0, pow_zero] at hda
        exfalso
        have hle := Nat.le_of_dvd Nat.one_pos hda
        have hq2 := q.prop.two_le
        omega
      · have hqa : q.val ∣ a.val := q.prop.dvd_of_dvd_pow hda
        rcases a.prop.eq_one_or_self_of_dvd q.val hqa with h1 | heq
        · exfalso
          have hq2 := q.prop.two_le
          omega
        · refine ⟨a, Finset.mem_insert_self a t, ?_, hpos⟩
          ext
          exact heq.symm
    · obtain ⟨p, hpt, hpq, hfp⟩ := ih hdt
      exact ⟨p, Finset.mem_insert_of_mem hpt, hpq, hfp⟩

/-- Kernel triviality of `toRat` (Uniqueness in Fundamental Theorem of Arithmetic):
`v.toRat = 1` implies `v = 0`. -/
theorem eq_zero_of_toRat_eq_one {v : PrimeVec} (h : v.toRat = 1) : v = 0 := by
  let S := v.support
  let fPos : Primes → ℕ := fun p => (max (v p) 0).toNat
  let fNeg : Primes → ℕ := fun p => (max (-(v p)) 0).toNat
  have hexp : ∀ p : Primes, (p.val : ℚ) ^ (v p) * (p.val : ℚ) ^ (fNeg p) =
      (p.val : ℚ) ^ (fPos p) := fun p => by
    have hp0 : (p.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt p.prop.pos)
    rw [← zpow_natCast (p.val : ℚ) (fNeg p), ← zpow_natCast (p.val : ℚ) (fPos p),
        ← zpow_add₀ hp0]
    congr 1
    dsimp only [fPos, fNeg]
    omega
  have hprod_q : (S.prod fun p => (p.val : ℚ) ^ (fNeg p)) =
      (S.prod fun p => (p.val : ℚ) ^ (fPos p)) := by
    calc
      (S.prod fun p => (p.val : ℚ) ^ (fNeg p))
        = 1 * (S.prod fun p => (p.val : ℚ) ^ (fNeg p)) := (one_mul _).symm
      _ = v.toRat * (S.prod fun p => (p.val : ℚ) ^ (fNeg p)) := by rw [h]
      _ = (S.prod fun p => (p.val : ℚ) ^ (v p)) *
            (S.prod fun p => (p.val : ℚ) ^ (fNeg p)) := by rfl
      _ = S.prod (fun p => (p.val : ℚ) ^ (v p) * (p.val : ℚ) ^ (fNeg p)) :=
            Finset.prod_mul_distrib.symm
      _ = S.prod (fun p => (p.val : ℚ) ^ (fPos p)) := by
            apply Finset.prod_congr rfl
            intro p _
            exact hexp p
  have hprod_nat : S.prod (fun p => p.val ^ (fNeg p)) =
      S.prod (fun p => p.val ^ (fPos p)) := by
    exact_mod_cast hprod_q
  ext q
  change v q = 0
  by_cases hqS : q ∈ S
  · by_contra hne
    by_cases hpos : 0 < v q
    · have hfpos : 0 < fPos q := by dsimp only [fPos]; omega
      have hdvd_rhs : q.val ∣ S.prod (fun p => p.val ^ (fPos p)) := by
        have hpow : q.val ∣ q.val ^ (fPos q) := dvd_pow_self q.val (by omega)
        exact dvd_trans hpow (Finset.dvd_prod_of_mem (fun p => p.val ^ (fPos p)) hqS)
      rw [← hprod_nat] at hdvd_rhs
      obtain ⟨p, _, rfl, hfneg⟩ := dvd_prod_pow_primes hdvd_rhs
      dsimp only [fNeg] at hfneg
      omega
    · have hneg : v q < 0 := by omega
      have hfneg : 0 < fNeg q := by dsimp only [fNeg]; omega
      have hdvd_lhs : q.val ∣ S.prod (fun p => p.val ^ (fNeg p)) := by
        have hpow : q.val ∣ q.val ^ (fNeg q) := dvd_pow_self q.val (by omega)
        exact dvd_trans hpow (Finset.dvd_prod_of_mem (fun p => p.val ^ (fNeg p)) hqS)
      rw [hprod_nat] at hdvd_lhs
      obtain ⟨p, _, rfl, hfpos⟩ := dvd_prod_pow_primes hdvd_lhs
      dsimp only [fPos] at hfpos
      omega
  · exact not_mem_support.mp hqS

/-- **Exact Injectivity of `toRat`**: `PrimeVec` embeds injectively into `ℚ_{>0}`. -/
theorem toRat_injective : Function.Injective toRat := by
  intro v w hvw
  have hsub : (v - w).toRat = 1 := by
    rw [toRat_sub, hvw, div_self (toRat_ne_zero w)]
  have h0 : v - w = 0 := eq_zero_of_toRat_eq_one hsub
  ext p
  have hp : (v - w) p = 0 := by rw [h0]; rfl
  rw [sub_apply] at hp
  omega

end PrimeVec

namespace Valuation

/-! ### 3. Constructive Integer Factorization `ofPosNat` and `dEVec` -/

/-- Constructively factor any positive natural number `n` into its exact `PrimeVec` via `minFac`
(`0` and `1` map to `0 : PrimeVec`). 100% computable and choice-free. -/
def ofPosNat (n : ℕ) : PrimeVec :=
  if h : 2 ≤ n then
    have hp : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
    have hlt : n / n.minFac < n := Nat.div_lt_self (by omega) hp.one_lt
    PrimeVec.single ⟨n.minFac, hp⟩ 1 + ofPosNat (n / n.minFac)
  else
    0
termination_by n
decreasing_by exact hlt

theorem ofPosNat_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1) : ofPosNat n = 0 := by
  rw [ofPosNat]
  split
  · exfalso
    omega
  · rfl

@[simp]
theorem ofPosNat_one : ofPosNat 1 = 0 :=
  ofPosNat_eq_zero_of_le_one (Nat.le_refl 1)

theorem ofPosNat_step {n : ℕ} (hn : 2 ≤ n) :
    ofPosNat n =
      PrimeVec.single ⟨n.minFac, Nat.minFac_prime (by omega)⟩ 1 +
        ofPosNat (n / n.minFac) := by
  rw [ofPosNat]
  split
  · rfl
  · exfalso
    omega

theorem ofPosNat_prime (p : Primes) : ofPosNat p.val = PrimeVec.single p 1 := by
  have hp2 : 2 ≤ p.val := p.prop.two_le
  rw [ofPosNat_step hp2]
  have hmf : p.val.minFac = p.val := p.prop.minFac_eq
  have hdiv : p.val / p.val.minFac = 1 := by
    rw [hmf, Nat.div_self p.prop.pos]
  have hp_eq : (⟨p.val.minFac, Nat.minFac_prime (by omega)⟩ : Primes) = p := by
    ext
    exact hmf
  rw [hp_eq, hdiv, ofPosNat_one, add_zero]

theorem ofPosNat_nonneg (n : ℕ) (p : Primes) : 0 ≤ ofPosNat n p := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · have hp : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
      have hlt : n / n.minFac < n := Nat.div_lt_self (by omega) hp.one_lt
      rw [ofPosNat_step hn, PrimeVec.add_apply, PrimeVec.single_apply]
      have ihm := ih (n / n.minFac) hlt
      split <;> omega
    · rw [ofPosNat_eq_zero_of_le_one (by omega), PrimeVec.zero_apply]

theorem wordLen_ofPosNat_step {n : ℕ} (hn : 2 ≤ n) :
    PrimeVec.wordLen (ofPosNat n) = 1 + PrimeVec.wordLen (ofPosNat (n / n.minFac)) := by
  rw [ofPosNat_step hn]
  have hsingle_nonneg : ∀ q : Primes,
      0 ≤ PrimeVec.single ⟨n.minFac, Nat.minFac_prime (by omega)⟩ 1 q := by
    intro q
    rw [PrimeVec.single_apply]
    split <;> omega
  rw [PrimeVec.wordLen_add_of_nonneg hsingle_nonneg (ofPosNat_nonneg _),
      PrimeVec.wordLen_single]
  rfl

/-- Elementary word-length bound: `L(n) < n` for every positive integer `n ≥ 1`. -/
theorem wordLen_ofPosNat_lt {n : ℕ} (hn : 0 < n) : PrimeVec.wordLen (ofPosNat n) < n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : 2 ≤ n
    · have hp : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
      have hp2 : 2 ≤ n.minFac := hp.two_le
      have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hdvd
      have hq_lt : n / n.minFac < n := Nat.div_lt_self hn hp.one_lt
      have hq_pos : 0 < n / n.minFac := by
        rcases Nat.eq_zero_or_pos (n / n.minFac) with h0 | hpos
        · rw [h0, Nat.mul_zero] at hmul
          omega
        · exact hpos
      have ihq := ih (n / n.minFac) hq_lt hq_pos
      rw [wordLen_ofPosNat_step h2]
      have h2q : 2 * (n / n.minFac) ≤ n := by
        calc
          2 * (n / n.minFac) ≤ n.minFac * (n / n.minFac) := Nat.mul_le_mul_right _ hp2
          _ = n := hmul
      omega
    · have hn1 : n = 1 := by omega
      subst hn1
      rw [ofPosNat_one, PrimeVec.wordLen_zero]
      omega

/-- Exact evaluation of `ofPosNat n` back to `(n : ℚ)` for `n > 0`. -/
theorem toRat_ofPosNat {n : ℕ} (hn : 0 < n) : (ofPosNat n).toRat = (n : ℚ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : 2 ≤ n
    · have hp : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
      have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hdvd
      have hq_lt : n / n.minFac < n := Nat.div_lt_self hn hp.one_lt
      have hq_pos : 0 < n / n.minFac := by
        rcases Nat.eq_zero_or_pos (n / n.minFac) with h0 | hpos
        · rw [h0, Nat.mul_zero] at hmul
          omega
        · exact hpos
      rw [ofPosNat_step h2, PrimeVec.toRat_add, PrimeVec.toRat_single, zpow_one,
          ih (n / n.minFac) hq_lt hq_pos]
      change (n.minFac : ℚ) * ((n / n.minFac : ℕ) : ℚ) = (n : ℚ)
      exact_mod_cast hmul
    · have hn1 : n = 1 := by omega
      subst hn1
      simp [ofPosNat_one]

/-- Constructive factorization of positive rational `num / den` (`num, den > 0`) in `PrimeVec`. -/
def ofPosRatParts (num den : ℕ) : PrimeVec :=
  ofPosNat num - ofPosNat den

theorem toRat_ofPosRatParts {num den : ℕ} (hnum : 0 < num) (hden : 0 < den) :
    (ofPosRatParts num den).toRat = (num : ℚ) / (den : ℚ) := by
  unfold ofPosRatParts
  rw [PrimeVec.toRat_sub, toRat_ofPosNat hnum, toRat_ofPosNat hden]

/-- Exact `PrimeVec` representation of the Rational Euler Base `dE B = ((B + 1) / B) ^ B`. -/
def dEVec (B : ℕ) : PrimeVec :=
  if B = 0 then 0 else B • (ofPosNat (B + 1) - ofPosNat B)

/-- Evaluating `dEVec B` yields `dE B` identically for every `B : ℕ`. -/
@[simp]
theorem toRat_dEVec (B : ℕ) : (dEVec B).toRat = dE B := by
  by_cases hB : B = 0
  · subst hB
    simp [dEVec, dE]
  · have hpos : 0 < B := Nat.pos_of_ne_zero hB
    unfold dEVec
    simp only [hB, ↓reduceIte]
    rw [PrimeVec.toRat_nsmul, PrimeVec.toRat_sub,
        toRat_ofPosNat (by omega), toRat_ofPosNat hpos, dE_of_pos hpos]
    push_cast
    rfl

/-- Multiplicative additivity of `ofPosNat`: `ofPosNat (m * n) = ofPosNat m + ofPosNat n`. -/
theorem ofPosNat_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ofPosNat (m * n) = ofPosNat m + ofPosNat n := by
  apply PrimeVec.toRat_injective
  rw [toRat_ofPosNat (Nat.mul_pos hm hn), PrimeVec.toRat_add,
      toRat_ofPosNat hm, toRat_ofPosNat hn]
  push_cast
  rfl

/-- Power law for `ofPosNat`: `ofPosNat (n ^ k) = k • ofPosNat n` for `n > 0`. -/
theorem ofPosNat_pow {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ofPosNat (n ^ k) = k • ofPosNat n := by
  apply PrimeVec.toRat_injective
  rw [toRat_ofPosNat (pow_pos hn k), PrimeVec.toRat_nsmul, toRat_ofPosNat hn]
  push_cast
  rfl

/-- Exact factorization of prime powers: `ofPosNat (p ^ k) = (k : ℤ) • single p 1`. -/
theorem ofPosNat_prime_pow (p : Primes) (k : ℕ) :
    ofPosNat (p.val ^ k) = (k : ℤ) • PrimeVec.single p 1 := by
  rw [ofPosNat_pow p.prop.pos k, ofPosNat_prime]
  rfl

/-- Scale invariance (well-definedness on unreduced fractions) of `ofPosRatParts`. -/
theorem ofPosRatParts_mul_left {k a b : ℕ} (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) :
    ofPosRatParts (k * a) (k * b) = ofPosRatParts a b := by
  unfold ofPosRatParts
  rw [ofPosNat_mul hk ha, ofPosNat_mul hk hb]
  ext p
  simp only [PrimeVec.sub_apply, PrimeVec.add_apply]
  omega

/-! ### 4. Hyperbolic Shoelace Area and Unnormalized `wtLog` -/

/-- Sampled rational node `(k / B, B / k)` along the algebraic equator `xw = 1`. -/
def hypNode (B k : ℕ) : RatPoint :=
  ((k : ℚ) / (B : ℚ), (B : ℚ) / (k : ℚ))

/-- Elementary trapezoidal harmonic summand `(1 / 2) * (1 / k + 1 / (k + 1))`. -/
def trapStep (k : ℕ) : ℚ :=
  (1 / 2 : ℚ) * (1 / (k : ℚ) + 1 / ((k + 1 : ℕ) : ℚ))

/-- Trapezoidal harmonic sum over `[a, b)`. -/
def trapSum (a b : ℕ) : ℚ :=
  intervalSum trapStep a b

/-- Geometric Shoelace sector area along the hyperbolic equator from `t_{k+1}` to `t_k`
over `k ∈ [B, p * B)` (Equation 10, Line 1). -/
def wtLogPrimeGeom (B : ℕ) (p : Primes) : ℚ :=
  intervalSum (fun k => sectorStep (hypNode B (k + 1)) (hypNode B k)) B (p.val * B)

/-- Unnormalized rational logarithm on a prime `p` defined as `trapSum B (p * B)`. -/
def wtLogPrime (B : ℕ) (p : Primes) : ℚ :=
  trapSum B (p.val * B)

/-- Exact identity: each hyperbolic Shoelace wedge step coincides with `trapStep k`. -/
theorem sectorStep_hypNode_eq_trapStep {B k : ℕ} (hB : 0 < B) (hk : 0 < k) :
    sectorStep (hypNode B (k + 1)) (hypNode B k) = trapStep k := by
  have hb0 : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB)
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hBcancel : ∀ a c : ℚ, (a / (B : ℚ)) * ((B : ℚ) / c) = a / c := fun a c => by
    calc
      (a / (B : ℚ)) * ((B : ℚ) / c) = a * ((B : ℚ)⁻¹ * (B : ℚ)) * c⁻¹ := by
        simp only [div_eq_mul_inv]
        ring
      _ = a * 1 * c⁻¹ := by rw [inv_mul_cancel₀ hb0]
      _ = a / c := by
        simp only [div_eq_mul_inv]
        ring
  have hleft : ((k + 1 : ℕ) : ℚ) / (k : ℚ) = 1 + 1 / (k : ℚ) := by
    calc
      ((k + 1 : ℕ) : ℚ) / (k : ℚ) = ((k : ℚ) + 1) / (k : ℚ) := by push_cast; rfl
      _ = (k : ℚ) / (k : ℚ) + 1 / (k : ℚ) := add_div (k : ℚ) 1 (k : ℚ)
      _ = 1 + 1 / (k : ℚ) := by rw [div_self hk0]
  have hright : (k : ℚ) / ((k + 1 : ℕ) : ℚ) = 1 - 1 / ((k + 1 : ℕ) : ℚ) := by
    calc
      (k : ℚ) / ((k + 1 : ℕ) : ℚ) = (((k + 1 : ℕ) : ℚ) - 1) / ((k + 1 : ℕ) : ℚ) := by
        congr 1
        push_cast
        ring
      _ = ((k + 1 : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ) - 1 / ((k + 1 : ℕ) : ℚ) :=
        sub_div ((k + 1 : ℕ) : ℚ) 1 ((k + 1 : ℕ) : ℚ)
      _ = 1 - 1 / ((k + 1 : ℕ) : ℚ) := by rw [div_self hk1]
  unfold sectorStep wedge hypNode trapStep
  dsimp only
  rw [hBcancel, hBcancel, hleft, hright]
  ring

/-- Geometric hyperbolic Shoelace area equals `wtLogPrime B p` identically for all `B : ℕ`. -/
theorem wtLogPrimeGeom_eq_wtLogPrime (B : ℕ) (p : Primes) :
    wtLogPrimeGeom B p = wtLogPrime B p := by
  by_cases hB : B = 0
  · subst hB
    simp [wtLogPrimeGeom, wtLogPrime, trapSum, intervalSum]
  · have hpos : 0 < B := Nat.pos_of_ne_zero hB
    unfold wtLogPrimeGeom wtLogPrime trapSum intervalSum
    apply Finset.sum_congr rfl
    intro j _
    exact sectorStep_hypNode_eq_trapStep hpos (by omega)

/-- **Equation 10 (Boundary--Interior Harmonic Expansion)**:
For `B > 0`, `wtLogPrime B p = 1/(2B) + ∑_{k=B+1}^{pB-1} (1/k) + 1/(2pB)`. -/
theorem wtLogPrime_eq_harmonic {B : ℕ} (hB : 0 < B) (p : Primes) :
    wtLogPrime B p =
      1 / (2 * (B : ℚ)) +
        intervalSum (fun k => 1 / (k : ℚ)) (B + 1) (p.val * B) +
        1 / (2 * ((p.val * B : ℕ) : ℚ)) := by
  have hp2 : 2 ≤ p.val := p.prop.two_le
  have hlt : B < p.val * B := by
    calc
      B = 1 * B := (Nat.one_mul B).symm
      _ < 2 * B := by omega
      _ ≤ p.val * B := Nat.mul_le_mul_right B hp2
  have hhalf : ∀ x : ℚ, (1 / 2 : ℚ) * (1 / x) = 1 / (2 * x) := fun x => by
    rw [div_mul_div_comm, one_mul]
  unfold wtLogPrime trapSum trapStep
  rw [intervalSum_mul_const, intervalSum_add_distrib,
      intervalSum_shift_one (fun k : ℕ => 1 / (k : ℚ)) B (p.val * B),
      intervalSum_succ_left hlt, intervalSum_succ_right (by omega)]
  rw [← hhalf (B : ℚ), ← hhalf ((p.val * B : ℕ) : ℚ)]
  ring

theorem trapStep_pos {k : ℕ} (hk : 0 < k) : 0 < trapStep k := by
  have hk_q : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  unfold trapStep
  positivity

theorem wtLogPrime_pos {B : ℕ} (hB : 0 < B) (p : Primes) : 0 < wtLogPrime B p := by
  have hp2 : 2 ≤ p.val := p.prop.two_le
  have hlt : B < p.val * B := by
    calc
      B = 1 * B := (Nat.one_mul B).symm
      _ < 2 * B := by omega
      _ ≤ p.val * B := Nat.mul_le_mul_right B hp2
  unfold wtLogPrime trapSum
  rw [intervalSum_succ_left hlt]
  have hhead : 0 < trapStep B := trapStep_pos hB
  have htail : 0 ≤ intervalSum trapStep (B + 1) (p.val * B) :=
    intervalSum_nonneg fun _ hk _ => le_of_lt (trapStep_pos (by omega))
  linarith

/-- Prime-basis `ℤ`-linear extension `wtLog B : PrimeVec → ℚ`. -/
def wtLog (B : ℕ) (v : PrimeVec) : ℚ :=
  v.support.sum fun p => (v p : ℚ) * wtLogPrime B p

theorem wtLog_eq_sum_of_subset (B : ℕ) (v : PrimeVec) (S : Finset Primes) (hS : v.support ⊆ S) :
    wtLog B v = S.sum (fun p => (v p : ℚ) * wtLogPrime B p) := by
  apply PrimeVec.sum_primes_subset hS
  intro p _ hpnot
  rw [PrimeVec.not_mem_support.mp hpnot]
  simp

@[simp]
theorem wtLog_zero (B : ℕ) : wtLog B 0 = 0 := by
  simp [wtLog]

@[simp]
theorem wtLog_single (B : ℕ) (p : Primes) (a : ℤ) :
    wtLog B (PrimeVec.single p a) = (a : ℚ) * wtLogPrime B p := by
  by_cases ha : a = 0
  · have h0 : PrimeVec.single p a = 0 := by ext q; simp [ha]
    rw [h0, wtLog_zero, ha]
    simp
  · unfold wtLog
    rw [PrimeVec.support_single_of_ne_zero ha, Finset.sum_singleton, PrimeVec.single_eq_same]

/-- Exact group homomorphism property: `wtLog B (v + w) = wtLog B v + wtLog B w`. -/
theorem wtLog_add (B : ℕ) (v w : PrimeVec) :
    wtLog B (v + w) = wtLog B v + wtLog B w := by
  let S := v.support ∪ w.support
  have hvS : v.support ⊆ S := Finset.subset_union_left
  have hwS : w.support ⊆ S := Finset.subset_union_right
  have hvwS : (v + w).support ⊆ S := fun p hp => (Finset.mem_filter.mp hp).1
  rw [wtLog_eq_sum_of_subset B (v + w) S hvwS,
      wtLog_eq_sum_of_subset B v S hvS,
      wtLog_eq_sum_of_subset B w S hwS,
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [PrimeVec.add_apply]
  push_cast
  ring

theorem wtLog_neg (B : ℕ) (v : PrimeVec) : wtLog B (-v) = -wtLog B v := by
  have h0 : wtLog B v + wtLog B (-v) = 0 := by
    rw [← wtLog_add, add_neg_cancel, wtLog_zero]
  linarith

theorem wtLog_sub (B : ℕ) (v w : PrimeVec) : wtLog B (v - w) = wtLog B v - wtLog B w := by
  rw [sub_eq_add_neg, wtLog_add, wtLog_neg, sub_eq_add_neg]

theorem wtLog_nsmul (B n : ℕ) (v : PrimeVec) : wtLog B (n • v) = (n : ℚ) * wtLog B v := by
  induction n with
  | zero =>
    rw [zero_nsmul, wtLog_zero]
    simp
  | succ m ih =>
    rw [succ_nsmul, wtLog_add, ih]
    push_cast
    ring

theorem wtLog_zsmul (B : ℕ) (z : ℤ) (v : PrimeVec) : wtLog B (z • v) = (z : ℚ) * wtLog B v := by
  cases z with
  | ofNat n =>
    change wtLog B (n • v) = ((n : ℕ) : ℚ) * wtLog B v
    exact wtLog_nsmul B n v
  | negSucc n =>
    rw [PrimeVec.negSucc_zsmul, wtLog_neg, wtLog_nsmul, Int.negSucc_eq]
    push_cast
    ring

end Valuation

end ConstructiveContinuum
