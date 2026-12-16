/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Core.WordMetric
public import ConstructiveContinuum.Valuation.TwinConstants
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Tactic.Linarith

/-!
# Constructive Prime-Basis Discrete Logarithm, Rational Haar Measure, and Exact Surjectivity

File path: `ConstructiveContinuum/Valuation/DiscreteLog.lean`

This file formalizes Section 5.1 and Section 5.2 of the manuscript strictly over `ℚ` and
`PrimeVec`, completely free of `Real.log` and `padicValRat`, with 100% `#eval`-computable
definitions:
1. **Constructive Factorization (`ofPosNat`, `dEVec`)**: Exact prime-vector representation of
   positive integers and the Euler base `(dEVec B).toRat = dE B`.
2. **Hyperbolic Shoelace Logarithm (`wtLog`)**: Prime-basis linear extension of trapezoidal
   harmonic sums, proven strictly positive on `dEVec B` via rational secant-convexity telescoping.
3. **Normalized `dLog` & Rational Haar Valuation (`haarMeasure`)**: Exact group homomorphism
   satisfying `dLog B (dEVec B) = 1` and multiplicative translation invariance.
4. **Computable Preimage (`preimageDLog`) & Exact Surjectivity (`dLog_surjective`)**:
   Explicit algorithm inverting `dLog B : PrimeVec → ℚ` via Bertrand--Chebyshev prime search,
   `stripPrime` denominator isolation, and constructive Bézout combinations (`Int.gcdA`/`gcdB`).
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
    induction d with
    | zero =>
      simp [intervalSum_self]
    | succ m ih =>
      rw [← Nat.add_assoc, intervalSum_succ_right (by omega),
          intervalSum_succ_right (by omega)]
      exact add_le_add (ih (by omega) fun k hk1 hk2 => h k hk1 (by omega))
        (h (a + m) (by omega) (by omega))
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
  change (if a ∈ s₁ then insert a (t.filter fun p => p ∈ s₁) else t.filter fun p => p ∈ s₁).prod f =
    f a * t.prod f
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
    (-v).toRat = (v.toRat * (-v).toRat) / v.toRat := by field_simp [hv0]
    _ = 1 / v.toRat := by rw [hmul]
    _ = (v.toRat)⁻¹ := one_div v.toRat

theorem toRat_sub (v w : PrimeVec) : (v - w).toRat = v.toRat / w.toRat := by
  rw [sub_eq_add_neg, toRat_add, toRat_neg, div_eq_mul_inv]

theorem toRat_nsmul (n : ℕ) (v : PrimeVec) : (n • v).toRat = v.toRat ^ n := by
  induction n with
  | zero =>
    rw [zero_nsmul, toRat_zero, pow_zero]
  | succ m ih =>
    rw [succ_nsmul, toRat_add, ih, pow_succ]

theorem toRat_zsmul (z : ℤ) (v : PrimeVec) : (z • v).toRat = v.toRat ^ z := by
  cases z with
  | ofNat n =>
    change (n • v).toRat = v.toRat ^ (n : ℤ)
    rw [toRat_nsmul, zpow_natCast]
  | negSucc n =>
    change (-((n + 1) • v)).toRat = v.toRat ^ (Int.negSucc n)
    rw [toRat_neg, toRat_nsmul, zpow_negSucc]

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
  exact dif_neg (by omega)

@[simp]
theorem ofPosNat_one : ofPosNat 1 = 0 :=
  ofPosNat_eq_zero_of_le_one (Nat.le_refl 1)

theorem ofPosNat_step {n : ℕ} (hn : 2 ≤ n) :
    ofPosNat n =
      PrimeVec.single ⟨n.minFac, Nat.minFac_prime (by omega)⟩ 1 +
        ofPosNat (n / n.minFac) := by
  rw [ofPosNat]
  exact dif_pos hn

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
      have hq_pos : 0 < n / n.min