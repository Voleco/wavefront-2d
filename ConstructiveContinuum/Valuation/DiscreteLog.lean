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
   positive integers (`ofPosNat_mul`) and the Euler base `(dEVec B).toRat = dE B`.
2. **Hyperbolic Shoelace Logarithm (`wtLog`)**: Prime-basis linear extension of trapezoidal
   harmonic sums, proven strictly positive on `dEVec B` via rational secant/tangent telescoping.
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

theorem intervalSum_shift (f : ℕ → ℚ) (a d : ℕ) :
    intervalSum f a (a + d) = intervalSum (fun r => f (a + r)) 0 d := by
  unfold intervalSum
  have h1 : a + d - a = d := by omega
  have h2 : d - 0 = d := by omega
  rw [h1, h2]
  apply Finset.sum_congr rfl
  intro r _
  rw [Nat.zero_add]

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
      have hq_pos : 0 < n / n.minFac := by
        by_contra hq0
        have h0 : n / n.minFac = 0 := by omega
        rw [h0, Nat.mul_zero] at hmul
        omega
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
        by_contra hq0
        have h0 : n / n.minFac = 0 := by omega
        rw [h0, Nat.mul_zero] at hmul
        omega
      rw [ofPosNat_step h2, PrimeVec.toRat_add, PrimeVec.toRat_single, zpow_one,
          ih (n / n.minFac) hq_lt hq_pos]
      change (n.minFac : ℚ) * ((n / n.minFac : ℕ) : ℚ) = (n : ℚ)
      exact_mod_cast hmul
    · have hn1 : n = 1 := by omega
      subst hn1
      simp [ofPosNat_one]

theorem ofPosNat_prime_mul_aux (N : ℕ) :
    ∀ (p : Primes) (k : ℕ), 0 < k → p.val * k = N →
      ofPosNat N = PrimeVec.single p 1 + ofPosNat k := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro p k hk hN
    have hp2 : 2 ≤ p.val := p.prop.two_le
    have hN2 : 2 ≤ N := by
      have h2k : 2 ≤ p.val * k :=
        calc
          2 = 2 * 1 := by omega
          _ ≤ p.val * k := Nat.mul_le_mul hp2 hk
      omega
    have hq : Nat.Prime N.minFac := Nat.minFac_prime (by omega)
    let q : Primes := ⟨N.minFac, hq⟩
    have hdvdN : N.minFac ∣ p.val * k := by
      rw [hN]
      exact Nat.minFac_dvd N
    rw [ofPosNat_step hN2]
    change PrimeVec.single q 1 + ofPosNat (N / q.val) = PrimeVec.single p 1 + ofPosNat k
    rcases hq.dvd_mul.mp hdvdN with hqp | hqk
    · rcases p.prop.eq_one_or_self_of_dvd q.val hqp with hq1 | hqeq
      · have hq2 : 2 ≤ q.val := hq.two_le
        omega
      · have hqp_ext : q = p := Subtype.ext hqeq
        have hdiv : N / q.val = k := by
          rw [← hN, hqeq, Nat.mul_div_cancel_left k p.prop.pos]
        rw [hqp_ext, hdiv]
    · let k' := k / q.val
      have hk_eq : q.val * k' = k := Nat.mul_div_cancel' hqk
      have hk'_pos : 0 < k' := by
        by_contra hk'0
        have h0 : k' = 0 := by omega
        rw [h0, Nat.mul_zero] at hk_eq
        omega
      have hN_div : N / q.val = p.val * k' := by
        have hN' : N = q.val * (p.val * k') := by
          calc
            N = p.val * k := hN.symm
            _ = p.val * (q.val * k') := by rw [hk_eq]
            _ = q.val * (p.val * k') := by ring
        rw [hN', Nat.mul_div_cancel_left _ hq.pos]
      have hdiv_lt : N / q.val < N := Nat.div_lt_self (by omega) hq.one_lt
      have hk_lt : k < N := by
        have h2k : 2 * k ≤ p.val * k := Nat.mul_le_mul_right k hp2
        omega
      have ih1 := ih (N / q.val) hdiv_lt p k' hk'_pos hN_div.symm
      have ih2 := ih k hk_lt q k' hk'_pos hk_eq
      rw [ih1, ih2, ← add_assoc, add_comm (PrimeVec.single q 1) (PrimeVec.single p 1), add_assoc]

/-- Multiplicative-to-additive homomorphism of `ofPosNat`:
`ofPosNat (m * n) = ofPosNat m + ofPosNat n` for all `m, n > 0`. -/
theorem ofPosNat_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ofPosNat (m * n) = ofPosNat m + ofPosNat n := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm2 : 2 ≤ m
    · have hp : Nat.Prime m.minFac := Nat.minFac_prime (by omega)
      let p : Primes := ⟨m.minFac, hp⟩
      let m' := m / p.val
      have hm_eq : p.val * m' = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
      have hm'_lt : m' < m := Nat.div_lt_self hm hp.one_lt
      have hm'_pos : 0 < m' := by
        by_contra hm'0
        have h0 : m' = 0 := by omega
        rw [h0, Nat.mul_zero] at hm_eq
        omega
      have hmn_eq : m * n = p.val * (m' * n) := by
        rw [← hm_eq, Nat.mul_assoc]
      rw [hmn_eq, ofPosNat_prime_mul_aux _ p (m' * n) (Nat.mul_pos hm'_pos hn) rfl,
          ih m' hm'_lt hm'_pos, ofPosNat_step hm2]
      exact (add_assoc (PrimeVec.single p 1) (ofPosNat m') (ofPosNat n)).symm
    · have hm1 : m = 1 := by omega
      subst hm1
      rw [Nat.one_mul, ofPosNat_one, zero_add]

/-- Constructive factorization of a positive rational `num / den` (`num, den > 0`) into `PrimeVec`. -/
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

/-! ### 4. Hyperbolic Shoelace Logarithm `wtLog` and Purely Rational Positivity of `wtLog(dEVec)` -/

/-- Elementary trapezoidal harmonic summand `(1/2) * (1/k + 1/(k + 1))`. -/
def trapStep (k : ℕ) : ℚ :=
  (1 / 2 : ℚ) * (1 / (k : ℚ) + 1 / ((k + 1 : ℕ) : ℚ))

/-- Trapezoidal harmonic sum over `k ∈ [a, b)`. -/
def trapSum (a b : ℕ) : ℚ :=
  intervalSum trapStep a b

/-- Sampled rational node `(k / B, B / k)` on the algebraic equator `E₀ = {xw = 1}`. -/
def hypNode (B k : ℕ) : RatPoint :=
  ((k : ℚ) / (B : ℚ), (B : ℚ) / (k : ℚ))

/-- **Hyperbolic Shoelace Identity** (Equation 10 of the manuscript):
The oriented Shoelace triangle area from `hypNode B (k + 1)` to `hypNode B k` along `xw = 1`
coincides identically with the trapezoidal harmonic step `trapStep k`. -/
theorem sectorStep_hypNode_eq_trapStep {B k : ℕ} (hB : 0 < B) (hk : 0 < k) :
    sectorStep (hypNode B (k + 1)) (hypNode B k) = trapStep k := by
  unfold sectorStep wedge hypNode trapStep
  have hb0 : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB)
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hb0, hk0, hk1]
  ring

/-- Interior harmonic decomposition of `trapSum a b` for `0 < a < b`. -/
theorem trapSum_eq_harmonic {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    trapSum a b =
      1 / (2 * (a : ℚ)) +
        intervalSum (fun k => 1 / (k : ℚ)) (a + 1) b +
        1 / (2 * (b : ℚ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
  induction d with
  | zero =>
    rw [Nat.add_zero, trapSum, intervalSum_succ_right (Nat.le_refl a),
        intervalSum_self, intervalSum_self, zero_add]
    unfold trapStep
    have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
    have ha1 : (a : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [ha0, ha1]
    ring
  | succ m ih =>
    set c := a + 1 + m
    have hc_eq : a + 1 + (m + 1) = c + 1 := by omega
    rw [hc_eq, trapSum, intervalSum_succ_right (by omega), ← trapSum,
        ih (by omega), intervalSum_succ_right (by omega)]
    unfold trapStep
    have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc1 : (c : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hc0, hc1]
    ring

/-- Unnormalized Shoelace discrete logarithm on a prime generator `p ∈ ℙ` at budget `B`. -/
def wtLogPrime (B : ℕ) (p : Primes) : ℚ :=
  trapSum B (p.val * B)

/-- **Equation 10 (Explicit Harmonic Form of `wtLogPrime`)**:
`wtLogPrime B p = 1/(2B) + ∑_{k=B+1}^{pB-1} 1/k + 1/(2pB)` for all `B > 0`. -/
theorem wtLogPrime_eq_harmonic {B : ℕ} (hB : 0 < B) (p : Primes) :
    wtLogPrime B p =
      1 / (2 * (B : ℚ)) +
        intervalSum (fun k => 1 / (k : ℚ)) (B + 1) (p.val * B) +
        1 / (2 * (p.val : ℚ) * (B : ℚ)) := by
  have hp2 : 2 ≤ p.val := p.prop.two_le
  have hlt : B < p.val * B :=
    calc
      B = 1 * B := (Nat.one_mul B).symm
      _ < p.val * B := Nat.mul_lt_mul_of_pos_right (by omega) hB
  unfold wtLogPrime
  rw [trapSum_eq_harmonic hB hlt]
  congr 1
  push_cast
  ring

theorem sum_support_linear_eq_sum_of_subset (v : PrimeVec) (S : Finset Primes)
    (hS : v.support ⊆ S) (w : Primes → ℚ) :
    v.support.sum (fun p => (v p : ℚ) * w p) = S.sum (fun p => (v p : ℚ) * w p) := by
  apply PrimeVec.sum_primes_subset hS
  intro p _ hpnot
  rw [PrimeVec.not_mem_support.mp hpnot, Int.cast_zero, zero_mul]

/-- **Unnormalized Rational Discrete Logarithm `wtLog B`** on `PrimeVec`, defined by
constructive `ℤ`-linearity over the prime basis `ℙ`. -/
def wtLog (B : ℕ) (v : PrimeVec) : ℚ :=
  v.support.sum fun p => (v p : ℚ) * wtLogPrime B p

@[simp]
theorem wtLog_zero (B : ℕ) : wtLog B 0 = 0 := by
  simp [wtLog]

@[simp]
theorem wtLog_single (B : ℕ) (p : Primes) (a : ℤ) :
    wtLog B (PrimeVec.single p a) = (a : ℚ) * wtLogPrime B p := by
  by_cases ha : a = 0
  · have h0 : PrimeVec.single p a = 0 := by ext q; simp [ha]
    rw [h0, wtLog_zero, ha, Int.cast_zero, zero_mul]
  · unfold wtLog
    rw [PrimeVec.support_single_of_ne_zero ha, Finset.sum_singleton, PrimeVec.single_eq_same]

theorem wtLog_add (B : ℕ) (u v : PrimeVec) :
    wtLog B (u + v) = wtLog B u + wtLog B v := by
  let S := u.support ∪ v.support
  have huS : u.support ⊆ S := Finset.subset_union_left
  have hvS : v.support ⊆ S := Finset.subset_union_right
  have huvS : (u + v).support ⊆ S := fun p hp => (Finset.mem_filter.mp hp).1
  unfold wtLog
  rw [sum_support_linear_eq_sum_of_subset (u + v) S huvS,
      sum_support_linear_eq_sum_of_subset u S huS,
      sum_support_linear_eq_sum_of_subset v S hvS,
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [PrimeVec.add_apply, Int.cast_add, add_mul]

@[simp]
theorem wtLog_neg (B : ℕ) (v : PrimeVec) : wtLog B (-v) = -wtLog B v := by
  have h : wtLog B v + wtLog B (-v) = 0 := by
    rw [← wtLog_add, add_neg_cancel, wtLog_zero]
  linarith

theorem wtLog_sub (B : ℕ) (u v : PrimeVec) :
    wtLog B (u - v) = wtLog B u - wtLog B v := by
  rw [sub_eq_add_neg, wtLog_add, wtLog_neg, sub_eq_add_neg]

@[simp]
theorem wtLog_nsmul (B n : ℕ) (v : PrimeVec) :
    wtLog B (n • v) = (n : ℚ) * wtLog B v := by
  induction n with
  | zero =>
    rw [zero_nsmul, wtLog_zero, Nat.cast_zero, zero_mul]
  | succ m ih =>
    rw [succ_nsmul, wtLog_add, ih]
    push_cast
    ring

@[simp]
theorem wtLog_zsmul (B : ℕ) (z : ℤ) (v : PrimeVec) :
    wtLog B (z • v) = (z : ℚ) * wtLog B v := by
  cases z with
  | ofNat n =>
    change wtLog B (n • v) = ((n : ℕ) : ℚ) * wtLog B v
    exact wtLog_nsmul B n v
  | negSucc n =>
    change wtLog B (-((n + 1) • v)) = (Int.negSucc n : ℚ) * wtLog B v
    rw [wtLog_neg, wtLog_nsmul]
    push_cast
    ring

/-! #### Purely Rational Secant/Tangent Convexity Bounds on `trapSum` -/

/-- Secant linear upper interpolant of `1 / (m * k + t)` across `t ∈ [0, m]`. -/
def secantChord (m k t : ℕ) : ℚ :=
  ((m : ℚ) - (t : ℚ)) / ((m : ℚ) ^ 2 * (k : ℚ)) +
    (t : ℚ) / ((m : ℚ) ^ 2 * ((k + 1 : ℕ) : ℚ))

/-- Negated quadratic primitive telescoping `secantChord` across `r ∈ [0, m)`. -/
def secantPrim (m k t : ℕ) : ℚ :=
  -((t : ℚ) / ((m : ℚ) * (k : ℚ)) -
      (t : ℚ) ^ 2 / (2 * (m : ℚ) ^ 2 * (k : ℚ) * ((k + 1 : ℕ) : ℚ)))

theorem inv_le_secantChord {m k t : ℕ} (hm : 0 < m) (hk : 0 < k) (ht : t ≤ m) :
    1 / ((m * k + t : ℕ) : ℚ) ≤ secantChord m k t := by
  have hsub : ((m - t : ℕ) : ℚ) = (m : ℚ) - (t : ℚ) := Nat.cast_sub ht
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have hmkt : (m : ℚ) * (k : ℚ) + (t : ℚ) ≠ 0 := by positivity
  have hdiff : secantChord m k t - 1 / ((m * k + t : ℕ) : ℚ) =
      (t : ℚ) * ((m - t : ℕ) : ℚ) /
        ((m : ℚ) ^ 2 * (k : ℚ) * ((k + 1 : ℕ) : ℚ) * ((m * k + t : ℕ) : ℚ)) := by
    rw [hsub]
    unfold secantChord
    push_cast
    field_simp [hm0, hk0, hk1, hmkt]
    ring
  have hnonneg : 0 ≤ secantChord m k t - 1 / ((m * k + t : ℕ) : ℚ) := by
    rw [hdiff]
    positivity
  linarith

theorem secantPrim_diff {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (r : ℕ) :
    secantPrim m k r - secantPrim m k (r + 1) =
      (1 / 2 : ℚ) * (secantChord m k r + secantChord m k (r + 1)) := by
  unfold secantPrim secantChord
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hm0, hk0, hk1]
  ring

theorem secantPrim_total {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    secantPrim m k 0 - secantPrim m k m = trapStep k := by
  unfold secantPrim trapStep
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hm0, hk0, hk1]
  ring

/-- Subdividing `[k, k + 1]` into `m` subintervals strictly decreases trapezoidal area. -/
theorem block_trapStep_le {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    intervalSum trapStep (m * k) (m * (k + 1)) ≤ trapStep k := by
  have hm_eq : m * (k + 1) = m * k + m := Nat.mul_succ m k
  rw [hm_eq, intervalSum_shift, ← secantPrim_total hm hk,
      ← intervalSum_sub_telescope (Nat.zero_le m) (secantPrim m k)]
  apply intervalSum_le_intervalSum
  intro r _ hrm
  rw [secantPrim_diff hm hk r]
  have h1 := inv_le_secantChord hm hk (Nat.le_of_lt hrm)
  have h2 := inv_le_secantChord hm hk hrm
  have hidx : m * k + r + 1 = m * k + (r + 1) := by omega
  unfold trapStep
  rw [hidx]
  linarith

/-- Midpoint tangent lower bound `2 / x₀ - (m * k + t) / x₀²` at `x₀ = m(2k + 1)/2`. -/
def tangentLine (m k t : ℕ) : ℚ :=
  let x₀ : ℚ := (m : ℚ) * (2 * (k : ℚ) + 1) / 2
  2 / x₀ - ((m * k + t : ℕ) : ℚ) / x₀ ^ 2

/-- Negated quadratic primitive telescoping `tangentLine` across `r ∈ [0, m)`. -/
def tangentPrim (m k t : ℕ) : ℚ :=
  let x₀ : ℚ := (m : ℚ) * (2 * (k : ℚ) + 1) / 2
  -((t : ℚ) * (2 / x₀ - ((m * k : ℕ) : ℚ) / x₀ ^ 2) - (t : ℚ) ^ 2 / (2 * x₀ ^ 2))

theorem tangentLine_le_inv {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (t : ℕ) :
    tangentLine m k t ≤ 1 / ((m * k + t : ℕ) : ℚ) := by
  let x₀ : ℚ := (m : ℚ) * (2 * (k : ℚ) + 1) / 2
  let x : ℚ := ((m * k + t : ℕ) : ℚ)
  have hx₀_pos : 0 < x₀ := by positivity
  have hx_pos : 0 < x := Nat.cast_pos.mpr (by have := Nat.mul_pos hm hk; omega)
  have hx₀_ne : x₀ ≠ 0 := ne_of_gt hx₀_pos
  have hx_ne : x ≠ 0 := ne_of_gt hx_pos
  have hdiff : 1 / x - tangentLine m k t = (x - x₀) ^ 2 / (x * x₀ ^ 2) := by
    change 1 / x - (2 / x₀ - x / x₀ ^ 2) = (x - x₀) ^ 2 / (x * x₀ ^ 2)
    field_simp [hx₀_ne, hx_ne]
    ring
  have hnonneg : 0 ≤ 1 / x - tangentLine m k t := by
    rw [hdiff]
    positivity
  linarith

theorem tangentPrim_diff {m k : ℕ} (hm : 0 < m) (r : ℕ) :
    tangentPrim m k r - tangentPrim m k (r + 1) =
      (1 / 2 : ℚ) * (tangentLine m k r + tangentLine m k (r + 1)) := by
  unfold tangentPrim tangentLine
  have hx₀ : (m : ℚ) * (2 * (k : ℚ) + 1) / 2 ≠ 0 := ne_of_gt (by positivity)
  push_cast
  field_simp [hx₀]
  ring

theorem tangentPrim_total {m k : ℕ} (hm : 0 < m) :
    tangentPrim m k 0 - tangentPrim m k m = 2 / (2 * (k : ℚ) + 1) := by
  unfold tangentPrim
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hk2 : 2 * (k : ℚ) + 1 ≠ 0 := by positivity
  have hx₀ : (m : ℚ) * (2 * (k : ℚ) + 1) / 2 ≠ 0 := ne_of_gt (by positivity)
  push_cast
  field_simp [hm0, hk2, hx₀]
  ring

/-- Midpoint harmonic lower bound on the `m`-subdivided trapezoidal block. -/
theorem mid_le_block_trapStep {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    2 / (2 * (k : ℚ) + 1) ≤ intervalSum trapStep (m * k) (m * (k + 1)) := by
  have hm_eq : m * (k + 1) = m * k + m := Nat.mul_succ m k
  rw [hm_eq, intervalSum_shift, ← tangentPrim_total hm,
      ← intervalSum_sub_telescope (Nat.zero_le m) (tangentPrim m k)]
  apply intervalSum_le_intervalSum
  intro r _ _
  rw [tangentPrim_diff hm r]
  have h1 := tangentLine_le_inv hm hk r
  have h2 := tangentLine_le_inv hm hk (r + 1)
  have hidx : m * k + (r + 1) = m * k + r + 1 := by omega
  unfold trapStep
  rw [hidx] at h2
  linarith

theorem trapStep_sub_mid_le {k : ℕ} (hk : 0 < k) :
    trapStep k - 2 / (2 * (k : ℚ) + 1) ≤
      (1 / 8 : ℚ) * (1 / (k : ℚ) ^ 2 - 1 / ((k + 1 : ℕ) : ℚ) ^ 2) := by
  unfold trapStep
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have hk2 : 2 * (k : ℚ) + 1 ≠ 0 := by positivity
  have hdiff : (1 / 8 : ℚ) * (1 / (k : ℚ) ^ 2 - 1 / ((k + 1 : ℕ) : ℚ) ^ 2) -
      ((1 / 2 : ℚ) * (1 / (k : ℚ) + 1 / ((k + 1 : ℕ) : ℚ)) - 2 / (2 * (k : ℚ) + 1)) =
      1 / (8 * (k : ℚ) ^ 2 * ((k + 1 : ℕ) : ℚ) ^ 2 * (2 * (k : ℚ) + 1)) := by
    push_cast
    field_simp [hk0, hk1, hk2]
    ring
  have hpos : 0 ≤ (1 / 8 : ℚ) * (1 / (k : ℚ) ^ 2 - 1 / ((k + 1 : ℕ) : ℚ) ^ 2) -
      ((1 / 2 : ℚ) * (1 / (k : ℚ) + 1 / ((k + 1 : ℕ) : ℚ)) - 2 / (2 * (k : ℚ) + 1)) := by
    rw [hdiff]
    positivity
  linarith

/-- Single-prime mesh refinement bound: `0 ≤ wtLogPrime B p - trapSum (mB) (pmB) ≤ 1 / (8 B²)`. -/
theorem wtLogPrime_sub_scaled_trapSum_bounds {B m : ℕ} (hB : 0 < B) (hm : 0 < m) (p : Primes) :
    0 ≤ wtLogPrime B p - trapSum (m * B) (m * (p.val * B)) ∧
      wtLogPrime B p - trapSum (m * B) (m * (p.val * B)) ≤ 1 / (8 * (B : ℚ) ^ 2) := by
  have hp1 : 1 ≤ p.val := le_of_lt p.prop.one_lt
  have hBp : B ≤ p.val * B := by
    calc
      B = 1 * B := (Nat.one_mul B).symm
      _ ≤ p.val * B := Nat.mul_le_mul_right B hp1
  unfold wtLogPrime trapSum
  rw [intervalSum_mul_block hBp m trapStep, ← intervalSum_sub_eq]
  constructor
  · apply intervalSum_nonneg
    intro k hkB _
    have hk_pos : 0 < k := lt_of_lt_of_le hB hkB
    have hle := block_trapStep_le hm hk_pos
    linarith
  · have hstep : intervalSum (fun k => trapStep k - intervalSum trapStep (m * k) (m * (k + 1)))
        B (p.val * B) ≤
        intervalSum (fun k => (1 / 8 : ℚ) * (1 / (k : ℚ) ^ 2 - 1 / ((k + 1 : ℕ) : ℚ) ^ 2))
          B (p.val * B) := by
      apply intervalSum_le_intervalSum
      intro k hkB _
      have hk_pos : 0 < k := lt_of_lt_of_le hB hkB
      have hmid := mid_le_block_trapStep hm hk_pos
      have herr := trapStep_sub_mid_le hk_pos
      linarith
    rw [intervalSum_mul_const,
        intervalSum_sub_telescope hBp (fun k => 1 / (k : ℚ) ^ 2)] at hstep
    have htail : 0 ≤ 1 / ((p.val * B : ℕ) : ℚ) ^ 2 := by positivity
    have htop : (1 / 8 : ℚ) * (1 / (B : ℚ) ^ 2 - 1 / ((p.val * B : ℕ) : ℚ) ^ 2) ≤
        1 / (8 * (B : ℚ) ^ 2) := by linarith
    exact le_trans hstep htop

/-- **Purely Rational Block Comparison Theorem**:
For every `B ≥ 1` and `n ≥ 1`, the prime-basis linear extension `wtLog B (ofPosNat n)` satisfies
`0 ≤ wtLog B (ofPosNat n) - trapSum B (n * B) ≤ L(n) / (8 B²)`. -/
theorem wtLog_ofPosNat_bounds {B n : ℕ} (hB : 0 < B) (hn : 0 < n) :
    trapSum B (n * B) ≤ wtLog B (ofPosNat n) ∧
      wtLog B (ofPosNat n) ≤
        trapSum B (n * B) + (PrimeVec.wordLen (ofPosNat n) : ℚ) / (8 * (B : ℚ) ^ 2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn2 : 2 ≤ n
    · have hp : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
      let p : Primes := ⟨n.minFac, hp⟩
      let m := n / p.val
      have hmul : p.val * m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hm_lt : m < n := Nat.div_lt_self hn hp.one_lt
      have hm_pos : 0 < m := by
        by_contra hm0
        have h0 : m = 0 := by omega
        rw [h0, Nat.mul_zero] at hmul
        omega
      have ihm := ih m hm_lt hm_pos
      have hBm : B ≤ m * B := by
        calc
          B = 1 * B := (Nat.one_mul B).symm
          _ ≤ m * B := Nat.mul_le_mul_right B hm_pos
      have hmn : m * B ≤ n * B := Nat.mul_le_mul_right B (by rw [← hmul]; exact Nat.le_mul_of_pos_left m hp.pos)
      have hsplit : trapSum B (n * B) = trapSum B (m * B) + trapSum (m * B) (n * B) :=
        (intervalSum_add_adjacent hBm hmn trapStep).symm
      have hnb_eq : n * B = m * (p.val * B) := by
        rw [← hmul]
        ring
      have hwt : wtLog B (ofPosNat n) = wtLogPrime B p + wtLog B (ofPosNat m) := by
        rw [ofPosNat_step hn2, wtLog_add, wtLog_single, Int.cast_one, one_mul]
      have hlen : (PrimeVec.wordLen (ofPosNat n) : ℚ) =
          1 + (PrimeVec.wordLen (ofPosNat m
