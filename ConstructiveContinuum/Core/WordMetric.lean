/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Core.PrimeVec

/-!
# Cayley Word Metric, Discrete Gap Rigidity, and Exact Cancellation Law

File path: `ConstructiveContinuum/Core/WordMetric.lean`

This file develops the metric geometry of `PrimeVec` on the prime-generated Cayley graph:
1. **Word Length `wordLen`**: `L(x) = ∑_{p ∈ ℙ} |α_p| ∈ ℕ`, strictly computable.
2. **Discrete Gap Rigidity**: `wordLen x < 1 ↔ x = 0` (Lemma 4.2 of the manuscript).
3. **Cancellation Factor `cancelFactor`**: The Gromov product `C(x, w)` counting annihilated
   opposing prime steps on the Cayley tree.
4. **Exact Word Length Equation & Interference Ceiling**:
   `wordLen (x + w) + 2 * cancelFactor x w = wordLen x + wordLen w` and
   `cancelFactor x w ≤ min (wordLen x) (wordLen w)` (Theorem 3.3 of the manuscript).
-/

@[expose] public section

namespace ConstructiveContinuum

namespace PrimeVec

/-- Constructive, choice-free lemma: a finite sum of natural numbers over `Primes` is `0`
iff every term is `0`. -/
theorem sum_primes_eq_zero_iff {s : Finset Primes} {f : Primes → ℕ} :
    s.sum f = 0 ↔ ∀ p ∈ s, f p = 0 := by
  refine Finset.induction_on s (by simp) ?_
  intro a t ha ih
  rw [Finset.sum_insert ha]
  change (f a + t.sum f = 0) ↔ ∀ p ∈ insert a t, f p = 0
  constructor
  · intro hsum p hp
    have ha0 : f a = 0 := by omega
    have ht0 : t.sum f = 0 := by omega
    rcases Finset.mem_insert.mp hp with rfl | hpt
    · exact ha0
    · exact ih.mp ht0 p hpt
  · intro hall
    have ha0 : f a = 0 := hall a (Finset.mem_insert_self a t)
    have ht0 : t.sum f = 0 := ih.mpr fun p hpt => hall p (Finset.mem_insert_of_mem hpt)
    omega

/-- Constructive, choice-free monotonicity of `Finset.sum` on `Primes → ℕ`. -/
theorem sum_primes_le_sum {s : Finset Primes} {f g : Primes → ℕ}
    (h : ∀ p ∈ s, f p ≤ g p) : s.sum f ≤ s.sum g := by
  revert h
  refine Finset.induction_on s (by simp) ?_
  intro a t ha ih h
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  change f a + t.sum f ≤ g a + t.sum g
  have ha_le : f a ≤ g a := h a (Finset.mem_insert_self a t)
  have ht_le : t.sum f ≤ t.sum g := ih fun p hp => h p (Finset.mem_insert_of_mem hp)
  omega

/-- Constructive, choice-free `sum_subset` on `Finset Primes` using `Finset.filter`, avoiding
`Classical.choice` inside Mathlib's generic `Finset.sum_subset`. -/
theorem sum_primes_subset {M : Type*} [AddCommMonoid M] {s₁ s₂ : Finset Primes}
    (h : s₁ ⊆ s₂) (f : Primes → M) (hf : ∀ p ∈ s₂, p ∉ s₁ → f p = 0) :
    s₁.sum f = s₂.sum f := by
  have hfilter : s₂.filter (fun p => p ∈ s₁) = s₁ := by
    ext p
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hp => h hp
  rw [← hfilter]
  clear h hfilter
  revert hf
  refine Finset.induction_on s₂ (by simp) ?_
  intro a t ha ih hf
  have hft : ∀ p ∈ t, p ∉ s₁ → f p = 0 := fun p hpt hpnot =>
    hf p (Finset.mem_insert_of_mem hpt) hpnot
  rw [Finset.filter_insert, Finset.sum_insert ha]
  change (if a ∈ s₁ then insert a (t.filter fun p => p ∈ s₁) else t.filter fun p => p ∈ s₁).sum f =
    f a + t.sum f
  split
  · next has₁ =>
    have ha_not : a ∉ t.filter (fun p => p ∈ s₁) := fun hmem =>
      ha (Finset.mem_filter.mp hmem).1
    rw [Finset.sum_insert ha_not]
    change f a + (t.filter fun p => p ∈ s₁).sum f = f a + t.sum f
    rw [ih hft]
  · next has₁ =>
    rw [hf a (Finset.mem_insert_self a t) has₁, zero_add, ih hft]

/-- Helper lemma: summing a function `f` with `f 0 = 0` over `v.support` equals summing over
any larger `Finset` `S ⊇ v.support`. -/
theorem sum_support_eq_sum_of_subset {M : Type*} [AddCommMonoid M] (v : PrimeVec)
    (S : Finset Primes) (hS : v.support ⊆ S) (f : ℤ → M) (hf0 : f 0 = 0) :
    v.support.sum (fun p => f (v p)) = S.sum (fun p => f (v p)) := by
  apply sum_primes_subset hS
  intro p _ hpnot
  rw [not_mem_support.mp hpnot, hf0]

/-! ### 1. Word Length and Word Metric -/

/-- The Cayley word length `L(v) = ∑_{p ∈ ℙ} |v(p)| ∈ ℕ`, measuring the minimal number of prime
multiplications and divisions needed to generate `v` from the identity. -/
def wordLen (v : PrimeVec) : ℕ :=
  v.support.sum fun p => (v p).natAbs

/-- The Cayley word distance `d_W(v, w) = L(w - v)` on `PrimeVec`. -/
def wordDist (v w : PrimeVec) : ℕ :=
  wordLen (w - v)

@[simp]
theorem wordLen_zero : wordLen 0 = 0 := by
  simp [wordLen]

@[simp]
theorem wordLen_neg (v : PrimeVec) : wordLen (-v) = wordLen v := by
  unfold wordLen
  have hsupp : (-v).support = v.support := rfl
  rw [hsupp]
  apply Finset.sum_congr rfl
  intro p _
  rw [neg_apply]
  exact Int.natAbs_neg (v p)

@[simp]
theorem wordLen_single (p : Primes) (a : ℤ) : wordLen (single p a) = a.natAbs := by
  by_cases ha : a = 0
  · have h0 : single p a = 0 := by ext q; simp [ha]
    rw [h0, wordLen_zero, ha]
    rfl
  · unfold wordLen
    rw [support_single_of_ne_zero ha, Finset.sum_singleton, single_eq_same]

theorem wordLen_eq_sum_of_subset (v : PrimeVec) (S : Finset Primes) (hS : v.support ⊆ S) :
    wordLen v = S.sum (fun p => (v p).natAbs) :=
  sum_support_eq_sum_of_subset v S hS Int.natAbs rfl

/-! ### 2. Topological Rigidity of the Identity (Discrete Gap) -/

/-- `wordLen v = 0` if and only if `v = 0`. -/
@[simp]
theorem wordLen_eq_zero_iff {v : PrimeVec} : wordLen v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext p
    change v p = 0
    by_cases hp : p ∈ v.support
    · unfold wordLen at h
      have habs : (v p).natAbs = 0 := sum_primes_eq_zero_iff.mp h p hp
      omega
    · exact not_mem_support.mp hp
  · intro hv
    subst hv
    exact wordLen_zero

/-- **Topological Rigidity of the Identity** (Lemma 4.2):
Because `wordLen` takes values in `ℕ`, the open ball of radius `1` around `0` is `{0}`. -/
theorem wordLen_lt_one_iff {v : PrimeVec} : wordLen v < 1 ↔ v = 0 := by
  have h : wordLen v < 1 ↔ wordLen v = 0 := by omega
  rw [h, wordLen_eq_zero_iff]

theorem wordLen_pos_iff {v : PrimeVec} : 0 < wordLen v ↔ v ≠ 0 := by
  constructor
  · intro hpos heq
    subst heq
    rw [wordLen_zero] at hpos
    omega
  · intro hne
    have h0 : wordLen v ≠ 0 := fun hz => hne (wordLen_eq_zero_iff.mp hz)
    omega

/-! ### 3. Cancellation Factor (Gromov Product) and Exact Word Length Equation -/

/-- Single-prime exponent cancellation count between integers `a` and `b`:
non-zero if and only if `a` and `b` have strictly opposite signs, equal to `min(|a|, |b|)`. -/
def intCancel (a b : ℤ) : ℕ :=
  if (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) then
    min a.natAbs b.natAbs
  else
    0

@[simp]
theorem intCancel_zero_left (b : ℤ) : intCancel 0 b = 0 := by
  simp [intCancel]

@[simp]
theorem intCancel_zero_right (a : ℤ) : intCancel a 0 = 0 := by
  simp [intCancel]

theorem intCancel_comm (a b : ℤ) : intCancel a b = intCancel b a := by
  unfold intCancel
  split <;> split <;> omega

/-- Core integer identity: `|a + b| + 2 * intCancel a b = |a| + |b|`. -/
theorem natAbs_add_add_two_mul_intCancel (a b : ℤ) :
    (a + b).natAbs + 2 * intCancel a b = a.natAbs + b.natAbs := by
  unfold intCancel
  split <;> omega

/-- Termwise ceiling: `intCancel a b ≤ min(|a|, |b|)`. -/
theorem intCancel_le_min (a b : ℤ) : intCancel a b ≤ min a.natAbs b.natAbs := by
  unfold intCancel
  split <;> omega

/-- The greatest common **Cancellation Factor** `C(x, w)` (Gromov product) of two `PrimeVec`
states, counting opposing prime steps that annihilate when multiplying `x` and `w`. -/
def cancelFactor (x w : PrimeVec) : ℕ :=
  (x.support ∪ w.support).sum fun p => intCancel (x p) (w p)

theorem cancelFactor_comm (x w : PrimeVec) : cancelFactor x w = cancelFactor w x := by
  unfold cancelFactor
  rw [Finset.union_comm]
  apply Finset.sum_congr rfl
  intro p _
  exact intCancel_comm (x p) (w p)

@[simp]
theorem cancelFactor_self_neg (x : PrimeVec) : cancelFactor x (-x) = wordLen x := by
  unfold cancelFactor wordLen
  have hneg : (-x).support = x.support := rfl
  rw [hneg, Finset.union_self]
  apply Finset.sum_congr rfl
  intro p hp
  have hx : x p ≠ 0 := mem_support.mp hp
  rw [neg_apply]
  unfold intCancel
  split
  · omega
  · next hnot =>
    exfalso
    omega

/-- **Exact Word Length Equation (Additive Form)** (Theorem 3.3):
`L(x + w) + 2 C(x, w) = L(x) + L(w)`. -/
theorem wordLen_add_add_two_mul_cancelFactor (x w : PrimeVec) :
    wordLen (x + w) + 2 * cancelFactor x w = wordLen x + wordLen w := by
  let S := x.support ∪ w.support
  have hxS : x.support ⊆ S := Finset.subset_union_left
  have hwS : w.support ⊆ S := Finset.subset_union_right
  have hxwS : (x + w).support ⊆ S := fun p hp => (Finset.mem_filter.mp hp).1
  rw [wordLen_eq_sum_of_subset (x + w) S hxwS,
      wordLen_eq_sum_of_subset x S hxS,
      wordLen_eq_sum_of_subset w S hwS]
  unfold cancelFactor
  change S.sum (fun p => (x p + w p).natAbs) + 2 * S.sum (fun p => intCancel (x p) (w p)) =
    S.sum (fun p => (x p).natAbs) + S.sum (fun p => (w p).natAbs)
  rw [Nat.two_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have h := natAbs_add_add_two_mul_intCancel (x p) (w p)
  omega

/-- **Graph-Theoretic Interference Ceiling** (Theorem 3.3, Equation 3):
Path cancellation can never exceed the word length of either branch:
`C(x, w) ≤ min(L(x), L(w))`. -/
theorem cancelFactor_le_min (x w : PrimeVec) :
    cancelFactor x w ≤ min (wordLen x) (wordLen w) := by
  let S := x.support ∪ w.support
  have hleft : cancelFactor x w ≤ wordLen x := by
    rw [wordLen_eq_sum_of_subset x S Finset.subset_union_left]
    apply sum_primes_le_sum
    intro p _
    have hc := intCancel_le_min (x p) (w p)
    omega
  have hright : cancelFactor x w ≤ wordLen w := by
    rw [wordLen_eq_sum_of_subset w S Finset.subset_union_right]
    apply sum_primes_le_sum
    intro p _
    have hc := intCancel_le_min (x p) (w p)
    omega
  omega

/-- Triangle inequality on the prime Cayley graph: `L(x + w) ≤ L(x) + L(w)`. -/
theorem wordLen_add_le (x w : PrimeVec) : wordLen (x + w) ≤ wordLen x + wordLen w := by
  have h := wordLen_add_add_two_mul_cancelFactor x w
  omega

/-- **Exact Word Length Equation (Subtractive Form)**:
`L(x + w) = L(x) + L(w) - 2 C(x, w)`. -/
theorem wordLen_add_eq (x w : PrimeVec) :
    wordLen (x + w) = wordLen x + wordLen w - 2 * cancelFactor x w := by
  have h := wordLen_add_add_two_mul_cancelFactor x w
  omega

/-- **Parity Conservation Law**:
`L(x + w) % 2 = (wordLen x + wordLen w) % 2`. -/
theorem wordLen_add_mod_two (x w : PrimeVec) :
    wordLen (x + w) % 2 = (wordLen x + wordLen w) % 2 := by
  have h := wordLen_add_add_two_mul_cancelFactor x w
  omega

/-- Exact word length equation for the angular ratio `x - w` (`x / w` in rationals). -/
theorem wordLen_sub_eq (x w : PrimeVec) :
    wordLen (x - w) = wordLen x + wordLen w - 2 * cancelFactor x (-w) := by
  have h := wordLen_add_eq x (-w)
  rwa [wordLen_neg] at h

/-- Total budget consumed by a 2D state `P = (x, w)`: `B(P) = L(x) + L(w)`. -/
def State.budget (P : State) : ℕ :=
  wordLen P.x + wordLen P.w

end PrimeVec

end ConstructiveContinuum
