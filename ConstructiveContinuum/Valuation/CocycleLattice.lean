/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Valuation.HarmonicCocycle
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperbolic Cocycle Lattice and `N - π(N)` Universal Generator Theorem (`CocycleLattice`)

File path: `ConstructiveContinuum/Valuation/CocycleLattice.lean`

This module establishes the finite-horizon algebraic structure of 2D harmonic cocycles over the
hyperbolic region `{(x, w) | 1 ≤ x, 1 ≤ w, x * w ≤ N}`, strictly within computable integer and
rational arithmetic (zero `Real`, zero `noncomputable`, zero `Classical.choice`):

1. **Constructive `N - π(N)` Enumeration (`NonPrimeIdx`, `rankOfNonPrime`, `nthNonPrime`)**:
   Constructively counts primes `primeCountUpto N = π(N)` and non-primes
   `nonPrimeCountUpto N = N - π(N)` in `[1, N]`, building an explicit order-preserving bijection
   between `NonPrimeIdx N` and `Fin (nonPrimeCountUpto N)`.
2. **Multiplicative Relation Kernel & Prime-Stripping Basis (`primeStripVec`)**:
   Defines the log-free multiplicative relation kernels `InIntLogKernel N` (over `ℤ` via
   `PrimeVec`) and `InRatLogKernel N` (over `ℚ`), proving explicit coordinate bijections onto
   `Fin (N - π(N)) → ℤ` and `Fin (N - π(N)) → ℚ`.
3. **Hyperbolic Horizon `x * w ≤ N` Cocycle Elimination (`elimCocycleWeight`)**:
   Constructs a `minFac`-driven recursive elimination algorithm decomposing every relation vector
   into elementary 2-cocycles `δ_{x, w} = e_x + e_w - e_{xw}` supported strictly inside
   `x * w ≤ N` (generating the saturated `ℤ`-lattice without index gap), and proves lossless
   reconstruction `∑_{k=1}^N c_k H̃_k = ∑_{x * w ≤ N} W(x, w) γ(x, w)`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Valuation

/-! ### 1. Constructive `π(N)` Counting & Explicit `Fin (N - π(N))` Bijection -/

/-- Exact count `π(N)` of prime numbers in `[1, N]`. -/
def primeCountUpto : ℕ → ℕ
  | 0 => 0
  | n + 1 => primeCountUpto n + if Nat.Prime (n + 1) then 1 else 0

/-- Exact count `N - π(N)` of non-prime numbers (`1` and composites) in `[1, N]`. -/
def nonPrimeCountUpto : ℕ → ℕ
  | 0 => 0
  | n + 1 => nonPrimeCountUpto n + if Nat.Prime (n + 1) then 0 else 1

theorem nonPrimeCountUpto_add_primeCountUpto (N : ℕ) :
    nonPrimeCountUpto N + primeCountUpto N = N := by
  induction N with
  | zero => rfl
  | succ k ih =>
    unfold nonPrimeCountUpto primeCountUpto
    split <;> omega

theorem primeCountUpto_le (N : ℕ) : primeCountUpto N ≤ N := by
  have h := nonPrimeCountUpto_add_primeCountUpto N
  omega

/-- Exact dimension formula: `nonPrimeCountUpto N = N - π(N)`. -/
theorem nonPrimeCountUpto_eq_sub (N : ℕ) :
    nonPrimeCountUpto N = N - primeCountUpto N := by
  have h := nonPrimeCountUpto_add_primeCountUpto N
  omega

theorem nonPrimeCountUpto_mono {a b : ℕ} (hab : a ≤ b) :
    nonPrimeCountUpto a ≤ nonPrimeCountUpto b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ k ih =>
    have hstep : a + (k + 1) = (a + k) + 1 := by omega
    rw [hstep, nonPrimeCountUpto]
    split <;> omega

theorem nonPrimeCountUpto_of_not_prime {n : ℕ} (hn : 1 ≤ n) (hnp : ¬ Nat.Prime n) :
    nonPrimeCountUpto n = nonPrimeCountUpto (n - 1) + 1 := by
  cases n with
  | zero => omega
  | succ k => simp [nonPrimeCountUpto, hnp]

/-- The subtype of non-prime indices (`1` and composite integers) in `[1, N]`. -/
abbrev NonPrimeIdx (N : ℕ) : Type :=
  { n : ℕ // 1 ≤ n ∧ n ≤ N ∧ ¬ Nat.Prime n }

/-- Order-preserving 0-based rank of a non-prime index `x ∈ NonPrimeIdx N`. -/
def rankOfNonPrime (N : ℕ) (x : NonPrimeIdx N) : Fin (nonPrimeCountUpto N) :=
  ⟨nonPrimeCountUpto (x.val - 1), by
    have h1 := nonPrimeCountUpto_of_not_prime x.prop.1 x.prop.2.2
    have h2 := nonPrimeCountUpto_mono x.prop.2.1
    omega⟩

/-- Inverse enumeration mapping `Fin (nonPrimeCountUpto N)` back to `NonPrimeIdx N`. -/
def nthNonPrime : (N : ℕ) → Fin (nonPrimeCountUpto N) → NonPrimeIdx N
  | 0, i => False.elim (by have hi := i.isLt; simp [nonPrimeCountUpto] at hi)
  | k + 1, i =>
    if hp : Nat.Prime (k + 1) then
      have hlt : i.val < nonPrimeCountUpto k := by
        have hi := i.isLt
        simpa [nonPrimeCountUpto, hp] using i.isLt
      let prev := nthNonPrime k ⟨i.val, hlt⟩
      ⟨prev.val, prev.prop.1, le_trans prev.prop.2.1 (Nat.le_succ k), prev.prop.2.2⟩
    else
      if hlt : i.val < nonPrimeCountUpto k then
        let prev := nthNonPrime k ⟨i.val, hlt⟩
        ⟨prev.val, prev.prop.1, le_trans prev.prop.2.1 (Nat.le_succ k), prev.prop.2.2⟩
      else
        ⟨k + 1, by omega, Nat.le_refl (k + 1), hp⟩

private theorem nthNonPrime_succ_of_prime {k : ℕ} (hp : Nat.Prime (k + 1))
    (i : Fin (nonPrimeCountUpto (k + 1))) :
    (nthNonPrime (k + 1) i).val =
      (nthNonPrime k ⟨i.val, by simpa [nonPrimeCountUpto, hp] using i.isLt⟩).val := by
  simp [nthNonPrime, hp]

private theorem nthNonPrime_succ_of_not_prime_lt {k : ℕ} (hnp : ¬ Nat.Prime (k + 1))
    (i : Fin (nonPrimeCountUpto (k + 1))) (hlt : i.val < nonPrimeCountUpto k) :
    (nthNonPrime (k + 1) i).val = (nthNonPrime k ⟨i.val, hlt⟩).val := by
  simp [nthNonPrime, hnp, hlt]

private theorem nthNonPrime_succ_of_not_prime_ge {k : ℕ} (hnp : ¬ Nat.Prime (k + 1))
    (i : Fin (nonPrimeCountUpto (k + 1))) (hge : ¬ (i.val < nonPrimeCountUpto k)) :
    (nthNonPrime (k + 1) i).val = k + 1 := by
  simp [nthNonPrime, hnp, hge]

@[simp]
theorem rankOfNonPrime_nthNonPrime (N : ℕ) (i : Fin (nonPrimeCountUpto N)) :
    rankOfNonPrime N (nthNonPrime N i) = i := by
  apply Fin.ext
  change nonPrimeCountUpto ((nthNonPrime N i).val - 1) = i.val
  induction N with
  | zero =>
    exfalso
    have hi := i.isLt
    simp [nonPrimeCountUpto] at hi
  | succ k ih =>
    by_cases hp : Nat.Prime (k + 1)
    · rw [nthNonPrime_succ_of_prime hp i]
      exact ih _
    · by_cases hlt : i.val < nonPrimeCountUpto k
      · rw [nthNonPrime_succ_of_not_prime_lt hp i hlt]
        exact ih ⟨i.val, hlt⟩
      · rw [nthNonPrime_succ_of_not_prime_ge hp i hlt]
        have hi := i.isLt
        simp [nonPrimeCountUpto, hp] at hi
        rw [Nat.add_sub_cancel]
        omega

theorem rankOfNonPrime_injective (N : ℕ) : Function.Injective (rankOfNonPrime N) := by
  intro x₁ x₂ heq
  have hval : nonPrimeCountUpto (x₁.val - 1) = nonPrimeCountUpto (x₂.val - 1) :=
    congrArg Fin.val heq
  apply Subtype.ext
  by_cases hlt1 : x₁.val < x₂.val
  · exfalso
    have hs1 := nonPrimeCountUpto_of_not_prime x₁.prop.1 x₁.prop.2.2
    have hm1 := nonPrimeCountUpto_mono (a := x₁.val) (b := x₂.val - 1) (by omega)
    omega
  · by_cases hlt2 : x₂.val < x₁.val
    · exfalso
      have hs2 := nonPrimeCountUpto_of_not_prime x₂.prop.1 x₂.prop.2.2
      have hm2 := nonPrimeCountUpto_mono (a := x₂.val) (b := x₁.val - 1) (by omega)
      omega
    · omega

@[simp]
theorem nthNonPrime_rankOfNonPrime (N : ℕ) (x : NonPrimeIdx N) :
    nthNonPrime N (rankOfNonPrime N x) = x :=
  rankOfNonPrime_injective N (rankOfNonPrime_nthNonPrime N (rankOfNonPrime N x))

theorem nthNonPrime_injective (N : ℕ) : Function.Injective (nthNonPrime N) := by
  intro i₁ i₂ heq
  rw [← rankOfNonPrime_nthNonPrime N i₁, ← rankOfNonPrime_nthNonPrime N i₂, heq]

/-- **Constructive `N - π(N)` Enumeration Bijection**:
`rankOfNonPrime N` is a bijection from `NonPrimeIdx N` onto `Fin (nonPrimeCountUpto N)`. -/
theorem rankOfNonPrime_bijective (N : ℕ) : Function.Bijective (rankOfNonPrime N) :=
  ⟨rankOfNonPrime_injective N, fun i => ⟨nthNonPrime N i, rankOfNonPrime_nthNonPrime N i⟩⟩

/-! ### 2. Finite Window Sums & Prime-Divisor Bounds on `ofPosNat` -/

/-- `Fintype`-free constructive sum over `Fin m` using `Finset.range m`. -/
def finAddSum {M : Type*} [AddCommMonoid M] {m : ℕ} (f : Fin m → M) : M :=
  (Finset.range m).sum fun j => if h : j < m then f ⟨j, h⟩ else 0

/-- Constructive sum of integer terms `f k` over `k ∈ [a, b)`. -/
def zWindowSum (f : ℕ → ℤ) (a b : ℕ) : ℤ :=
  (Finset.range (b - a)).sum fun j => f (a + j)

/-- Constructive sum of `PrimeVec` terms `f k` over `k ∈ [a, b)`. -/
def primeVecSum (f : ℕ → PrimeVec) (a b : ℕ) : PrimeVec :=
  (Finset.range (b - a)).sum fun j => f (a + j)

private theorem rangeAddSum_ite_eq {M : Type*} [AddCommMonoid M] {m k₀ : ℕ}
    (hk₀ : k₀ < m) (v : M) :
    (Finset.range m).sum (fun j => if j = k₀ then v else 0) = v := by
  induction m with
  | zero => omega
  | succ d ih =>
    rw [Finset.sum_range_succ]
    by_cases hkd : k₀ = d
    · subst hkd
      have hzero : (Finset.range k₀).sum (fun j => if j = k₀ then v else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hlt := Finset.mem_range.mp hj
        have hne : j ≠ k₀ := by omega
        simp [hne]
      rw [hzero, ite_eq_left rfl, zero_add]
    · have hlt : k₀ < d := by omega
      have hne : d ≠ k₀ := fun h => hkd h.symm
      rw [ih hlt, ite_eq_right hne, add_zero]

private theorem windowAddSum_ite_eq {M : Type*} [AddCommMonoid M] {a b k₀ : ℕ}
    (ha : a ≤ k₀) (hb : k₀ < b) (g : ℕ → M) :
    (Finset.range (b - a)).sum (fun j => if a + j = k₀ then g (a + j) else 0) = g k₀ := by
  have hlt : k₀ - a < b - a := by omega
  have hcongr :
      (Finset.range (b - a)).sum (fun j => if a + j = k₀ then g (a + j) else 0) =
        (Finset.range (b - a)).sum (fun j => if j = k₀ - a then g k₀ else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = k₀ - a
    · have hsum : a + j = k₀ := by omega
      rw [ite_eq_left hsum, ite_eq_left hj, hsum]
    · have hsum : a + j ≠ k₀ := by omega
      rw [ite_eq_right hsum, ite_eq_right hj]
  rw [hcongr]
  exact rangeAddSum_ite_eq hlt (g k₀)

private theorem zWindowSum_ite_eq {a b k₀ : ℕ} (ha : a ≤ k₀) (hb : k₀ < b) (g : ℕ → ℤ) :
    zWindowSum (fun k => if k = k₀ then g k else 0) a b = g k₀ :=
  windowAddSum_ite_eq ha hb g

private theorem intervalSum_ite_eq {a b k₀ : ℕ} (ha : a ≤ k₀) (hb : k₀ < b) (g : ℕ → ℚ) :
    intervalSum (fun k => if k = k₀ then g k else 0) a b = g k₀ :=
  windowAddSum_ite_eq ha hb g

private theorem finAddSum_ite_eq {M : Type*} [AddCommMonoid M] {m : ℕ}
    (i₀ : Fin m) (g : Fin m → M) :
    finAddSum (fun i => if i = i₀ then g i else 0) = g i₀ := by
  unfold finAddSum
  have hcongr :
      (Finset.range m).sum
          (fun j => if h : j < m then (if (⟨j, h⟩ : Fin m) = i₀ then g ⟨j, h⟩ else 0) else 0) =
        (Finset.range m).sum (fun j => if j = i₀.val then g i₀ else 0) := by
    apply Finset.sum_congr rfl
    intro j hj_mem
    have hj : j < m := Finset.mem_range.mp hj_mem
    rw [dite_eq_left hj]
    by_cases hji : j = i₀.val
    · have hfin : (⟨j, hj⟩ : Fin m) = i₀ := Fin.ext hji
      rw [ite_eq_left hfin, ite_eq_left hji, hfin]
    · have hfin : (⟨j, hj⟩ : Fin m) ≠ i₀ := fun heq => hji (congrArg Fin.val heq)
      rw [ite_eq_right hfin, ite_eq_right hji]
  rw [hcongr]
  exact rangeAddSum_ite_eq i₀.isLt (g i₀)

/-- Summing a prime-vanishing function `F` over `Fin (nonPrimeCountUpto N)` via `nthNonPrime N`
equals summing `F` over all `k ∈ [1, N]`. -/
private theorem finAddSum_nthNonPrime_eq {M : Type*} [AddCommMonoid M] (N : ℕ) (F : ℕ → M)
    (hPrime : ∀ p : ℕ, Nat.Prime p → F p = 0) :
    finAddSum (fun i => F (nthNonPrime N i).val) =
      (Finset.range N).sum (fun j => F (1 + j)) := by
  induction N with
  | zero =>
    simp [finAddSum, nonPrimeCountUpto]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    by_cases hp : Nat.Prime (k + 1)
    · rw [Nat.add_comm 1 k, hPrime (k + 1) hp, add_zero]
      let g : ℕ → M := fun j =>
        if h : j < nonPrimeCountUpto (k + 1) then
          F (nthNonPrime (k + 1) ⟨j, h⟩).val
        else 0
      change (Finset.range (nonPrimeCountUpto (k + 1))).sum g =
        (Finset.range (nonPrimeCountUpto k)).sum fun j =>
          if h : j < nonPrimeCountUpto k then F (nthNonPrime k ⟨j, h⟩).val else 0
      have hm : nonPrimeCountUpto (k + 1) = nonPrimeCountUpto k := by
        simp [nonPrimeCountUpto, hp]
      rw [hm]
      apply Finset.sum_congr rfl
      intro j hj
      have hj0 : j < nonPrimeCountUpto k := Finset.mem_range.mp hj
      have hj1 : j < nonPrimeCountUpto (k + 1) := by omega
      dsimp [g]
      rw [dite_eq_left hj1, dite_eq_left hj0, nthNonPrime_succ_of_prime hp ⟨j, hj1⟩]
    · let g : ℕ → M := fun j =>
        if h : j < nonPrimeCountUpto (k + 1) then
          F (nthNonPrime (k + 1) ⟨j, h⟩).val
        else 0
      change (Finset.range (nonPrimeCountUpto (k + 1))).sum g =
        ((Finset.range (nonPrimeCountUpto k)).sum fun j =>
          if h : j < nonPrimeCountUpto k then F (nthNonPrime k ⟨j, h⟩).val else 0) +
        F (1 + k)
      have hm : nonPrimeCountUpto (k + 1) = nonPrimeCountUpto k + 1 := by
        simp [nonPrimeCountUpto, hp]
      rw [hm, Finset.sum_range_succ]
      have hhead :
          (Finset.range (nonPrimeCountUpto k)).sum g =
            (Finset.range (nonPrimeCountUpto k)).sum fun j =>
              if h : j < nonPrimeCountUpto k then F (nthNonPrime k ⟨j, h⟩).val else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj0 : j < nonPrimeCountUpto k := Finset.mem_range.mp hj
        have hj1 : j < nonPrimeCountUpto (k + 1) := by omega
        dsimp [g]
        rw [dite_eq_left hj1, dite_eq_left hj0, nthNonPrime_succ_of_not_prime_lt hp ⟨j, hj1⟩ hj0]
      have hlast : g (nonPrimeCountUpto k) = F (1 + k) := by
        have htop : nonPrimeCountUpto k < nonPrimeCountUpto (k + 1) := by omega
        have hirr : ¬ (nonPrimeCountUpto k < nonPrimeCountUpto k) := Nat.lt_irrefl _
        dsimp [g]
        rw [dite_eq_left htop, nthNonPrime_succ_of_not_prime_ge hp ⟨nonPrimeCountUpto k, htop⟩ hirr,
            Nat.add_comm 1 k]
      exact congrArg₂ (· + ·) hhead hlast

private theorem primeVecSum_apply (f : ℕ → PrimeVec) (a b : ℕ) (q : Primes) :
    primeVecSum f a b q = zWindowSum (fun k => f k q) a b := by
  unfold primeVecSum zWindowSum
  generalize b - a = m
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, PrimeVec.add_apply, ih]

private theorem nsmul_apply' (n : ℕ) (v : PrimeVec) (p : Primes) :
    (n • v) p = (n : ℤ) * v p := by
  induction n with
  | zero => rw [zero_nsmul]; simp
  | succ k ih =>
    rw [succ_nsmul, PrimeVec.add_apply, ih]
    push_cast
    ring

private theorem zsmul_apply' (z : ℤ) (v : PrimeVec) (p : Primes) :
    (z • v) p = z * v p := by
  cases z with
  | ofNat n =>
    change (n • v) p = (n : ℤ) * v p
    exact nsmul_apply' n v p
  | negSucc n =>
    rw [PrimeVec.negSucc_zsmul, PrimeVec.neg_apply, nsmul_apply', Int.negSucc_eq]
    push_cast
    ring

private theorem cast_zWindowSum (f : ℕ → ℤ) (a b : ℕ) :
    (zWindowSum f a b : ℚ) = intervalSum (fun k => (f k : ℚ)) a b := by
  unfold zWindowSum intervalSum
  generalize b - a = m
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Int.cast_add, ih]

private theorem zWindowSum_congr_loc {a b : ℕ} {f g : ℕ → ℤ}
    (h : ∀ k, a ≤ k → k < b → f k = g k) :
    zWindowSum f a b = zWindowSum g a b := by
  unfold zWindowSum
  apply Finset.sum_congr rfl
  intro j hj
  have hlt := Finset.mem_range.mp hj
  exact h (a + j) (by omega) (by omega)

private theorem intervalSum_congr_loc {a b : ℕ} {f g : ℕ → ℚ}
    (h : ∀ k, a ≤ k → k < b → f k = g k) :
    intervalSum f a b = intervalSum g a b := by
  unfold intervalSum
  apply Finset.sum_congr rfl
  intro j hj
  have hlt := Finset.mem_range.mp hj
  exact h (a + j) (by omega) (by omega)

private theorem zWindowSum_eq_zero_loc {a b : ℕ} {f : ℕ → ℤ}
    (h : ∀ k, a ≤ k → k < b → f k = 0) : zWindowSum f a b = 0 := by
  unfold zWindowSum
  apply Finset.sum_eq_zero
  intro j hj
  have hlt := Finset.mem_range.mp hj
  exact h (a + j) (by omega) (by omega)

private theorem intervalSum_eq_zero_loc {a b : ℕ} {f : ℕ → ℚ}
    (h : ∀ k, a ≤ k → k < b → f k = 0) : intervalSum f a b = 0 := by
  unfold intervalSum
  apply Finset.sum_eq_zero
  intro j hj
  have hlt := Finset.mem_range.mp hj
  exact h (a + j) (by omega) (by omega)

private theorem zWindowSum_ite_pair {a b c d x₀ w₀ : ℕ}
    (hx1 : a ≤ x₀) (hx2 : x₀ < b) (hw1 : c ≤ w₀) (hw2 : w₀ < d) (F : ℕ → ℕ → ℤ) :
    zWindowSum
        (fun x => zWindowSum (fun w => if x = x₀ ∧ w = w₀ then F x w else 0) c d) a b =
      F x₀ w₀ := by
  have hinner :
      zWindowSum
          (fun x => zWindowSum (fun w => if x = x₀ ∧ w = w₀ then F x w else 0) c d) a b =
        zWindowSum (fun x => if x = x₀ then F x w₀ else 0) a b := by
    apply zWindowSum_congr_loc
    intro x _ _
    by_cases hxx : x = x₀
    · subst hxx
      rw [ite_eq_left rfl]
      have h1 :
          zWindowSum (fun w => if x = x ∧ w = w₀ then F x w else 0) c d =
            zWindowSum (fun w => if w = w₀ then F x w else 0) c d := by
        apply zWindowSum_congr_loc
        intro w _ _; simp
      rw [h1]
      exact zWindowSum_ite_eq hw1 hw2 (fun w => F x w)
    · rw [ite_eq_right hxx]
      apply zWindowSum_eq_zero_loc
      intro w _ _; simp [hxx]
  rw [hinner]
  exact zWindowSum_ite_eq hx1 hx2 (fun x => F x w₀)

/-- Every prime factor appearing in `ofPosNat n` satisfies `p.val ≤ n`. -/
theorem prime_le_of_ofPosNat_ne_zero {n : ℕ} {p : Primes}
    (h : ofPosNat n p ≠ 0) : p.val ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : 2 ≤ n
    · have hmf : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
      have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hlt : n / n.minFac < n := Nat.div_lt_self (by omega) hmf.one_lt
      rw [ofPosNat_step h2, PrimeVec.add_apply, PrimeVec.single_apply] at h
      split at h
      · next heq =>
        have hp_eq : p.val = n.minFac := congrArg Subtype.val heq
        rw [hp_eq]
        exact Nat.le_of_dvd (by omega) hdvd
      · next _ =>
        have hsub : ofPosNat (n / n.minFac) p ≠ 0 := by omega
        exact le_trans (ih (n / n.minFac) hlt hsub) (Nat.div_le_self n n.minFac)
    · rw [ofPosNat_eq_zero_of_le_one (by omega), PrimeVec.zero_apply] at h
      exact absurd rfl h

private theorem sum_prime_indicator_ofPosNat {n N : ℕ} (hnN : n ≤ N) (q : Primes) :
    zWindowSum
        (fun k => (if hp : Nat.Prime k then ofPosNat n ⟨k, hp⟩ else 0) * ofPosNat k q)
        1 (N + 1) =
      ofPosNat n q := by
  by_cases hqN : q.val ≤ N
  · have hq1 : 1 ≤ q.val := q.prop.pos
    have hq_lt : q.val < N + 1 := by omega
    have hcongr :
        zWindowSum
            (fun k => (if hp : Nat.Prime k then ofPosNat n ⟨k, hp⟩ else 0) * ofPosNat k q)
            1 (N + 1) =
          zWindowSum (fun k => if k = q.val then ofPosNat n q else 0) 1 (N + 1) := by
      apply zWindowSum_congr_loc
      intro k _ _
      by_cases hkq : k = q.val
      · subst hkq
        rw [dite_eq_left q.prop, ite_eq_left rfl]
        have hsub : (⟨q.val, q.prop⟩ : Primes) = q := Subtype.ext rfl
        rw [hsub, ofPosNat_prime q, PrimeVec.single_eq_same, mul_one]
      · rw [ite_eq_right hkq]
        by_cases hp : Nat.Prime k
        · rw [dite_eq_left hp, ofPosNat_prime ⟨k, hp⟩, PrimeVec.single_apply]
          have hqp : q ≠ ⟨k, hp⟩ := fun heq => hkq (congrArg Subtype.val heq).symm
          rw [ite_eq_right hqp, mul_zero]
        · rw [dite_eq_right hp, zero_mul]
    rw [hcongr]
    exact zWindowSum_ite_eq hq1 hq_lt (fun _ => ofPosNat n q)
  · have hn_q0 : ofPosNat n q = 0 := by
      by_cases h0 : ofPosNat n q = 0
      · exact h0
      · exfalso
        have hle := prime_le_of_ofPosNat_ne_zero h0
        omega
    rw [hn_q0]
    apply zWindowSum_eq_zero_loc
    intro k _ hk_lt
    by_cases hp : Nat.Prime k
    · rw [dite_eq_left hp, ofPosNat_prime ⟨k, hp⟩, PrimeVec.single_apply]
      have hqp : q ≠ ⟨k, hp⟩ := by
        intro heq
        have hkv : q.val = k := congrArg Subtype.val heq
        omega
      rw [ite_eq_right hqp, mul_zero]
    · rw [dite_eq_right hp, zero_mul]

/-! ### 3. Multiplicative Relation Kernel & Exact `N - π(N)` Coordinate Isomorphisms -/

/-- Support confinement of an integer sequence `c : ℕ → ℤ` to `[1, N]`. -/
def SupportedOnPosWindowInt (N : ℕ) (c : ℕ → ℤ) : Prop :=
  ∀ k : ℕ, (k = 0 ∨ N < k) → c k = 0

/-- Support confinement of a rational sequence `c : ℕ → ℚ` to `[1, N]`. -/
def SupportedOnPosWindow (N : ℕ) (c : ℕ → ℚ) : Prop :=
  ∀ k : ℕ, (k = 0 ∨ N < k) → c k = 0

/-- **Integer Multiplicative Relation Kernel (`InIntLogKernel N`)**:
Integer weight vectors `c` on `[1, N]` whose formal multiplicative product `∏_{k=1}^N k^{c_k} = 1`
in `PrimeVec` (`∑_{k=1}^N c_k • ofPosNat k = 0`). -/
def InIntLogKernel (N : ℕ) (c : ℕ → ℤ) : Prop :=
  SupportedOnPosWindowInt N c ∧
    primeVecSum (fun k => c k • ofPosNat k) 1 (N + 1) = 0

/-- **Rational Multiplicative Relation Kernel (`InRatLogKernel N`)**:
Rational weight vectors `c` on `[1, N]` annihilating all prime valuations `v_q(k)`. -/
def InRatLogKernel (N : ℕ) (c : ℕ → ℚ) : Prop :=
  SupportedOnPosWindow N c ∧
    ∀ q : Primes, intervalSum (fun k => c k * (ofPosNat k q : ℚ)) 1 (N + 1) = 0

/-- Exact consistency between integer `PrimeVec` kernel and rational valuation kernel. -/
theorem inIntLogKernel_iff_rat (N : ℕ) (c : ℕ → ℤ) :
    InIntLogKernel N c ↔ InRatLogKernel N (fun k => (c k : ℚ)) := by
  constructor
  · rintro ⟨hsupp, hsum⟩
    refine ⟨fun k hk => by dsimp only; rw [hsupp k hk, Int.cast_zero], fun q => ?_⟩
    have hq : primeVecSum (fun k => c k • ofPosNat k) 1 (N + 1) q = 0 := by
      rw [hsum]; rfl
    rw [primeVecSum_apply] at hq
    have hcast := congrArg (Int.cast (R := ℚ)) hq
    rw [cast_zWindowSum, Int.cast_zero] at hcast
    rw [← hcast]
    apply intervalSum_congr_loc
    intro k _ _
    rw [zsmul_apply', Int.cast_mul]
  · rintro ⟨hsupp, hval⟩
    refine ⟨fun k hk => Int.cast_injective (α := ℚ) ((hsupp k hk).trans Int.cast_zero.symm), ?_⟩
    ext q
    rw [primeVecSum_apply, PrimeVec.zero_apply]
    apply Int.cast_injective (α := ℚ)
    rw [cast_zWindowSum, Int.cast_zero, ← hval q]
    apply intervalSum_congr_loc
    intro k _ _
    rw [zsmul_apply', Int.cast_mul]

/-- Canonical prime-stripping basis vector `r_n(k) = δ_{k, n} - 1_{k prime} v_k(n)` (`0` at `n=0`).
Vanishes identically when `n` is prime, and forms a Kronecker delta basis on `NonPrimeIdx N`. -/
def primeStripVec (n k : ℕ) : ℤ :=
  if n = 0 then 0
  else (if k = n then 1 else 0) - (if hp : Nat.Prime k then ofPosNat n ⟨k, hp⟩ else 0)

@[simp]
theorem primeStripVec_zero (k : ℕ) : primeStripVec 0 k = 0 := rfl

theorem primeStripVec_of_prime {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    primeStripVec p k = 0 := by
  have hp0 : p ≠ 0 := Nat.ne_of_gt hp.pos
  unfold primeStripVec
  rw [ite_eq_right hp0]
  by_cases hkp : k = p
  · subst hkp
    rw [ite_eq_left rfl, dite_eq_left hp, ofPosNat_prime ⟨k, hp⟩, PrimeVec.single_eq_same, sub_self]
  · rw [ite_eq_right hkp]
    by_cases hk : Nat.Prime k
    · rw [dite_eq_left hk]
      have hp_eq : p = (⟨p, hp⟩ : Primes).val := rfl
      rw [hp_eq, ofPosNat_prime ⟨p, hp⟩, PrimeVec.single_apply]
      have hne : (⟨k, hk⟩ : Primes) ≠ ⟨p, hp⟩ := fun heq => hkp (congrArg Subtype.val heq)
      rw [ite_eq_right hne, sub_zero]
    · rw [dite_eq_right hk, sub_zero]

/-- Kronecker delta diagonality of `primeStripVec` on non-prime target indices. -/
theorem primeStripVec_nonPrime_apply {n m : ℕ} (hn : 1 ≤ n) (hnp : ¬ Nat.Prime m) :
    primeStripVec n m = if m = n then 1 else 0 := by
  have hn0 : n ≠ 0 := by omega
  unfold primeStripVec
  rw [ite_eq_right hn0, dite_eq_right hnp, sub_zero]

theorem primeStripVec_supported {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    SupportedOnPosWindowInt N (primeStripVec n) := by
  intro k hk
  have hn0 : n ≠ 0 := by omega
  unfold primeStripVec
  rw [ite_eq_right hn0]
  rcases hk with rfl | hgt
  · have h0n : 0 ≠ n := by omega
    have hnp0 : ¬ Nat.Prime 0 := by decide
    rw [ite_eq_right h0n, dite_eq_right hnp0, sub_zero]
  · have hkn : k ≠ n := by omega
    rw [ite_eq_right hkn]
    by_cases hp : Nat.Prime k
    · rw [dite_eq_left hp]
      have hv0 : ofPosNat n ⟨k, hp⟩ = 0 := by
        by_cases h0 : ofPosNat n ⟨k, hp⟩ = 0
        · exact h0
        · exfalso
          have hle := prime_le_of_ofPosNat_ne_zero h0
          change k ≤ n at hle
          omega
      rw [hv0, sub_zero]
    · rw [dite_eq_right hp, sub_zero]

/-- Every `primeStripVec n` (`1 ≤ n ≤ N`) lies in `InIntLogKernel N`. -/
theorem primeStripVec_inIntLogKernel {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    InIntLogKernel N (primeStripVec n) := by
  refine ⟨primeStripVec_supported hn1 hnN, ?_⟩
  ext q
  rw [primeVecSum_apply, PrimeVec.zero_apply]
  have hn0 : n ≠ 0 := by omega
  have hsplit :
      zWindowSum (fun k => (primeStripVec n k • ofPosNat k) q) 1 (N + 1) =
        zWindowSum (fun k => if k = n then ofPosNat k q else 0) 1 (N + 1) -
          zWindowSum
            (fun k => (if hp : Nat.Prime k then ofPosNat n ⟨k, hp⟩ else 0) * ofPosNat k q)
            1 (N + 1) := by
    unfold zWindowSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    rw [zsmul_apply']
    unfold primeStripVec
    rw [ite_eq_right hn0]
    by_cases hkn : 1 + j = n
    · simp only [hkn, ↓reduceIte]; ring
    · simp only [hkn, ↓reduceIte]; ring
  rw [hsplit, zWindowSum_ite_eq hn1 (by omega : n < N + 1) (fun k => ofPosNat k q),
      sum_prime_indicator_ofPosNat hnN q, sub_self]

theorem primeStripVec_inRatLogKernel {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    InRatLogKernel N (fun k => (primeStripVec n k : ℚ)) :=
  (inIntLogKernel_iff_rat N (primeStripVec n)).mp (primeStripVec_inIntLogKernel hn1 hnN)

/-- Read out the `N - π(N)` non-prime integer coordinates of `c`. -/
def toNonPrimeCoordsInt (N : ℕ) (c : ℕ → ℤ) : Fin (nonPrimeCountUpto N) → ℤ :=
  fun i => c (nthNonPrime N i).val

/-- Reconstruct an integer kernel vector on `[1, N]` from its `N - π(N)` non-prime coordinates. -/
def ofNonPrimeCoordsInt (N : ℕ) (α : Fin (nonPrimeCountUpto N) → ℤ) (k : ℕ) : ℤ :=
  finAddSum fun i => α i * primeStripVec (nthNonPrime N i).val k

/-- Read out the `N - π(N)` non-prime rational coordinates of `c`. -/
def toNonPrimeCoords (N : ℕ) (c : ℕ → ℚ) : Fin (nonPrimeCountUpto N) → ℚ :=
  fun i => c (nthNonPrime N i).val

/-- Reconstruct a rational kernel vector on `[1, N]` from its `N - π(N)` non-prime coordinates. -/
def ofNonPrimeCoords (N : ℕ) (α : Fin (nonPrimeCountUpto N) → ℚ) (k : ℕ) : ℚ :=
  finAddSum fun i => α i * (primeStripVec (nthNonPrime N i).val k : ℚ)

theorem ofNonPrimeCoordsInt_inKernel (N : ℕ) (α : Fin (nonPrimeCountUpto N) → ℤ) :
    InIntLogKernel N (ofNonPrimeCoordsInt N α) := by
  refine ⟨fun k hk => ?_, ?_⟩
  · unfold ofNonPrimeCoordsInt finAddSum
    apply Finset.sum_eq_zero
    intro j hj
    have hlt : j < nonPrimeCountUpto N := Finset.mem_range.mp hj
    rw [dite_eq_left hlt]
    dsimp only
    have hx := (nthNonPrime N ⟨j, hlt⟩).prop
    rw [primeStripVec_supported hx.1 hx.2.1 k hk, mul_zero]
  · ext q
    rw [primeVecSum_apply, PrimeVec.zero_apply]
    unfold zWindowSum ofNonPrimeCoordsInt finAddSum
    have hsub : N + 1 - 1 = N := by omega
    rw [hsub]
    have hpush :
        (Finset.range N).sum
            (fun r =>
              (((Finset.range (nonPrimeCountUpto N)).sum fun j =>
                if h : j < nonPrimeCountUpto N then
                  α ⟨j, h⟩ * primeStripVec (nthNonPrime N ⟨j, h⟩).val (1 + r)
                else 0) • ofPosNat (1 + r)) q) =
          (Finset.range N).sum
            (fun r =>
              (Finset.range (nonPrimeCountUpto N)).sum fun j =>
                if h : j < nonPrimeCountUpto N then
                  α ⟨j, h⟩ * (primeStripVec (nthNonPrime N ⟨j, h⟩).val (1 + r) * ofPosNat (1 + r) q)
                else 0) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [zsmul_apply', mul_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      split <;> ring
    rw [hpush, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j hj
    have hlt : j < nonPrimeCountUpto N := Finset.mem_range.mp hj
    let x := nthNonPrime N ⟨j, hlt⟩
    have hpull :
        (Finset.range N).sum
            (fun r =>
              if h : j < nonPrimeCountUpto N then
                α ⟨j, h⟩ * (primeStripVec (nthNonPrime N ⟨j, h⟩).val (1 + r) * ofPosNat (1 + r) q)
              else 0) =
          α ⟨j, hlt⟩ *
            zWindowSum (fun k => (primeStripVec x.val k • ofPosNat k) q) 1 (N + 1) := by
      unfold zWindowSum
      rw [hsub, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [dite_eq_left hlt]
      dsimp only
      rw [zsmul_apply']
    rw [hpull, ← primeVecSum_apply, (primeStripVec_inIntLogKernel x.prop.1 x.prop.2.1).2,
        PrimeVec.zero_apply, mul_zero]

@[simp]
theorem toNonPrimeCoordsInt_ofNonPrimeCoordsInt (N : ℕ)
    (α : Fin (nonPrimeCountUpto N) → ℤ) :
    toNonPrimeCoordsInt N (ofNonPrimeCoordsInt N α) = α := by
  funext i₀
  unfold toNonPrimeCoordsInt ofNonPrimeCoordsInt
  have hcongr :
      finAddSum
          (fun i => α i * primeStripVec (nthNonPrime N i).val (nthNonPrime N i₀).val) =
        finAddSum (fun i => if i = i₀ then α i else 0) := by
    unfold finAddSum
    apply Finset.sum_congr rfl
    intro j hj
    have hlt : j < nonPrimeCountUpto N := Finset.mem_range.mp hj
    rw [dite_eq_left hlt, dite_eq_left hlt]
    dsimp only
    set i : Fin (nonPrimeCountUpto N) := ⟨j, hlt⟩
    rw [primeStripVec_nonPrime_apply (nthNonPrime N i).prop.1 (nthNonPrime N i₀).prop.2.2]
    by_cases hii : i = i₀
    · have hval : (nthNonPrime N i₀).val = (nthNonPrime N i).val := by rw [hii]
      rw [ite_eq_left hval, ite_eq_left hii, mul_one]
    · have hval : (nthNonPrime N i₀).val ≠ (nthNonPrime N i).val := fun hv =>
        hii (nthNonPrime_injective N (Subtype.ext hv.symm))
      rw [ite_eq_right hval, ite_eq_right hii, mul_zero]
  rw [hcongr]
  exact finAddSum_ite_eq i₀ α

theorem ofNonPrimeCoordsInt_toNonPrimeCoordsInt {N : ℕ} {c : ℕ → ℤ}
    (hc : InIntLogKernel N c) :
    ofNonPrimeCoordsInt N (toNonPrimeCoordsInt N c) = c := by
  funext k
  unfold ofNonPrimeCoordsInt toNonPrimeCoordsInt
  have hfull :
      finAddSum (fun i => c (nthNonPrime N i).val * primeStripVec (nthNonPrime N i).val k) =
        zWindowSum (fun n => c n * primeStripVec n k) 1 (N + 1) := by
    rw [finAddSum_nthNonPrime_eq N (fun n => c n * primeStripVec n k) fun p hp => by
      rw [primeStripVec_of_prime hp k, mul_zero]]
    unfold zWindowSum
    have hsub : N + 1 - 1 = N := by omega
    rw [hsub]
  rw [hfull]
  by_cases hwin : 1 ≤ k ∧ k ≤ N
  · have hsplit :
        zWindowSum (fun n => c n * primeStripVec n k) 1 (N + 1) =
          zWindowSum (fun n => if k = n then c n else 0) 1 (N + 1) -
            zWindowSum
              (fun n => c n * (if hp : Nat.Prime k then ofPosNat n ⟨k, hp⟩ else 0))
              1 (N + 1) := by
      unfold zWindowSum
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only
      have hn0 : 1 + j ≠ 0 := by omega
      unfold primeStripVec
      rw [ite_eq_right hn0]
      by_cases hkn : k = 1 + j
      · simp only [hkn, ↓reduceIte]; ring
      · simp only [hkn, ↓reduceIte]; ring
    have hfirst : zWindowSum (fun n => if k = n then c n else 0) 1 (N + 1) = c k := by
      have hsym :
          zWindowSum (fun n => if k = n then c n else 0) 1 (N + 1) =
            zWindowSum (fun n => if n = k then c n else 0) 1 (N + 1) := by
        apply zWindowSum_congr_loc
        intro n _ _
        by_cases hnk : n = k
        · subst hnk; simp
        · have hkn : k ≠ n := fun h => hnk h.symm
          simp [hnk, hkn]
      rw [hsym]
      exact zWindowSum_ite_eq hwin.1 (by omega : k < N + 1) c
    have hsecond :
        zWindowSum
            (fun n => c n * (if hp : Nat.Prime k then ofPosNat n ⟨k, hp⟩ else 0))
            1 (N + 1) = 0 := by
      by_cases hp : Nat.Prime k
      · have hk_ker : primeVecSum (fun n => c n • ofPosNat n) 1 (N + 1) ⟨k, hp⟩ = 0 := by
          rw [hc.2]; rfl
        rw [primeVecSum_apply] at hk_ker
        rw [← hk_ker]
        apply zWindowSum_congr_loc
        intro n _ _
        rw [dite_eq_left hp, zsmul_apply']
      · apply zWindowSum_eq_zero_loc
        intro n _ _
        rw [dite_eq_right hp, mul_zero]
    rw [hsplit, hfirst, hsecond, sub_zero]
  · have hout : k = 0 ∨ N < k := by omega
    rw [hc.1 k hout]
    apply zWindowSum_eq_zero_loc
    intro n hn1 hn2
    rw [primeStripVec_supported hn1 (by omega) k hout, mul_zero]

theorem ofNonPrimeCoords_inKernel (N : ℕ) (α : Fin (nonPrimeCountUpto N) → ℚ) :
    InRatLogKernel N (ofNonPrimeCoords N α) := by
  refine ⟨fun k hk => ?_, fun q => ?_⟩
  · unfold ofNonPrimeCoords finAddSum
    apply Finset.sum_eq_zero
    intro j hj
    have hlt : j < nonPrimeCountUpto N := Finset.mem_range.mp hj
    rw [dite_eq_left hlt]
    dsimp only
    have hx := (nthNonPrime N ⟨j, hlt⟩).prop
    rw [primeStripVec_supported hx.1 hx.2.1 k hk, Int.cast_zero, mul_zero]
  · unfold intervalSum ofNonPrimeCoords finAddSum
    have hsub : N + 1 - 1 = N := by omega
    rw [hsub]
    have hpush :
        (Finset.range N).sum
            (fun r =>
              ((Finset.range (nonPrimeCountUpto N)).sum fun j =>
                if h : j < nonPrimeCountUpto N then
                  α ⟨j, h⟩ * (primeStripVec (nthNonPrime N ⟨j, h⟩).val (1 + r) : ℚ)
                else 0) * (ofPosNat (1 + r) q : ℚ)) =
          (Finset.range N).sum
            (fun r =>
              (Finset.range (nonPrimeCountUpto N)).sum fun j =>
                if h : j < nonPrimeCountUpto N then
                  α ⟨j, h⟩ *
                    ((primeStripVec (nthNonPrime N ⟨j, h⟩).val (1 + r) : ℚ) *
                      (ofPosNat (1 + r) q : ℚ))
                else 0) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [mul_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      split <;> ring
    rw [hpush, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j hj
    have hlt : j < nonPrimeCountUpto N := Finset.mem_range.mp hj
    let x := nthNonPrime N ⟨j, hlt⟩
    have hpull :
        (Finset.range N).sum
            (fun r =>
              if h : j < nonPrimeCountUpto N then
                α ⟨j, h⟩ *
                  ((primeStripVec (nthNonPrime N ⟨j, h⟩).val (1 + r) : ℚ) *
                    (ofPosNat (1 + r) q : ℚ))
              else 0) =
          α ⟨j, hlt⟩ *
            intervalSum (fun k => (primeStripVec x.val k : ℚ) * (ofPosNat k q : ℚ)) 1 (N + 1) := by
      unfold intervalSum
      rw [hsub, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [dite_eq_left hlt]
    rw [hpull, (primeStripVec_inRatLogKernel x.prop.1 x.prop.2.1).2 q, mul_zero]

@[simp]
theorem toNonPrimeCoords_ofNonPrimeCoords (N : ℕ)
    (α : Fin (nonPrimeCountUpto N) → ℚ) :
    toNonPrimeCoords N (ofNonPrimeCoords N α) = α := by
  funext i₀
  unfold toNonPrimeCoords ofNonPrimeCoords
  have hcongr :
      finAddSum
          (fun i =>
            α i * (primeStripVec (nthNonPrime N i).val (nthNonPrime N i₀).val : ℚ)) =
        finAddSum (fun i => if i = i₀ then α i else 0) := by
    unfold finAddSum
    apply Finset.sum_congr rfl
    intro j hj
    have hlt : j < nonPrimeCountUpto N := Finset.mem_range.mp hj
    rw [dite_eq_left hlt, dite_eq_left hlt]
    dsimp only
    set i : Fin (nonPrimeCountUpto N) := ⟨j, hlt⟩
    rw [primeStripVec_nonPrime_apply (nthNonPrime N i).prop.1 (nthNonPrime N i₀).prop.2.2]
    by_cases hii : i = i₀
    · have hval : (nthNonPrime N i₀).val = (nthNonPrime N i).val := by rw [hii]
      rw [ite_eq_left hval, ite_eq_left hii, Int.cast_one, mul_one]
    · have hval : (nthNonPrime N i₀).val ≠ (nthNonPrime N i).val := fun hv =>
        hii (nthNonPrime_injective N (Subtype.ext hv.symm))
      rw [ite_eq_right hval, ite_eq_right hii, Int.cast_zero, mul_zero]
  rw [hcongr]
  exact finAddSum_ite_eq i₀ α

theorem ofNonPrimeCoords_toNonPrimeCoords {N : ℕ} {c : ℕ → ℚ}
    (hc : InRatLogKernel N c) :
    ofNonPrimeCoords N (toNonPrimeCoords N c) = c := by
  funext k
  unfold ofNonPrimeCoords toNonPrimeCoords
  have hfull :
      finAddSum
          (fun i => c (nthNonPrime N i).val * (primeStripVec (nthNonPrime N i).val k : ℚ)) =
        intervalSum (fun n => c n * (primeStripVec n k : ℚ)) 1 (N + 1) := by
    rw [finAddSum_nthNonPrime_eq N (fun n => c n * (primeStripVec n k : ℚ)) fun p hp => by
      rw [primeStripVec_of_prime hp k, Int.cast_zero, mul_zero]]
    unfold intervalSum
    have hsub : N + 1 - 1 = N := by omega
    rw [hsub]
  rw [hfull]
  by_cases hwin : 1 ≤ k ∧ k ≤ N
  · have hsplit :
        intervalSum (fun n => c n * (primeStripVec n k : ℚ)) 1 (N + 1) =
          intervalSum (fun n => if k = n then c n else 0) 1 (N + 1) -
            intervalSum
              (fun n => c n * ((if hp : Nat.Prime k then ofPosNat n ⟨k, hp⟩ else 0 : ℤ) : ℚ))
              1 (N + 1) := by
      unfold intervalSum
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only
      have hn0 : 1 + j ≠ 0 := by omega
      unfold primeStripVec
      rw [ite_eq_right hn0, Int.cast_sub]
      by_cases hkn : k = 1 + j
      · simp only [hkn, ↓reduceIte, Int.cast_one]; ring
      · simp only [hkn, ↓reduceIte, Int.cast_zero]; ring
    have hfirst : intervalSum (fun n => if k = n then c n else 0) 1 (N + 1) = c k := by
      have hsym :
          intervalSum (fun n => if k = n then c n else 0) 1 (N + 1) =
            intervalSum (fun n => if n = k then c n else 0) 1 (N + 1) := by
        apply intervalSum_congr_loc
        intro n _ _
        by_cases hnk : n = k
        · subst hnk; simp
        · have hkn : k ≠ n := fun h => hnk h.symm
          simp [hnk, hkn]
      rw [hsym]
      exact intervalSum_ite_eq hwin.1 (by omega : k < N + 1) c
    have hsecond :
        intervalSum
            (fun n => c n * ((if hp : Nat.Prime k then ofPosNat n ⟨k, hp⟩ else 0 : ℤ) : ℚ))
            1 (N + 1) = 0 := by
      by_cases hp : Nat.Prime k
      · rw [← hc.2 ⟨k, hp⟩]
        apply intervalSum_congr_loc
        intro n _ _
        rw [dite_eq_left hp]
      · apply intervalSum_eq_zero_loc
        intro n _ _
        rw [dite_eq_right hp, Int.cast_zero, mul_zero]
    rw [hsplit, hfirst, hsecond, sub_zero]
  · have hout : k = 0 ∨ N < k := by omega
    rw [hc.1 k hout]
    apply intervalSum_eq_zero_loc
    intro n hn1 hn2
    rw [primeStripVec_supported hn1 (by omega) k hout, Int.cast_zero, mul_zero]

/-- Subtype of integer vectors in `InIntLogKernel N`. -/
abbrev IntLogKernel (N : ℕ) : Type := { c : ℕ → ℤ // InIntLogKernel N c }

/-- Subtype of rational vectors in `InRatLogKernel N`. -/
abbrev RatLogKernel (N : ℕ) : Type := { c : ℕ → ℚ // InRatLogKernel N c }

/-- Explicit coordinate projection `IntLogKernel N → (Fin (N - π(N)) → ℤ)`. -/
def intLogKernelToCoords (N : ℕ) (c : IntLogKernel N) : Fin (nonPrimeCountUpto N) → ℤ :=
  toNonPrimeCoordsInt N c.val

/-- Explicit inverse `Fin (N - π(N)) → ℤ` into `IntLogKernel N`. -/
def coordsToIntLogKernel (N : ℕ) (α : Fin (nonPrimeCountUpto N) → ℤ) : IntLogKernel N :=
  ⟨ofNonPrimeCoordsInt N α, ofNonPrimeCoordsInt_inKernel N α⟩

/-- Explicit coordinate projection `RatLogKernel N → (Fin (N - π(N)) → ℚ)`. -/
def ratLogKernelToCoords (N : ℕ) (c : RatLogKernel N) : Fin (nonPrimeCountUpto N) → ℚ :=
  toNonPrimeCoords N c.val

/-- Explicit inverse `Fin (N - π(N)) → ℚ` into `RatLogKernel N`. -/
def coordsToRatLogKernel (N : ℕ) (α : Fin (nonPrimeCountUpto N) → ℚ) : RatLogKernel N :=
  ⟨ofNonPrimeCoords N α, ofNonPrimeCoords_inKernel N α⟩

/-- **Exact `N - π(N)` Integer Lattice Isomorphism Theorem**:
`IntLogKernel N` is in explicit additive bijection with `Fin (nonPrimeCountUpto N) → ℤ`. -/
theorem intLogKernelToCoords_bijective (N : ℕ) :
    Function.Bijective (intLogKernelToCoords N) ∧
      ∀ c₁ c₂ : IntLogKernel N,
        intLogKernelToCoords N ⟨fun k => c₁.val k + c₂.val k, by
          refine ⟨fun k hk => by dsimp only; rw [c₁.prop.1 k hk, c₂.prop.1 k hk, add_zero], ?_⟩
          ext q
          rw [primeVecSum_apply, PrimeVec.zero_apply]
          have h1 : primeVecSum (fun k => c₁.val k • ofPosNat k) 1 (N + 1) q = 0 := by
            rw [c₁.prop.2]; rfl
          have h2 : primeVecSum (fun k => c₂.val k • ofPosNat k) 1 (N + 1) q = 0 := by
            rw [c₂.prop.2]; rfl
          rw [primeVecSum_apply] at h1 h2
          unfold zWindowSum at h1 h2 ⊢
          have hdist :
              (Finset.range (N + 1 - 1)).sum
                  (fun j => ((c₁.val (1 + j) + c₂.val (1 + j)) • ofPosNat (1 + j)) q) =
                (Finset.range (N + 1 - 1)).sum (fun j => (c₁.val (1 + j) • ofPosNat (1 + j)) q) +
                  (Finset.range (N + 1 - 1)).sum
                    (fun j => (c₂.val (1 + j) • ofPosNat (1 + j)) q) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro j _
            simp only [zsmul_apply']
            ring
          rw [hdist, h1, h2, add_zero]⟩ =
          intLogKernelToCoords N c₁ + intLogKernelToCoords N c₂ := by
  refine ⟨⟨fun c₁ c₂ h => Subtype.ext ?_, fun α => ⟨coordsToIntLogKernel N α, ?_⟩⟩,
    fun _ _ => rfl⟩
  · rw [← ofNonPrimeCoordsInt_toNonPrimeCoordsInt c₁.prop,
        ← ofNonPrimeCoordsInt_toNonPrimeCoordsInt c₂.prop]
    exact congrArg (ofNonPrimeCoordsInt N) h
  · exact toNonPrimeCoordsInt_ofNonPrimeCoordsInt N α

/-- **Exact `N - π(N)` Rational Vector-Space Isomorphism Theorem**:
`RatLogKernel N` is in explicit `ℚ`-linear bijection with `Fin (nonPrimeCountUpto N) → ℚ`,
establishing constructively that its dimension equals `nonPrimeCountUpto N = N - π(N)`. -/
theorem ratLogKernelToCoords_bijective (N : ℕ) :
    Function.Bijective (ratLogKernelToCoords N) ∧
      (∀ (r : ℚ) (c₁ c₂ : RatLogKernel N),
        ratLogKernelToCoords N ⟨fun k => r * c₁.val k + c₂.val k, by
          refine ⟨fun k hk => by dsimp only; rw [c₁.prop.1 k hk, c₂.prop.1 k hk]; ring, fun q => ?_⟩
          have hlin :
              intervalSum (fun k => (r * c₁.val k + c₂.val k) * (ofPosNat k q : ℚ)) 1 (N + 1) =
                r * intervalSum (fun k => c₁.val k * (ofPosNat k q : ℚ)) 1 (N + 1) +
                  intervalSum (fun k => c₂.val k * (ofPosNat k q : ℚ)) 1 (N + 1) := by
            rw [← intervalSum_mul_const, ← intervalSum_add_distrib]
            apply intervalSum_congr_loc
            intro k _ _; ring
          rw [hlin, c₁.prop.2 q, c₂.prop.2 q]; ring⟩ =
          fun i => r * ratLogKernelToCoords N c₁ i + ratLogKernelToCoords N c₂ i) := by
  refine ⟨⟨fun c₁ c₂ h => Subtype.ext ?_, fun α => ⟨coordsToRatLogKernel N α, ?_⟩⟩,
    fun _ _ _ => rfl⟩
  · rw [← ofNonPrimeCoords_toNonPrimeCoords c₁.prop,
        ← ofNonPrimeCoords_toNonPrimeCoords c₂.prop]
    exact congrArg (ofNonPrimeCoords N) h
  · exact toNonPrimeCoords_ofNonPrimeCoords N α

/-! ### 4. Hyperbolic Horizon `x * w ≤ N` Cocycle Elimination & Holographic Reconstruction -/

/-- Support confinement of a 2D weight table `W` strictly inside the hyperbolic horizon
`{(x, w) | 1 ≤ x ∧ 1 ≤ w ∧ x * w ≤ N}`. -/
def SupportedInHypHorizon (N : ℕ) {R : Type*} [Zero R] (W : ℕ → ℕ → R) : Prop :=
  ∀ x w : ℕ, (x = 0 ∨ w = 0 ∨ N < x * w) → W x w = 0

/-- Elementary formal 2-cocycle relation `δ_{x, w}(k) = 1_{k = x} + 1_{k = w} - 1_{k = x * w}`
(`0` if `x = 0` or `w = 0`). -/
def cocycleElemVec (x w k : ℕ) : ℤ :=
  if x = 0 ∨ w = 0 then 0
  else (if k = x then 1 else 0) + (if k = w then 1 else 0) - (if k = x * w then 1 else 0)

theorem cocycleElemVec_supported {N x w : ℕ} (hx : 1 ≤ x) (hw : 1 ≤ w) (hxw : x * w ≤ N) :
    SupportedOnPosWindowInt N (cocycleElemVec x w) := by
  have hx0 : x ≠ 0 := by omega
  have hw0 : w ≠ 0 := by omega
  have hxN : x ≤ N := by
    calc
      x = x * 1 := (Nat.mul_one x).symm
      _ ≤ x * w := Nat.mul_le_mul_left x hw
      _ ≤ N := hxw
  have hwN : w ≤ N := by
    calc
      w = 1 * w := (Nat.one_mul w).symm
      _ ≤ x * w := Nat.mul_le_mul_right w hx
      _ ≤ N := hxw
  have hxw1 : 1 ≤ x * w := Nat.mul_pos hx hw
  intro k hk
  unfold cocycleElemVec
  simp only [hx0, hw0, or_self, ↓reduceIte]
  rcases hk with rfl | hgt
  · have h1 : 0 ≠ x := by omega
    have h2 : 0 ≠ w := by omega
    have h3 : 0 ≠ x * w := by omega
    simp [h1, h2, h3]
  · have h1 : k ≠ x := by omega
    have h2 : k ≠ w := by omega
    have h3 : k ≠ x * w := by omega
    simp [h1, h2, h3]

/-- Every elementary cocycle `cocycleElemVec x w` inside `x * w ≤ N` lies in `InIntLogKernel N`. -/
theorem cocycleElemVec_inIntLogKernel {N x w : ℕ}
    (hx : 1 ≤ x) (hw : 1 ≤ w) (hxw : x * w ≤ N) :
    InIntLogKernel N (cocycleElemVec x w) := by
  have hx0 : x ≠ 0 := by omega
  have hw0 : w ≠ 0 := by omega
  have hxN : x ≤ N := by
    calc
      x = x * 1 := (Nat.mul_one x).symm
      _ ≤ x * w := Nat.mul_le_mul_left x hw
      _ ≤ N := hxw
  have hwN : w ≤ N := by
    calc
      w = 1 * w := (Nat.one_mul w).symm
      _ ≤ x * w := Nat.mul_le_mul_right w hx
      _ ≤ N := hxw
  have hxw1 : 1 ≤ x * w := Nat.mul_pos hx hw
  refine ⟨cocycleElemVec_supported hx hw hxw, ?_⟩
  ext q
  rw [primeVecSum_apply, PrimeVec.zero_apply]
  have hsplit :
      zWindowSum (fun k => (cocycleElemVec x w k • ofPosNat k) q) 1 (N + 1) =
        zWindowSum (fun k => if k = x then ofPosNat k q else 0) 1 (N + 1) +
          zWindowSum (fun k => if k = w then ofPosNat k q else 0) 1 (N + 1) -
          zWindowSum (fun k => if k = x * w then ofPosNat k q else 0) 1 (N + 1) := by
    unfold zWindowSum
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    rw [zsmul_apply']
    unfold cocycleElemVec
    simp only [hx0, hw0, or_self, ↓reduceIte, sub_mul, add_mul, ite_mul, one_mul, zero_mul]
  rw [hsplit,
      zWindowSum_ite_eq hx (by omega : x < N + 1) (fun k => ofPosNat k q),
      zWindowSum_ite_eq hw (by omega : w < N + 1) (fun k => ofPosNat k q),
      zWindowSum_ite_eq hxw1 (by omega : x * w < N + 1) (fun k => ofPosNat k q),
      ofPosNat_mul hx hw, PrimeVec.add_apply]
  omega

/-- Evaluating `cocycleElemVec x w` against `trapH` over `[1, N]` yields `harmonicCocycle x w`. -/
theorem cocycleElemVec_eval_trapH {N x w : ℕ}
    (hx : 1 ≤ x) (hw : 1 ≤ w) (hxw : x * w ≤ N) :
    intervalSum (fun k => (cocycleElemVec x w k : ℚ) * trapH k) 1 (N + 1) =
      harmonicCocycle x w := by
  have hx0 : x ≠ 0 := by omega
  have hw0 : w ≠ 0 := by omega
  have hxN : x ≤ N := by
    calc
      x = x * 1 := (Nat.mul_one x).symm
      _ ≤ x * w := Nat.mul_le_mul_left x hw
      _ ≤ N := hxw
  have hwN : w ≤ N := by
    calc
      w = 1 * w := (Nat.one_mul w).symm
      _ ≤ x * w := Nat.mul_le_mul_right w hx
      _ ≤ N := hxw
  have hxw1 : 1 ≤ x * w := Nat.mul_pos hx hw
  have hsplit :
      intervalSum (fun k => (cocycleElemVec x w k : ℚ) * trapH k) 1 (N + 1) =
        intervalSum (fun k => if k = x then trapH k else 0) 1 (N + 1) +
          intervalSum (fun k => if k = w then trapH k else 0) 1 (N + 1) -
          intervalSum (fun k => if k = x * w then trapH k else 0) 1 (N + 1) := by
    rw [← intervalSum_add_distrib, ← intervalSum_sub_eq]
    apply intervalSum_congr_loc
    intro k _ _
    unfold cocycleElemVec
    simp only [hx0, hw0, or_self, ↓reduceIte]
    push_cast
    split_ifs <;> ring
  rw [hsplit,
      intervalSum_ite_eq hx (by omega : x < N + 1) trapH,
      intervalSum_ite_eq hw (by omega : w < N + 1) trapH,
      intervalSum_ite_eq hxw1 (by omega : x * w < N + 1) trapH,
      harmonicCocycle_of_pos hx hw]

/-- `minFac`-driven recursive 2D cocycle weight table decomposing `primeStripVec n` into
elementary 2-cocycles `δ_{x, w}` strictly inside `x * w ≤ n`. -/
def stripCocycleWeight (n x w : ℕ) : ℤ :=
  if h2 : 2 ≤ n then
    if Nat.Prime n then
      0
    else
      have hmf : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
      have hlt : n / n.minFac < n := Nat.div_lt_self (by omega) hmf.one_lt
      stripCocycleWeight (n / n.minFac) x w -
        (if x = n.minFac ∧ w = n / n.minFac then 1 else 0)
  else if n = 1 then
    if x = 1 ∧ w = 1 then 1 else 0
  else
    0
termination_by n
decreasing_by exact hlt

@[simp]
theorem stripCocycleWeight_zero (x w : ℕ) : stripCocycleWeight 0 x w = 0 := by
  rw [stripCocycleWeight]
  simp

@[simp]
theorem stripCocycleWeight_one (x w : ℕ) :
    stripCocycleWeight 1 x w = if x = 1 ∧ w = 1 then 1 else 0 := by
  rw [stripCocycleWeight]
  simp

theorem stripCocycleWeight_of_prime {n : ℕ} (hp : Nat.Prime n) (x w : ℕ) :
    stripCocycleWeight n x w = 0 := by
  have h2 : 2 ≤ n := hp.two_le
  rw [stripCocycleWeight, dite_eq_left h2, ite_eq_left hp]

theorem stripCocycleWeight_step {n : ℕ} (h2 : 2 ≤ n) (hnp : ¬ Nat.Prime n) (x w : ℕ) :
    stripCocycleWeight n x w =
      stripCocycleWeight (n / n.minFac) x w -
        (if x = n.minFac ∧ w = n / n.minFac then 1 else 0) := by
  rw [stripCocycleWeight, dite_eq_left h2, ite_eq_right hnp]

/-- `stripCocycleWeight n` is strictly supported inside the hyperbolic horizon `x * w ≤ N`
for every `n ≤ N`. -/
theorem supportedInHypHorizon_stripCocycleWeight {n N : ℕ} (hnN : n ≤ N) :
    SupportedInHypHorizon N (stripCocycleWeight n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x w hout
    by_cases h2 : 2 ≤ n
    · by_cases hp : Nat.Prime n
      · exact stripCocycleWeight_of_prime hp x w
      · rw [stripCocycleWeight_step h2 hp]
        have hmf : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
        have hlt : n / n.minFac < n := Nat.div_lt_self (by omega) hmf.one_lt
        have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
        rw [ih (n / n.minFac) hlt (by omega) x w hout]
        have hne : ¬ (x = n.minFac ∧ w = n / n.minFac) := by
          rintro ⟨rfl, rfl⟩
          rcases hout with hx0 | hw0 | hgt
          · have hp2 := hmf.two_le
            omega
          · rw [hw0, Nat.mul_zero] at hmul
            omega
          · omega
        rw [ite_eq_right hne, sub_zero]
    · by_cases hn1 : n = 1
      · subst hn1
        rw [stripCocycleWeight_one]
        have hne : ¬ (x = 1 ∧ w = 1) := by
          rintro ⟨rfl, rfl⟩
          omega
        rw [ite_eq_right hne]
      · have hn0 : n = 0 := by omega
        subst hn0
        exact stripCocycleWeight_zero x w

/-- **Prime-Stripping Cocycle Decomposition Identity**:
For every `n ≤ N` and every `k : ℕ`, `primeStripVec n` decomposes exactly into elementary
2-cocycles `cocycleElemVec x w` weighted by `stripCocycleWeight n`. -/
theorem stripCocycleWeight_decomp {n N : ℕ} (hnN : n ≤ N) (k : ℕ) :
    primeStripVec n k =
      zWindowSum
        (fun x =>
          zWindowSum (fun w => stripCocycleWeight n x w * cocycleElemVec x w k) 1 (N + 1))
        1 (N + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : 2 ≤ n
    · by_cases hp : Nat.Prime n
      · rw [primeStripVec_of_prime hp k]
        symm
        apply zWindowSum_eq_zero_loc
        intro x _ _
        apply zWindowSum_eq_zero_loc
        intro w _ _
        rw [stripCocycleWeight_of_prime hp x w, zero_mul]
      · have hmf : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
        let p := n.minFac
        let m := n / p
        have hlt : m < n := Nat.div_lt_self (by omega) hmf.one_lt
        have hdvd : p ∣ n := Nat.minFac_dvd n
        have hmul : p * m = n := Nat.mul_div_cancel' hdvd
        have hp1 : 1 ≤ p := hmf.pos
        have hpN : p ≤ N := le_trans (Nat.le_of_dvd (by omega) hdvd) hnN
        have hm2 : 2 ≤ m := by
          by_cases hm_le1 : m ≤ 1
          · exfalso
            rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
            · rw [hm0, Nat.mul_zero] at hmul; omega
            · have hm1 : m = 1 := by omega
              rw [hm1, Nat.mul_one] at hmul
              rw [← hmul] at hp
              exact hp hmf
          · omega
        have hm1 : 1 ≤ m := by omega
        have hmN : m ≤ N := by omega
        have hrhs_split :
            zWindowSum
                (fun x =>
                  zWindowSum (fun w => stripCocycleWeight n x w * cocycleElemVec x w k) 1 (N + 1))
                1 (N + 1) =
              zWindowSum
                  (fun x =>
                    zWindowSum
                      (fun w => stripCocycleWeight m x w * cocycleElemVec x w k) 1 (N + 1))
                  1 (N + 1) -
                zWindowSum
                  (fun x =>
                    zWindowSum
                      (fun w => if x = p ∧ w = m then cocycleElemVec x w k else 0) 1 (N + 1))
                  1 (N + 1) := by
          unfold zWindowSum
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro jx _
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro jw _
          dsimp only
          rw [stripCocycleWeight_step h2 hp]
          change (stripCocycleWeight m (1 + jx) (1 + jw) -
              (if 1 + jx = p ∧ 1 + jw = m then 1 else 0)) *
              cocycleElemVec (1 + jx) (1 + jw) k =
            stripCocycleWeight m (1 + jx) (1 + jw) * cocycleElemVec (1 + jx) (1 + jw) k -
              if 1 + jx = p ∧ 1 + jw = m then cocycleElemVec (1 + jx) (1 + jw) k else 0
          split_ifs <;> ring
        rw [hrhs_split, ← ih m hlt hmN,
            zWindowSum_ite_pair hp1 (by omega : p < N + 1) hm1 (by omega : m < N + 1)
              (fun x w => cocycleElemVec x w k)]
        have hn0 : n ≠ 0 := by omega
        have hm0 : m ≠ 0 := by omega
        have hp0 : p ≠ 0 := by omega
        unfold primeStripVec cocycleElemVec
        rw [ite_eq_right hn0, ite_eq_right hm0]
        simp only [hp0, hm0, or_self, ↓reduceIte, hmul]
        have hval_add :
            (if k = p then (1 : ℤ) else 0) +
                (if hq : Nat.Prime k then ofPosNat m ⟨k, hq⟩ else 0) =
              (if hq : Nat.Prime k then ofPosNat n ⟨k, hq⟩ else 0) := by
          by_cases hq : Nat.Prime k
          · rw [dite_eq_left hq, dite_eq_left hq, ← hmul, ofPosNat_mul hp1 hm1, PrimeVec.add_apply]
            have hp_prime : ofPosNat p ⟨k, hq⟩ = if k = p then 1 else 0 := by
              have hp_eq : p = (⟨p, hmf⟩ : Primes).val := rfl
              rw [hp_eq, ofPosNat_prime ⟨p, hmf⟩, PrimeVec.single_apply]
              by_cases hkp : k = p
              · have hsub : (⟨k, hq⟩ : Primes) = ⟨p, hmf⟩ := Subtype.ext hkp
                rw [ite_eq_left hsub, ite_eq_left hkp]
              · have hsub : (⟨k, hq⟩ : Primes) ≠ ⟨p, hmf⟩ := fun heq =>
                  hkp (congrArg Subtype.val heq)
                rw [ite_eq_right hsub, ite_eq_right hkp]
            rw [hp_prime]
          · rw [dite_eq_right hq, dite_eq_right hq]
            have hkp : k ≠ p := fun heq => hq (heq ▸ hmf)
            rw [ite_eq_right hkp, add_zero]
        omega
    · by_cases hn1 : n = 1
      · subst hn1
        have h1N : 1 ≤ N := hnN
        have hrhs :
            zWindowSum
                (fun x =>
                  zWindowSum (fun w => stripCocycleWeight 1 x w * cocycleElemVec x w k) 1 (N + 1))
                1 (N + 1) =
              zWindowSum
                (fun x =>
                  zWindowSum
                    (fun w => if x = 1 ∧ w = 1 then cocycleElemVec x w k else 0) 1 (N + 1))
                1 (N + 1) := by
          apply zWindowSum_congr_loc
          intro x _ _
          apply zWindowSum_congr_loc
          intro w _ _
          rw [stripCocycleWeight_one]
          split <;> ring
        rw [hrhs, zWindowSum_ite_pair (Nat.le_refl 1) (by omega : 1 < N + 1)
            (Nat.le_refl 1) (by omega : 1 < N + 1) (fun x w => cocycleElemVec x w k)]
        unfold primeStripVec cocycleElemVec
        simp only [Nat.one_ne_zero, or_self, ↓reduceIte, Nat.mul_one]
        have hof1 : (if hp : Nat.Prime k then ofPosNat 1 ⟨k, hp⟩ else 0) = 0 := by
          split
          · rw [ofPosNat_one, PrimeVec.zero_apply]
          · rfl
        rw [hof1]
        omega
      · have hn0 : n = 0 := by omega
        subst hn0
        rw [primeStripVec_zero]
        symm
        apply zWindowSum_eq_zero_loc
        intro x _ _
        apply zWindowSum_eq_zero_loc
        intro w _ _
        rw [stripCocycleWeight_zero, zero_mul]

/-- Computable integer 2D cocycle elimination weights for `c : ℕ → ℤ` on `[1, N]`. -/
def elimCocycleWeightInt (N : ℕ) (c : ℕ → ℤ) (x w : ℕ) : ℤ :=
  zWindowSum (fun n => c n * stripCocycleWeight n x w) 1 (N + 1)

/-- Computable rational 2D cocycle elimination weights for `c : ℕ → ℚ` on `[1, N]`. -/
def elimCocycleWeight (N : ℕ) (c : ℕ → ℚ) (x w : ℕ) : ℚ :=
  intervalSum (fun n => c n * (stripCocycleWeight n x w : ℚ)) 1 (N + 1)

theorem supportedInHypHorizon_elimInt (N : ℕ) (c : ℕ → ℤ) :
    SupportedInHypHorizon N (elimCocycleWeightInt N c) := by
  intro x w hout
  apply zWindowSum_eq_zero_loc
  intro n _ hn_lt
  rw [supportedInHypHorizon_stripCocycleWeight (by omega : n ≤ N) x w hout, mul_zero]

theorem supportedInHypHorizon_elim (N : ℕ) (c : ℕ → ℚ) :
    SupportedInHypHorizon N (elimCocycleWeight N c) := by
  intro x w hout
  apply intervalSum_eq_zero_loc
  intro n _ hn_lt
  rw [supportedInHypHorizon_stripCocycleWeight (by omega : n ≤ N) x w hout,
      Int.cast_zero, mul_zero]

/-- Exact integer kernel decomposition into hyperbolic 2-cocycles `x * w ≤ N`. -/
theorem elimCocycleWeightInt_reconstruct {N : ℕ} {c : ℕ → ℤ}
    (hc : InIntLogKernel N c) (k : ℕ) :
    c k =
      zWindowSum
        (fun x =>
          zWindowSum (fun w => elimCocycleWeightInt N c x w * cocycleElemVec x w k) 1 (N + 1))
        1 (N + 1) := by
  have hc_strip : c k = zWindowSum (fun n => c n * primeStripVec n k) 1 (N + 1) := by
    have h1 := congrFun (ofNonPrimeCoordsInt_toNonPrimeCoordsInt hc).symm k
    rw [h1]
    unfold ofNonPrimeCoordsInt toNonPrimeCoordsInt
    rw [finAddSum_nthNonPrime_eq N (fun n => c n * primeStripVec n k) fun p hp => by
      rw [primeStripVec_of_prime hp k, mul_zero]]
    unfold zWindowSum
    have hsub : N + 1 - 1 = N := by omega
    rw [hsub]
  rw [hc_strip]
  unfold zWindowSum elimCocycleWeightInt
  have hsub : N + 1 - 1 = N := by omega
  rw [hsub]
  have hexp :
      (Finset.range N).sum (fun jn => c (1 + jn) * primeStripVec (1 + jn) k) =
        (Finset.range N).sum
          (fun jn =>
            (Finset.range N).sum
              (fun jx =>
                (Finset.range N).sum
                  (fun jw =>
                    (c (1 + jn) * stripCocycleWeight (1 + jn) (1 + jx) (1 + jw)) *
                      cocycleElemVec (1 + jx) (1 + jw) k))) := by
    apply Finset.sum_congr rfl
    intro jn hjn
    have hnN : 1 + jn ≤ N := by
      have := Finset.mem_range.mp hjn
      omega
    rw [stripCocycleWeight_decomp hnN k]
    unfold zWindowSum
    rw [hsub, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro jx _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro jw _
    ring
  rw [hexp, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro jx _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro jw _
  dsimp only
  unfold zWindowSum
  rw [hsub, Finset.sum_mul]

/-- Exact rational kernel decomposition into hyperbolic 2-cocycles `x * w ≤ N`. -/
theorem elimCocycleWeight_reconstruct {N : ℕ} {c : ℕ → ℚ}
    (hc : InRatLogKernel N c) (k : ℕ) :
    c k =
      intervalSum
        (fun x =>
          intervalSum
            (fun w => elimCocycleWeight N c x w * (cocycleElemVec x w k : ℚ)) 1 (N + 1))
        1 (N + 1) := by
  have hc_strip : c k = intervalSum (fun n => c n * (primeStripVec n k : ℚ)) 1 (N + 1) := by
    have h1 := congrFun (ofNonPrimeCoords_toNonPrimeCoords hc).symm k
    rw [h1]
    unfold ofNonPrimeCoords toNonPrimeCoords
    rw [finAddSum_nthNonPrime_eq N (fun n => c n * (primeStripVec n k : ℚ)) fun p hp => by
      rw [primeStripVec_of_prime hp k, Int.cast_zero, mul_zero]]
    unfold intervalSum
    have hsub : N + 1 - 1 = N := by omega
    rw [hsub]
  rw [hc_strip]
  unfold intervalSum elimCocycleWeight
  have hsub : N + 1 - 1 = N := by omega
  rw [hsub]
  have hexp :
      (Finset.range N).sum (fun jn => c (1 + jn) * (primeStripVec (1 + jn) k : ℚ)) =
        (Finset.range N).sum
          (fun jn =>
            (Finset.range N).sum
              (fun jx =>
                (Finset.range N).sum
                  (fun jw =>
                    (c (1 + jn) * (stripCocycleWeight (1 + jn) (1 + jx) (1 + jw) : ℚ)) *
                      (cocycleElemVec (1 + jx) (1 + jw) k : ℚ)))) := by
    apply Finset.sum_congr rfl
    intro jn hjn
    have hnN : 1 + jn ≤ N := by
      have := Finset.mem_range.mp hjn
      omega
    have hdec := congrArg (Int.cast (R := ℚ)) (stripCocycleWeight_decomp hnN k)
    rw [hdec, cast_zWindowSum]
    unfold intervalSum
    rw [hsub, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro jx _
    dsimp only
    rw [cast_zWindowSum]
    unfold intervalSum
    rw [hsub, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro jw _
    push_cast
    ring
  rw [hexp, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro jx _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro jw _
  dsimp only
  unfold intervalSum
  rw [hsub, Finset.sum_mul]

/-- **Saturated Integer Cocycle Span Theorem**:
An integer sequence `c : ℕ → ℤ` is an integer linear combination of elementary 2-cocycles
`{δ_{x, w} : 1 ≤ x, w, x * w ≤ N}` if and only if `InIntLogKernel N c`. -/
theorem intCocycleSpan_iff_inIntLogKernel (N : ℕ) (c : ℕ → ℤ) :
    (∃ W : ℕ → ℕ → ℤ,
      SupportedInHypHorizon N W ∧
        ∀ k : ℕ,
          c k =
            zWindowSum
              (fun x => zWindowSum (fun w => W x w * cocycleElemVec x w k) 1 (N + 1))
              1 (N + 1)) ↔
      InIntLogKernel N c := by
  constructor
  · rintro ⟨W, hW, hc⟩
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [hc k]
      apply zWindowSum_eq_zero_loc
      intro x hx1 _
      apply zWindowSum_eq_zero_loc
      intro w hw1 _
      by_cases hxw : x * w ≤ N
      · rw [cocycleElemVec_supported hx1 hw1 hxw k hk, mul_zero]
      · rw [hW x w (Or.inr (Or.inr (by omega))), zero_mul]
    · ext q
      rw [primeVecSum_apply, PrimeVec.zero_apply]
      unfold zWindowSum
      have hsub : N + 1 - 1 = N := by omega
      rw [hsub]
      have hpush :
          (Finset.range N).sum (fun jk => (c (1 + jk) • ofPosNat (1 + jk)) q) =
            (Finset.range N).sum
              (fun jk =>
                (Finset.range N).sum
                  (fun jx =>
                    (Finset.range N).sum
                      (fun jw =>
                        W (1 + jx) (1 + jw) *
                          (cocycleElemVec (1 + jx) (1 + jw) (1 + jk) *
                            ofPosNat (1 + jk) q)))) := by
        apply Finset.sum_congr rfl
        intro jk _
        rw [zsmul_apply', hc (1 + jk)]
        unfold zWindowSum
        rw [hsub, mul_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro jx _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro jw _
        ring
      rw [hpush, Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro jx _
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro jw _
      by_cases hxw : (1 + jx) * (1 + jw) ≤ N
      · have hpull :
            (Finset.range N).sum
                (fun jk =>
                  W (1 + jx) (1 + jw) *
                    (cocycleElemVec (1 + jx) (1 + jw) (1 + jk) * ofPosNat (1 + jk) q)) =
              W (1 + jx) (1 + jw) *
                zWindowSum (fun k => (cocycleElemVec (1 + jx) (1 + jw) k • ofPosNat k) q)
                  1 (N + 1) := by
          unfold zWindowSum
          rw [hsub, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro jk _
          dsimp only
          rw [zsmul_apply']
        rw [hpull, ← primeVecSum_apply,
            (cocycleElemVec_inIntLogKernel (by omega) (by omega) hxw).2,
            PrimeVec.zero_apply, mul_zero]
      · apply Finset.sum_eq_zero
        intro jk _
        rw [hW (1 + jx) (1 + jw) (Or.inr (Or.inr (by omega))), zero_mul]
  · intro hc
    exact ⟨elimCocycleWeightInt N c, supportedInHypHorizon_elimInt N c,
      elimCocycleWeightInt_reconstruct hc⟩

/-- **Rational Hyperbolic Cocycle Span Theorem**:
A rational sequence `c : ℕ → ℚ` lies in the `ℚ`-span of `{δ_{x, w} : 1 ≤ x, w, x * w ≤ N}`
if and only if `InRatLogKernel N c`. -/
theorem ratCocycleSpan_iff_inRatLogKernel (N : ℕ) (c : ℕ → ℚ) :
    (∃ W : ℕ → ℕ → ℚ,
      SupportedInHypHorizon N W ∧
        ∀ k : ℕ,
          c k =
            intervalSum
              (fun x => intervalSum (fun w => W x w * (cocycleElemVec x w k : ℚ)) 1 (N + 1))
              1 (N + 1)) ↔
      InRatLogKernel N c := by
  constructor
  · rintro ⟨W, hW, hc⟩
    refine ⟨fun k hk => ?_, fun q => ?_⟩
    · rw [hc k]
      apply intervalSum_eq_zero_loc
      intro x hx1 _
      apply intervalSum_eq_zero_loc
      intro w hw1 _
      by_cases hxw : x * w ≤ N
      · rw [cocycleElemVec_supported hx1 hw1 hxw k hk, Int.cast_zero, mul_zero]
      · rw [hW x w (Or.inr (Or.inr (by omega))), zero_mul]
    · unfold intervalSum
      have hsub : N + 1 - 1 = N := by omega
      rw [hsub]
      have hpush :
          (Finset.range N).sum (fun jk => c (1 + jk) * (ofPosNat (1 + jk) q : ℚ)) =
            (Finset.range N).sum
              (fun jk =>
                (Finset.range N).sum
                  (fun jx =>
                    (Finset.range N).sum
                      (fun jw =>
                        W (1 + jx) (1 + jw) *
                          ((cocycleElemVec (1 + jx) (1 + jw) (1 + jk) : ℚ) *
                            (ofPosNat (1 + jk) q : ℚ))))) := by
        apply Finset.sum_congr rfl
        intro jk _
        rw [hc (1 + jk)]
        unfold intervalSum
        rw [hsub, mul_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro jx _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro jw _
        ring
      rw [hpush, Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro jx _
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro jw _
      by_cases hxw : (1 + jx) * (1 + jw) ≤ N
      · have hpull :
            (Finset.range N).sum
                (fun jk =>
                  W (1 + jx) (1 + jw) *
                    ((cocycleElemVec (1 + jx) (1 + jw) (1 + jk) : ℚ) *
                      (ofPosNat (1 + jk) q : ℚ))) =
              W (1 + jx) (1 + jw) *
                intervalSum
                  (fun k => (cocycleElemVec (1 + jx) (1 + jw) k : ℚ) * (ofPosNat k q : ℚ))
                  1 (N + 1) := by
          unfold intervalSum
          rw [hsub, Finset.mul_sum]
        have hker :
            InRatLogKernel N (fun k => (cocycleElemVec (1 + jx) (1 + jw) k : ℚ)) :=
          (inIntLogKernel_iff_rat N _).mp
            (cocycleElemVec_inIntLogKernel (by omega) (by omega) hxw)
        rw [hpull, hker.2 q, mul_zero]
      · apply Finset.sum_eq_zero
        intro jk _
        rw [hW (1 + jx) (1 + jw) (Or.inr (Or.inr (by omega))), zero_mul]
  · intro hc
    exact ⟨elimCocycleWeight N c, supportedInHypHorizon_elim N c,
      elimCocycleWeight_reconstruct hc⟩

/-- **Lossless Holographic `trapH → harmonicCocycle` Reconstruction Theorem**:
Every log-free rational combination `∑_{k=1}^N c_k H̃_k` (`InRatLogKernel N c`) is reconstructed
identically from elementary 2-cocycles `γ(x, w)` supported strictly inside `x * w ≤ N`. -/
theorem trapH_sum_eq_cocycle_sum {N : ℕ} {c : ℕ → ℚ} (hc : InRatLogKernel N c) :
    intervalSum (fun k => c k * trapH k) 1 (N + 1) =
      intervalSum
        (fun x =>
          intervalSum (fun w => elimCocycleWeight N c x w * harmonicCocycle x w) 1 (N + 1))
        1 (N + 1) := by
  unfold intervalSum
  have hsub : N + 1 - 1 = N := by omega
  rw [hsub]
  have hexp :
      (Finset.range N).sum (fun jk => c (1 + jk) * trapH (1 + jk)) =
        (Finset.range N).sum
          (fun jk =>
            (Finset.range N).sum
              (fun jx =>
                (Finset.range N).sum
                  (fun jw =>
                    elimCocycleWeight N c (1 + jx) (1 + jw) *
                      ((cocycleElemVec (1 + jx) (1 + jw) (1 + jk) : ℚ) * trapH (1 + jk))))) := by
    apply Finset.sum_congr rfl
    intro jk _
    rw [elimCocycleWeight_reconstruct hc (1 + jk)]
    unfold intervalSum
    rw [hsub, mul_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro jx _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro jw _
    ring
  rw [hexp, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro jx _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro jw _
  by_cases hxw : (1 + jx) * (1 + jw) ≤ N
  · have hpull :
        (Finset.range N).sum
            (fun jk =>
              elimCocycleWeight N c (1 + jx) (1 + jw) *
                ((cocycleElemVec (1 + jx) (1 + jw) (1 + jk) : ℚ) * trapH (1 + jk))) =
          elimCocycleWeight N c (1 + jx) (1 + jw) *
            intervalSum
              (fun k => (cocycleElemVec (1 + jx) (1 + jw) k : ℚ) * trapH k) 1 (N + 1) := by
      unfold intervalSum
      rw [hsub, Finset.mul_sum]
    rw [hpull, cocycleElemVec_eval_trapH (by omega) (by omega) hxw]
  · have hzero : elimCocycleWeight N c (1 + jx) (1 + jw) = 0 :=
      supportedInHypHorizon_elim N c (1 + jx) (1 + jw) (Or.inr (Or.inr (by omega)))
    dsimp only; rw [hzero, zero_mul]
    apply Finset.sum_eq_zero
    intro jk _
    ring

end Valuation

end ConstructiveContinuum
