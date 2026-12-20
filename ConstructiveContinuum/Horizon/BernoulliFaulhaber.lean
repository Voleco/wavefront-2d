/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Horizon.DualRegisterMachine
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computable Bernoulli Polynomials, Faulhaber Sums,
 and Bivariate Difference Quotients (`BernoulliFaulhaber`)

File path: `ConstructiveContinuum/Horizon/BernoulliFaulhaber.lean`

This module establishes the discrete Bernoulli calculus underlying the Pure-Octave Bernoulli--Cayley
Moment Lock, strictly within computable rational arithmetic (zero `Real`, zero `noncomputable`):

1. **`O(m²)` Constructive Bernoulli Numbers (`bernoulliNum`)**:
   Memoized prefix-list table matching `bernoulli_numbers` (`B_0 = 1, B_1 = -1/2, B_2 = 1/6, ...`),
   satisfying the exact recurrence `∑_{j=0}^m C(m + 1, j) B_j = δ_{m, 0}`.
2. **Bernoulli Polynomials & Faulhaber's Power-Sum Formula (`bernoulliPolyEval`)**:
   Proves `B_{r+1}(x + 1) - B_{r+1}(x) = (r + 1) x^r` purely combinatorially via the trinomial
   identity, yielding telescoping power sums
   `∑_{n=a}^{b-1} n^r = (B_{r+1}(b) - B_{r+1}(a)) / (r+1)`.
3. **Division-Free Bivariate Difference Quotient (`bernoulliDiffQuot`)**:
   Constructs the symmetric polynomial `Φ_r(x, w)` over all `ℚ × ℚ` satisfying:
   * `(x - w) Φ_r(x, w) = (B_{r+1}(x + 1) - B_{r+1}(w + 1)) / (r + 1)`;
   * Exact symmetry `Φ_r(x, w) = Φ_r(w, x)` and diagonal collapse `Φ_r(x, x) = B_r(x + 1)`;
   * Bivariate moment transfer: vanishing of `∑_{x,w} H(x, w) x^a w^b` for `a + b ≤ r` implies
     `∑_{x,w} H(x, w) Φ_r(x, w) = 0`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Horizon

open Valuation

/-! ### 1. Self-Contained Binomial Identities & `O(m²)` Constructive Bernoulli Numbers -/

private theorem choose_one_right_nat (m : ℕ) : Nat.choose m 1 = m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, ih, Nat.choose_zero_right]
    omega

private theorem choose_succ_self_nat (m : ℕ) : Nat.choose (m + 1) m = m + 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, ih, Nat.choose_self]

private theorem succ_mul_choose_eq (r j : ℕ) :
    (j + 1) * Nat.choose (r + 1) (j + 1) = (r + 1) * Nat.choose r j := by
  induction r generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j' =>
      rw [Nat.choose_eq_zero_of_lt (by omega : 1 < j' + 2),
          Nat.choose_eq_zero_of_lt (by omega : 0 < j' + 1)]
      simp
  | succ n ih =>
    cases j with
    | zero =>
      rw [Nat.zero_add, one_mul, choose_one_right_nat (n + 2), Nat.choose_zero_right, mul_one]
    | succ j' =>
      rw [Nat.choose_succ_succ (n + 1) (j' + 1), Nat.choose_succ_succ n j']
      have ih1 := ih j'
      have ih2 := ih (j' + 1)
      calc
        (j' + 2) * (Nat.choose (n + 1) (j' + 1) + Nat.choose (n + 1) (j' + 2))
          = (j' + 1) * Nat.choose (n + 1) (j' + 1) + Nat.choose (n + 1) (j' + 1) +
              (j' + 2) * Nat.choose (n + 1) (j' + 2) := by ring
        _ = (n + 1) * Nat.choose n j' + Nat.choose (n + 1) (j' + 1) +
              (n + 1) * Nat.choose n (j' + 1) := by rw [ih1, ih2]
        _ = (n + 1) * (Nat.choose n j' + Nat.choose n (j' + 1)) +
              Nat.choose (n + 1) (j' + 1) := by ring
        _ = (n + 1) * Nat.choose (n + 1) (j' + 1) + Nat.choose (n + 1) (j' + 1) := by
              rw [← Nat.choose_succ_succ n j']
        _ = (n + 2) * Nat.choose (n + 1) (j' + 1) := by ring

private theorem sub_mul_choose_eq {r k : ℕ} (hk : k ≤ r) :
    (r + 1 - k) * Nat.choose (r + 1) k = (r + 1) * Nat.choose r k := by
  cases k with
  | zero => simp
  | succ j =>
    have hpart : (r + 1 - (j + 1)) + (j + 1) = r + 1 := by omega
    have hsum :
        ((r + 1 - (j + 1)) + (j + 1)) * Nat.choose (r + 1) (j + 1) =
          (r + 1) * (Nat.choose r j + Nat.choose r (j + 1)) := by
      rw [hpart, Nat.choose_succ_succ r j]
    rw [Nat.add_mul, Nat.mul_add, succ_mul_choose_eq r j] at hsum
    omega

private theorem choose_trinomial {n k j : ℕ} (h : k + j ≤ n) :
    Nat.choose n k * Nat.choose (n - k) j = Nat.choose n j * Nat.choose (n - j) k := by
  induction n generalizing k j with
  | zero =>
    have hk : k = 0 := by omega
    have hj : j = 0 := by omega
    subst hk; subst hj; simp
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k' =>
      cases j with
      | zero => simp
      | succ j' =>
        have hsub_k : m + 1 - (k' + 1) = m - k' := by omega
        have hsub_j : m + 1 - (j' + 1) = m - j' := by omega
        rw [hsub_k, hsub_j, Nat.choose_succ_succ m k', Nat.choose_succ_succ m j']
        have hmk_pos : m - k' = (m - (k' + 1)) + 1 := by omega
        have hmj_pos : m - j' = (m - (j' + 1)) + 1 := by omega
        have term1 :
            Nat.choose m k' * Nat.choose (m - k') (j' + 1) =
              Nat.choose m (j' + 1) * Nat.choose (m - (j' + 1)) k' :=
          ih (by omega)
        have term2a :
            Nat.choose m (k' + 1) * Nat.choose (m - (k' + 1)) j' =
              Nat.choose m j' * Nat.choose (m - j') (k' + 1) :=
          ih (by omega)
        have term2b :
            Nat.choose m (k' + 1) * Nat.choose (m - (k' + 1)) (j' + 1) =
              Nat.choose m (j' + 1) * Nat.choose (m - (j' + 1)) (k' + 1) := by
          by_cases hlt : (k' + 1) + (j' + 1) ≤ m
          · exact ih hlt
          · have h1 : m - (k' + 1) < j' + 1 := by omega
            have h2 : m - (j' + 1) < k' + 1 := by omega
            rw [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2, mul_zero, mul_zero]
        have hexp_k :
            Nat.choose (m - k') (j' + 1) =
              Nat.choose (m - (k' + 1)) j' + Nat.choose (m - (k' + 1)) (j' + 1) := by
          conv_lhs => rw [hmk_pos]
          exact Nat.choose_succ_succ (m - (k' + 1)) j'
        have hexp_j :
            Nat.choose (m - j') (k' + 1) =
              Nat.choose (m - (j' + 1)) k' + Nat.choose (m - (j' + 1)) (k' + 1) := by
          conv_lhs => rw [hmj_pos]
          exact Nat.choose_succ_succ (m - (j' + 1)) k'
        calc
          (Nat.choose m k' + Nat.choose m (k' + 1)) * Nat.choose (m - k') (j' + 1)
            = Nat.choose m k' * Nat.choose (m - k') (j' + 1) +
                Nat.choose m (k' + 1) * Nat.choose (m - k') (j' + 1) := Nat.add_mul _ _ _
          _ = Nat.choose m k' * Nat.choose (m - k') (j' + 1) +
                Nat.choose m (k' + 1) *
                  (Nat.choose (m - (k' + 1)) j' + Nat.choose (m - (k' + 1)) (j' + 1)) := by
              rw [hexp_k]
          _ = Nat.choose m k' * Nat.choose (m - k') (j' + 1) +
                (Nat.choose m (k' + 1) * Nat.choose (m - (k' + 1)) j' +
                  Nat.choose m (k' + 1) * Nat.choose (m - (k' + 1)) (j' + 1)) := by
              rw [Nat.mul_add]
          _ = Nat.choose m (j' + 1) * Nat.choose (m - (j' + 1)) k' +
                (Nat.choose m j' * Nat.choose (m - j') (k' + 1) +
                  Nat.choose m (j' + 1) * Nat.choose (m - (j' + 1)) (k' + 1)) := by
              rw [term1, term2a, term2b]
          _ = Nat.choose m j' * Nat.choose (m - j') (k' + 1) +
                (Nat.choose m (j' + 1) * Nat.choose (m - (j' + 1)) k' +
                  Nat.choose m (j' + 1) * Nat.choose (m - (j' + 1)) (k' + 1)) := by
              omega
          _ = Nat.choose m j' * Nat.choose (m - j') (k' + 1) +
                Nat.choose m (j' + 1) *
                  (Nat.choose (m - (j' + 1)) k' + Nat.choose (m - (j' + 1)) (k' + 1)) := by
              rw [← Nat.mul_add]
          _ = Nat.choose m j' * Nat.choose (m - j') (k' + 1) +
                Nat.choose m (j' + 1) * Nat.choose (m - j') (k' + 1) := by
              rw [← hexp_j]
          _ = (Nat.choose m j' + Nat.choose m (j' + 1)) * Nat.choose (m - j') (k' + 1) :=
              (Nat.add_mul _ _ _).symm

/-- Total zero-default lookup on `List ℚ`. -/
def ratListAt : List ℚ → ℕ → ℚ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, j + 1 => ratListAt xs j

private theorem ratListAt_append_left (xs : List ℚ) (y : ℚ) {j : ℕ} (hj : j < xs.length) :
    ratListAt (xs ++ [y]) j = ratListAt xs j := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons _ _ ih =>
    cases j with
    | zero => rfl
    | succ j' =>
      simp only [List.length_cons] at hj
      exact ih (by omega)

private theorem ratListAt_append_eq (xs : List ℚ) (y : ℚ) {n : ℕ} (hn : xs.length = n) :
    ratListAt (xs ++ [y]) n = y := by
  subst hn
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- `O(m²)` constructive table `[B_0, B_1, ..., B_m]` of rational Bernoulli numbers. -/
def bernoulliList : ℕ → List ℚ
  | 0 => [1]
  | k + 1 =>
    let prev := bernoulliList k
    let m := k + 1
    let s := intervalSum (fun j => (Nat.choose (m + 1) j : ℚ) * ratListAt prev j) 0 m
    prev ++ [-(1 / (((m + 1 : ℕ) : ℚ))) * s]

/-- Constructive rational Bernoulli number `B_m` (`B_0 = 1, B_1 = -1/2, B_2 = 1/6, ...`). -/
def bernoulliNum (m : ℕ) : ℚ :=
  ratListAt (bernoulliList m) m

private theorem bernoulliList_length (m : ℕ) : (bernoulliList m).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ k ih => simp [bernoulliList, ih]

private theorem ratListAt_bernoulliList {j m : ℕ} (hjm : j ≤ m) :
    ratListAt (bernoulliList m) j = bernoulliNum j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjm
  clear hjm
  induction d with
  | zero =>
    rw [Nat.add_zero]
    rfl
  | succ k ih =>
    have hassoc : j + (k + 1) = (j + k) + 1 := by omega
    rw [hassoc]
    unfold bernoulliList
    dsimp only
    rw [ratListAt_append_left _ _ (by rw [bernoulliList_length]; omega), ih]

@[simp]
theorem bernoulliNum_zero : bernoulliNum 0 = 1 := rfl

/-- Defining recurrence of `bernoulliNum m` for `m ≥ 1`. -/
theorem bernoulliNum_of_pos {m : ℕ} (hm : 1 ≤ m) :
    bernoulliNum m =
      -(1 / (((m + 1 : ℕ) : ℚ))) *
        intervalSum (fun j => (Nat.choose (m + 1) j : ℚ) * bernoulliNum j) 0 m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 1 k]
  conv_lhs => unfold bernoulliNum bernoulliList
  dsimp only
  rw [ratListAt_append_eq _ _ (bernoulliList_length k)]
  congr 1
  apply intervalSum_congr_local
  intro j _ hj
  rw [ratListAt_bernoulliList (by omega)]

theorem bernoulliNum_one : bernoulliNum 1 = -1 / 2 := by
  rw [bernoulliNum_of_pos (by decide), intervalSum_succ_right (Nat.le_refl 0), intervalSum_self]
  norm_num

theorem bernoulliNum_two : bernoulliNum 2 = 1 / 6 := by
  rw [bernoulliNum_of_pos (by decide),
      intervalSum_succ_right (by omega : 0 ≤ 1), intervalSum_succ_right (Nat.le_refl 0),
      intervalSum_self, bernoulliNum_zero, bernoulliNum_one]
  norm_num [Nat.choose]

theorem bernoulliNum_three : bernoulliNum 3 = 0 := by
  rw [bernoulliNum_of_pos (by decide),
      intervalSum_succ_right (by omega : 0 ≤ 2), intervalSum_succ_right (by omega : 0 ≤ 1),
      intervalSum_succ_right (Nat.le_refl 0), intervalSum_self,
      bernoulliNum_zero, bernoulliNum_one, bernoulliNum_two]
  norm_num [Nat.choose]

theorem bernoulliNum_four : bernoulliNum 4 = -1 / 30 := by
  rw [bernoulliNum_of_pos (by decide),
      intervalSum_succ_right (by omega : 0 ≤ 3), intervalSum_succ_right (by omega : 0 ≤ 2),
      intervalSum_succ_right (by omega : 0 ≤ 1), intervalSum_succ_right (Nat.le_refl 0),
      intervalSum_self, bernoulliNum_zero, bernoulliNum_one, bernoulliNum_two, bernoulliNum_three]
  norm_num [Nat.choose]


/-- **Fundamental Bernoulli Recurrence Identity**:
`∑_{j=0}^m C(m + 1, j) B_j = 1` if `m = 0`, and `0` for all `m ≥ 1`. -/
theorem sum_choose_mul_bernoulliNum (m : ℕ) :
    intervalSum (fun j => (Nat.choose (m + 1) j : ℚ) * bernoulliNum j) 0 (m + 1) =
      if m = 0 then 1 else 0 := by
  cases m with
  | zero =>
    rw [intervalSum_succ_right (Nat.le_refl 0), intervalSum_self]
    simp
  | succ k =>
    have hm_ne : k + 1 ≠ 0 := by omega
    simp only [hm_ne, ↓reduceIte]
    rw [intervalSum_succ_right (Nat.zero_le (k + 1)),
        choose_succ_self_nat (k + 1),
        bernoulliNum_of_pos (by omega : 1 ≤ k + 1)]
    have hne : (((k + 1 + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
    set S := intervalSum (fun j => (Nat.choose (k + 1 + 1) j : ℚ) * bernoulliNum j) 0 (k + 1)
    field_simp [hne]
    ring

/-! ### 2. Computable Bernoulli Polynomials & Faulhaber's Power-Sum Formula -/

/-- Rational evaluation of the `r`-th Bernoulli polynomial
`B_r(x) = ∑_{k=0}^r C(r, k) B_k x^{r - k}`. -/
def bernoulliPolyEval (r : ℕ) (x : ℚ) : ℚ :=
  intervalSum (fun k => (Nat.choose r k : ℚ) * bernoulliNum k * x ^ (r - k)) 0 (r + 1)

@[simp]
theorem bernoulliPolyEval_zero (x : ℚ) : bernoulliPolyEval 0 x = 1 := by
  unfold bernoulliPolyEval
  rw [intervalSum_succ_right (Nat.le_refl 0), intervalSum_self]
  simp

theorem bernoulliPolyEval_one (x : ℚ) : bernoulliPolyEval 1 x = x - 1 / 2 := by
  unfold bernoulliPolyEval
  rw [intervalSum_succ_right (by omega : 0 ≤ 1),
      intervalSum_succ_right (Nat.le_refl 0), intervalSum_self,
      bernoulliNum_zero, bernoulliNum_one]
  simp only [Nat.choose]
  ring

theorem bernoulliPolyEval_one_shift_sub (x : ℚ) :
    bernoulliPolyEval 1 (x + 1) - x = 1 / 2 := by
  rw [bernoulliPolyEval_one]
  ring

/-- Binomial expansion `(x + 1)^n = ∑_{j=0}^n C(n, j) x^j` over `ℚ`. -/
theorem add_one_pow_eq_intervalSum (x : ℚ) (n : ℕ) :
    (x + 1) ^ n = intervalSum (fun j => (Nat.choose n j : ℚ) * x ^ j) 0 (n + 1) := by
  induction n with
  | zero =>
    rw [pow_zero, intervalSum_succ_right (Nat.le_refl 0), intervalSum_self]
    simp
  | succ m ih =>
    rw [pow_succ, ih]
    have hmul :
        intervalSum (fun j => (Nat.choose m j : ℚ) * x ^ j) 0 (m + 1) * (x + 1) =
          intervalSum (fun j => (Nat.choose m j : ℚ) * x ^ (j + 1)) 0 (m + 1) +
            intervalSum (fun j => (Nat.choose m j : ℚ) * x ^ j) 0 (m + 1) := by
      have hx :
          intervalSum (fun j => (Nat.choose m j : ℚ) * x ^ j) 0 (m + 1) * x =
            intervalSum (fun j => (Nat.choose m j : ℚ) * x ^ (j + 1)) 0 (m + 1) := by
        rw [mul_comm, ← intervalSum_mul_const]
        apply intervalSum_congr_local
        intro j _ _
        rw [pow_succ]
        ring
      calc
        intervalSum (fun j => (Nat.choose m j : ℚ) * x ^ j) 0 (m + 1) * (x + 1)
          = intervalSum (fun j => (Nat.choose m j : ℚ) * x ^ j) 0 (m + 1) * x +
              intervalSum (fun j => (Nat.choose m j : ℚ) * x ^ j) 0 (m + 1) := by ring
        _ = _ := by rw [hx]
    have htop :
        intervalSum (fun j => (Nat.choose m j : ℚ) * x ^ (j + 1)) 0 (m + 1) =
          intervalSum (fun j => (Nat.choose m j : ℚ) * x ^ (j + 1)) 0 m + x ^ (m + 1) := by
      rw [intervalSum_succ_right (Nat.zero_le m), Nat.choose_self, Nat.cast_one, one_mul]
    have hbot :
        intervalSum (fun j => (Nat.choose m j : ℚ) * x ^ j) 0 (m + 1) =
          1 + intervalSum (fun j => (Nat.choose m (j + 1) : ℚ) * x ^ (j + 1)) 0 m := by
      rw [intervalSum_succ_left (Nat.zero_lt_succ m),
          ← intervalSum_shift_one (fun j => (Nat.choose m j : ℚ) * x ^ j) 0 m]
      simp
    have hmid :
        intervalSum (fun j => (Nat.choose m j : ℚ) * x ^ (j + 1)) 0 m +
            intervalSum (fun j => (Nat.choose m (j + 1) : ℚ) * x ^ (j + 1)) 0 m =
          intervalSum (fun j => (Nat.choose (m + 1) (j + 1) : ℚ) * x ^ (j + 1)) 0 m := by
      rw [← intervalSum_add_distrib]
      apply intervalSum_congr_local
      intro j _ _
      rw [Nat.choose_succ_succ]
      push_cast
      ring
    have hrhs :
        intervalSum (fun j => (Nat.choose (m + 1) j : ℚ) * x ^ j) 0 (m + 2) =
          1 + intervalSum (fun j => (Nat.choose (m + 1) (j + 1) : ℚ) * x ^ (j + 1)) 0 m +
            x ^ (m + 1) := by
      rw [intervalSum_succ_right (by omega : 0 ≤ m + 1),
          intervalSum_succ_left (Nat.zero_lt_succ m),
          ← intervalSum_shift_one (fun j => (Nat.choose (m + 1) j : ℚ) * x ^ j) 0 m,
          Nat.choose_self]
      simp [add_assoc]
    linarith [hmul, htop, hbot, hmid, hrhs]

theorem add_one_pow_sub_pow (x : ℚ) (m : ℕ) :
    (x + 1) ^ m - x ^ m = intervalSum (fun j => (Nat.choose m j : ℚ) * x ^ j) 0 m := by
  rw [add_one_pow_eq_intervalSum x m,
      intervalSum_succ_right (Nat.zero_le m),
      Nat.choose_self, Nat.cast_one, one_mul]
  ring

private theorem intervalSum_trunc_eq_ite {r k : ℕ} (hk : k ≤ r) (g : ℕ → ℚ) :
    intervalSum g 0 (r + 1 - k) =
      intervalSum (fun j => if k + j ≤ r then g j else 0) 0 (r + 1) := by
  rw [← intervalSum_add_adjacent (Nat.zero_le (r + 1 - k)) (by omega : r + 1 - k ≤ r + 1)
    (fun j => if k + j ≤ r then g j else 0)]
  have hhead :
      intervalSum (fun j => if k + j ≤ r then g j else 0) 0 (r + 1 - k) =
        intervalSum g 0 (r + 1 - k) := by
    apply intervalSum_congr_local
    intro j _ hj
    have hcond : k + j ≤ r := by omega
    simp [hcond]
  have htail :
      intervalSum (fun j => if k + j ≤ r then g j else 0) (r + 1 - k) (r + 1) = 0 := by
    apply intervalSum_eq_zero
    intro j hj _
    have hcond : ¬ (k + j ≤ r) := by omega
    simp [hcond]
  rw [hhead, htail, add_zero]

/-- **Fundamental Difference Theorem of Bernoulli Polynomials**:
`B_{r+1}(x + 1) - B_{r+1}(x) = (r + 1) x^r` for all `r : ℕ` and `x : ℚ`. -/
theorem bernoulliPolyEval_add_one_sub (r : ℕ) (x : ℚ) :
    bernoulliPolyEval (r + 1) (x + 1) - bernoulliPolyEval (r + 1) x =
      ((r + 1 : ℕ) : ℚ) * x ^ r := by
  unfold bernoulliPolyEval
  rw [intervalSum_succ_right (Nat.zero_le (r + 1)),
      intervalSum_succ_right (Nat.zero_le (r + 1))]
  have hlast_sub : r + 1 - (r + 1) = 0 := by omega
  rw [hlast_sub, pow_zero, pow_zero]
  have hdiff :
      (intervalSum
            (fun k => (Nat.choose (r + 1) k : ℚ) * bernoulliNum k * (x + 1) ^ (r + 1 - k))
            0 (r + 1) +
          (Nat.choose (r + 1) (r + 1) : ℚ) * bernoulliNum (r + 1) * 1) -
        (intervalSum
            (fun k => (Nat.choose (r + 1) k : ℚ) * bernoulliNum k * x ^ (r + 1 - k))
            0 (r + 1) +
          (Nat.choose (r + 1) (r + 1) : ℚ) * bernoulliNum (r + 1) * 1) =
        intervalSum
          (fun k =>
            (Nat.choose (r + 1) k : ℚ) * bernoulliNum k *
              ((x + 1) ^ (r + 1 - k) - x ^ (r + 1 - k)))
          0 (r + 1) := by
    have h1 :
        intervalSum
            (fun k => (Nat.choose (r + 1) k : ℚ) * bernoulliNum k * (x + 1) ^ (r + 1 - k))
            0 (r + 1) -
          intervalSum
            (fun k => (Nat.choose (r + 1) k : ℚ) * bernoulliNum k * x ^ (r + 1 - k))
            0 (r + 1) =
          intervalSum
            (fun k =>
              (Nat.choose (r + 1) k : ℚ) * bernoulliNum k *
                ((x + 1) ^ (r + 1 - k) - x ^ (r + 1 - k)))
            0 (r + 1) := by
      rw [← intervalSum_sub_eq]
      apply intervalSum_congr_local
      intro k _ _
      ring
    linarith [h1]
  rw [hdiff]
  have hrect :
      intervalSum
          (fun k =>
            (Nat.choose (r + 1) k : ℚ) * bernoulliNum k *
              ((x + 1) ^ (r + 1 - k) - x ^ (r + 1 - k)))
          0 (r + 1) =
        intervalSum
          (fun k =>
            intervalSum
              (fun j =>
                ((Nat.choose (r + 1) k : ℚ) * bernoulliNum k) *
                  (if k + j ≤ r then (Nat.choose (r + 1 - k) j : ℚ) * x ^ j else 0))
              0 (r + 1))
          0 (r + 1) := by
    apply intervalSum_congr_local
    intro k _ hk
    rw [add_one_pow_sub_pow x (r + 1 - k),
        intervalSum_trunc_eq_ite (by omega : k ≤ r),
        ← intervalSum_mul_const]
  rw [hrect, intervalSum_comm]
  have heval_j :
      intervalSum
          (fun j =>
            intervalSum
              (fun k =>
                ((Nat.choose (r + 1) k : ℚ) * bernoulliNum k) *
                  (if k + j ≤ r then (Nat.choose (r + 1 - k) j : ℚ) * x ^ j else 0))
              0 (r + 1))
          0 (r + 1) =
        intervalSum
          (fun j =>
            ((Nat.choose (r + 1) j : ℚ) * x ^ j) * (if r - j = 0 then 1 else 0))
          0 (r + 1) := by
    apply intervalSum_congr_local
    intro j _ hj
    have hswap_coef :
        intervalSum
            (fun k =>
              ((Nat.choose (r + 1) k : ℚ) * bernoulliNum k) *
                (if k + j ≤ r then (Nat.choose (r + 1 - k) j : ℚ) * x ^ j else 0))
            0 (r + 1) =
          ((Nat.choose (r + 1) j : ℚ) * x ^ j) *
            intervalSum
              (fun k =>
                if j + k ≤ r then (Nat.choose (r + 1 - j) k : ℚ) * bernoulliNum k else 0)
              0 (r + 1) := by
      rw [← intervalSum_mul_const]
      apply intervalSum_congr_local
      intro k _ _
      by_cases hkj : k + j ≤ r
      · have hjk : j + k ≤ r := by omega
        have htri :
            ((Nat.choose (r + 1) k : ℚ) * (Nat.choose (r + 1 - k) j : ℚ)) =
              (Nat.choose (r + 1) j : ℚ) * (Nat.choose (r + 1 - j) k : ℚ) := by
          exact_mod_cast choose_trinomial (by omega : k + j ≤ r + 1)
        simp only [hkj, hjk, ↓reduceIte]
        calc
          (Nat.choose (r + 1) k : ℚ) * bernoulliNum k *
              ((Nat.choose (r + 1 - k) j : ℚ) * x ^ j)
            = ((Nat.choose (r + 1) k : ℚ) * (Nat.choose (r + 1 - k) j : ℚ)) *
                (x ^ j * bernoulliNum k) := by ring
          _ = ((Nat.choose (r + 1) j : ℚ) * (Nat.choose (r + 1 - j) k : ℚ)) *
                (x ^ j * bernoulliNum k) := by rw [htri]
          _ = (Nat.choose (r + 1) j : ℚ) * x ^ j *
                ((Nat.choose (r + 1 - j) k : ℚ) * bernoulliNum k) := by ring
      · have hjk : ¬ (j + k ≤ r) := by omega
        simp [hkj, hjk]
    rw [hswap_coef, ← intervalSum_trunc_eq_ite (by omega : j ≤ r)]
    have hlen_sub : r + 1 - j = (r - j) + 1 := by omega
    rw [hlen_sub, sum_choose_mul_bernoulliNum (r - j)]
  rw [heval_j, intervalSum_succ_right (Nat.zero_le r)]
  have hzero_head :
      intervalSum
          (fun j => ((Nat.choose (r + 1) j : ℚ) * x ^ j) * (if r - j = 0 then 1 else 0))
          0 r = 0 := by
    apply intervalSum_eq_zero
    intro j _ hj
    have hne : r - j ≠ 0 := by omega
    simp [hne]
  rw [hzero_head, zero_add, Nat.sub_self, choose_succ_self_nat r]
  simp

/-- **Faulhaber's Power-Sum Formula**:
For all `a ≤ b` and `r : ℕ`,
`∑_{n=a}^{b-1} n^r = (B_{r+1}(b) - B_{r+1}(a)) / (r + 1)`. -/
theorem intervalSum_pow_eq_bernoulli {a b : ℕ} (hab : a ≤ b) (r : ℕ) :
    intervalSum (fun n => (n : ℚ) ^ r) a b =
      (bernoulliPolyEval (r + 1) (b : ℚ) - bernoulliPolyEval (r + 1) (a : ℚ)) /
        (((r + 1 : ℕ) : ℚ)) := by
  have hr0 : (((r + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
  have hterm :
      intervalSum (fun n => (n : ℚ) ^ r) a b =
        (1 / (((r + 1 : ℕ) : ℚ))) *
          intervalSum
            (fun n =>
              (-bernoulliPolyEval (r + 1) (n : ℚ)) -
                (-bernoulliPolyEval (r + 1) (((n + 1 : ℕ) : ℚ))))
            a b := by
    rw [← intervalSum_mul_const]
    apply intervalSum_congr_local
    intro n _ _
    have hc : (((n + 1 : ℕ) : ℚ)) = (n : ℚ) + 1 := by push_cast; ring
    have hdiff := bernoulliPolyEval_add_one_sub r (n : ℚ)
    rw [hc]
    have hneg :
        (-bernoulliPolyEval (r + 1) (n : ℚ)) - (-bernoulliPolyEval (r + 1) ((n : ℚ) + 1)) =
          bernoulliPolyEval (r + 1) ((n : ℚ) + 1) - bernoulliPolyEval (r + 1) (n : ℚ) := by
      ring
    rw [hneg, hdiff]
    field_simp [hr0]
  rw [hterm, intervalSum_sub_telescope hab (fun n => -bernoulliPolyEval (r + 1) (n : ℚ))]
  ring

/-! ### 3. Division-Free Bivariate Bernoulli Difference Quotient (`bernoulliDiffQuot`) -/

/-- Exact geometric difference factorization
`A^m - B^m = (A - B) * ∑_{j=0}^{m-1} A^j B^{m - 1 - j}` over `ℚ`. -/
theorem pow_sub_pow_eq_mul_intervalSum (A B : ℚ) (m : ℕ) :
    A ^ m - B ^ m = (A - B) * intervalSum (fun j => A ^ j * B ^ (m - 1 - j)) 0 m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, intervalSum_self, sub_self, mul_zero]
  | succ d ih =>
    rw [intervalSum_succ_right (Nat.zero_le d)]
    have hsub_last : d + 1 - 1 - d = 0 := by omega
    rw [hsub_last, pow_zero, mul_one]
    have hbody :
        intervalSum (fun j => A ^ j * B ^ (d + 1 - 1 - j)) 0 d =
          B * intervalSum (fun j => A ^ j * B ^ (d - 1 - j)) 0 d := by
      rw [← intervalSum_mul_const]
      apply intervalSum_congr_local
      intro j _ hj
      have hexp : d + 1 - 1 - j = (d - 1 - j) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hbody]
    calc
      A ^ (d + 1) - B ^ (d + 1)
        = B * (A ^ d - B ^ d) + (A - B) * A ^ d := by rw [pow_succ, pow_succ]; ring
      _ = B * ((A - B) * intervalSum (fun j => A ^ j * B ^ (d - 1 - j)) 0 d) +
            (A - B) * A ^ d := by rw [ih]
      _ = (A - B) * (B * intervalSum (fun j => A ^ j * B ^ (d - 1 - j)) 0 d + A ^ d) := by
          ring

private theorem intervalSum_rev (f : ℕ → ℚ) (m : ℕ) :
    intervalSum (fun j => f (m - 1 - j)) 0 m = intervalSum f 0 m := by
  induction m with
  | zero => simp [intervalSum_self]
  | succ d ih =>
    rw [intervalSum_succ_left (Nat.zero_lt_succ d),
        ← intervalSum_shift_one (fun j => f (d + 1 - 1 - j)) 0 d,
        intervalSum_succ_right (Nat.zero_le d)]
    have h0 : d + 1 - 1 - 0 = d := by omega
    have hbody :
        intervalSum (fun j => f (d + 1 - 1 - (j + 1))) 0 d =
          intervalSum (fun j => f (d - 1 - j)) 0 d := by
      apply intervalSum_congr_local
      intro j _ _
      congr 1
      omega
    rw [h0, hbody, ih, add_comm]

/-- **Symmetric Bivariate Bernoulli Difference-Quotient Polynomial (`Φ_r`)**:
`Φ_r(x, w) = (1 / (r + 1)) * `
`∑_{k=0}^r C(r + 1, k) B_k ∑_{j=0}^{r - k} (x + 1)^j (w + 1)^{r - k - j}`.
Defined algebraically over all `ℚ × ℚ` without division by `x - w`. -/
def bernoulliDiffQuot (r : ℕ) (x w : ℚ) : ℚ :=
  (1 / (((r + 1 : ℕ) : ℚ))) *
    intervalSum
      (fun k =>
        (Nat.choose (r + 1) k : ℚ) * bernoulliNum k *
          intervalSum (fun j => (x + 1) ^ j * (w + 1) ^ (r - k - j)) 0 (r - k + 1))
      0 (r + 1)

/-- **Exact Difference-Quotient Factorization**:
`(x - w) * Φ_r(x, w) = (B_{r+1}(x + 1) - B_{r+1}(w + 1)) / (r + 1)` for all `x, w : ℚ`. -/
theorem mul_sub_bernoulliDiffQuot (r : ℕ) (x w : ℚ) :
    (x - w) * bernoulliDiffQuot r x w =
      (bernoulliPolyEval (r + 1) (x + 1) - bernoulliPolyEval (r + 1) (w + 1)) /
        (((r + 1 : ℕ) : ℚ)) := by
  unfold bernoulliDiffQuot bernoulliPolyEval
  rw [intervalSum_succ_right (Nat.zero_le (r + 1)),
      intervalSum_succ_right (Nat.zero_le (r + 1))]
  have hlast : r + 1 - (r + 1) = 0 := by omega
  rw [hlast, pow_zero, pow_zero]
  have hrhs_sub :
      (intervalSum
            (fun k => (Nat.choose (r + 1) k : ℚ) * bernoulliNum k * (x + 1) ^ (r + 1 - k))
            0 (r + 1) +
          (Nat.choose (r + 1) (r + 1) : ℚ) * bernoulliNum (r + 1) * 1) -
        (intervalSum
            (fun k => (Nat.choose (r + 1) k : ℚ) * bernoulliNum k * (w + 1) ^ (r + 1 - k))
            0 (r + 1) +
          (Nat.choose (r + 1) (r + 1) : ℚ) * bernoulliNum (r + 1) * 1) =
        intervalSum
          (fun k =>
            (Nat.choose (r + 1) k : ℚ) * bernoulliNum k *
              ((x + 1) ^ (r + 1 - k) - (w + 1) ^ (r + 1 - k)))
          0 (r + 1) := by
    have h1 :
        intervalSum
            (fun k => (Nat.choose (r + 1) k : ℚ) * bernoulliNum k * (x + 1) ^ (r + 1 - k))
            0 (r + 1) -
          intervalSum
            (fun k => (Nat.choose (r + 1) k : ℚ) * bernoulliNum k * (w + 1) ^ (r + 1 - k))
            0 (r + 1) =
          intervalSum
            (fun k =>
              (Nat.choose (r + 1) k : ℚ) * bernoulliNum k *
                ((x + 1) ^ (r + 1 - k) - (w + 1) ^ (r + 1 - k)))
            0 (r + 1) := by
      rw [← intervalSum_sub_eq]
      apply intervalSum_congr_local
      intro k _ _
      ring
    linarith [h1]
  rw [hrhs_sub]
  have hsum_eq :
      (x - w) *
          intervalSum
            (fun k =>
              (Nat.choose (r + 1) k : ℚ) * bernoulliNum k *
                intervalSum (fun j => (x + 1) ^ j * (w + 1) ^ (r - k - j)) 0 (r - k + 1))
            0 (r + 1) =
        intervalSum
          (fun k =>
            (Nat.choose (r + 1) k : ℚ) * bernoulliNum k *
              ((x + 1) ^ (r + 1 - k) - (w + 1) ^ (r + 1 - k)))
          0 (r + 1) := by
    rw [← intervalSum_mul_const]
    apply intervalSum_congr_local
    intro k _ hk
    have hm1 : r + 1 - k = r - k + 1 := by omega
    have hm2 : r - k + 1 - 1 = r - k := by omega
    have hsub_xw : (x + 1) - (w + 1) = x - w := by ring
    have hpow := pow_sub_pow_eq_mul_intervalSum (x + 1) (w + 1) (r + 1 - k)
    rw [hm1, hm2, hsub_xw] at hpow
    calc
      (x - w) * ((Nat.choose (r + 1) k : ℚ) * bernoulliNum k *
          intervalSum (fun j => (x + 1) ^ j * (w + 1) ^ (r - k - j)) 0 (r - k + 1))
        = (Nat.choose (r + 1) k : ℚ) * bernoulliNum k *
            ((x - w) * intervalSum
              (fun j => (x + 1) ^ j * (w + 1) ^ (r - k - j)) 0 (r - k + 1)) := by
          ring
      _ = (Nat.choose (r + 1) k : ℚ) * bernoulliNum k *
            ((x + 1) ^ (r - k + 1) - (w + 1) ^ (r - k + 1)) := by rw [← hpow]
      _ = (Nat.choose (r + 1) k : ℚ) * bernoulliNum k *
            ((x + 1) ^ (r + 1 - k) - (w + 1) ^ (r + 1 - k)) := by rw [← hm1]
  calc
    (x - w) * ((1 / (((r + 1 : ℕ) : ℚ))) *
        intervalSum
          (fun k =>
            (Nat.choose (r + 1) k : ℚ) * bernoulliNum k *
              intervalSum (fun j => (x + 1) ^ j * (w + 1) ^ (r - k - j)) 0 (r - k + 1))
          0 (r + 1))
      = (1 / (((r + 1 : ℕ) : ℚ))) *
          ((x - w) *
            intervalSum
              (fun k =>
                (Nat.choose (r + 1) k : ℚ) * bernoulliNum k *
                  intervalSum (fun j => (x + 1) ^ j * (w + 1) ^ (r - k - j)) 0 (r - k + 1))
              0 (r + 1)) := by ring
    _ = (1 / (((r + 1 : ℕ) : ℚ))) *
          intervalSum
            (fun k =>
              (Nat.choose (r + 1) k : ℚ) * bernoulliNum k *
                ((x + 1) ^ (r + 1 - k) - (w + 1) ^ (r + 1 - k)))
            0 (r + 1) := by rw [hsum_eq]
    _ = _ := by ring

/-- **Cut-Interval Power Sum via `bernoulliDiffQuot`**:
For `w ≤ x` and `r : ℕ`, `∑_{n=w+1}^x n^r = (x - w) * Φ_r(x, w)`. -/
theorem intervalSum_pow_cut_eq_mul_bernoulliDiffQuot {w x : ℕ} (hwx : w ≤ x) (r : ℕ) :
    intervalSum (fun n => (n : ℚ) ^ r) (w + 1) (x + 1) =
      ((x : ℚ) - (w : ℚ)) * bernoulliDiffQuot r (x : ℚ) (w : ℚ) := by
  rw [intervalSum_pow_eq_bernoulli (by omega : w + 1 ≤ x + 1) r,
      mul_sub_bernoulliDiffQuot r (x : ℚ) (w : ℚ)]
  have hx1 : (((x + 1 : ℕ) : ℚ)) = (x : ℚ) + 1 := by push_cast; ring
  have hw1 : (((w + 1 : ℕ) : ℚ)) = (w : ℚ) + 1 := by push_cast; ring
  rw [hx1, hw1]

/-- **Symmetry of `bernoulliDiffQuot`**: `Φ_r(x, w) = Φ_r(w, x)` for all `x, w : ℚ`. -/
theorem bernoulliDiffQuot_symm (r : ℕ) (x w : ℚ) :
    bernoulliDiffQuot r x w = bernoulliDiffQuot r w x := by
  unfold bernoulliDiffQuot
  congr 1
  apply intervalSum_congr_local
  intro k _ hk
  congr 1
  rw [← intervalSum_rev (fun j => (x + 1) ^ j * (w + 1) ^ (r - k - j)) (r - k + 1)]
  apply intervalSum_congr_local
  intro j _ hj
  have h1 : (r - k + 1) - 1 - j = r - k - j := by omega
  have h2 : r - k - (r - k - j) = j := by omega
  rw [h1, h2, mul_comm]

/-- **Exact Diagonal Collapse**: `Φ_r(x, x) = B_r(x + 1)` for all `r : ℕ` and `x : ℚ`. -/
theorem bernoulliDiffQuot_diag (r : ℕ) (x : ℚ) :
    bernoulliDiffQuot r x x = bernoulliPolyEval r (x + 1) := by
  have hr0 : (((r + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
  unfold bernoulliDiffQuot bernoulliPolyEval
  have hinner :
      intervalSum
          (fun k =>
            (Nat.choose (r + 1) k : ℚ) * bernoulliNum k *
              intervalSum (fun j => (x + 1) ^ j * (x + 1) ^ (r - k - j)) 0 (r - k + 1))
          0 (r + 1) =
        (((r + 1 : ℕ) : ℚ)) *
          intervalSum
            (fun k => (Nat.choose r k : ℚ) * bernoulliNum k * (x + 1) ^ (r - k))
            0 (r + 1) := by
    rw [← intervalSum_mul_const]
    apply intervalSum_congr_local
    intro k _ hk
    have hconst_sum :
        intervalSum (fun j => (x + 1) ^ j * (x + 1) ^ (r - k - j)) 0 (r - k + 1) =
          (((r + 1 - k : ℕ) : ℚ)) * (x + 1) ^ (r - k) := by
      have hsame :
          intervalSum (fun j => (x + 1) ^ j * (x + 1) ^ (r - k - j)) 0 (r - k + 1) =
            intervalSum (fun _ => (x + 1) ^ (r - k)) 0 (r - k + 1) := by
        apply intervalSum_congr_local
        intro j _ hj
        rw [← pow_add]
        have hexp : j + (r - k - j) = r - k := by omega
        rw [hexp]
      rw [hsame, intervalSum_const (Nat.zero_le (r - k + 1)), Nat.sub_zero]
      have hlen : r - k + 1 = r + 1 - k := by omega
      rw [hlen]
    have habs :
        (((r + 1 - k : ℕ) : ℚ)) * (Nat.choose (r + 1) k : ℚ) =
          (((r + 1 : ℕ) : ℚ)) * (Nat.choose r k : ℚ) := by
      exact_mod_cast sub_mul_choose_eq (by omega : k ≤ r)
    rw [hconst_sum]
    calc
      (Nat.choose (r + 1) k : ℚ) * bernoulliNum k *
          ((((r + 1 - k : ℕ) : ℚ)) * (x + 1) ^ (r - k))
        = ((((r + 1 - k : ℕ) : ℚ)) * (Nat.choose (r + 1) k : ℚ)) *
            (bernoulliNum k * (x + 1) ^ (r - k)) := by ring
      _ = ((((r + 1 : ℕ) : ℚ)) * (Nat.choose r k : ℚ)) *
            (bernoulliNum k * (x + 1) ^ (r - k)) := by rw [habs]
      _ = (((r + 1 : ℕ) : ℚ)) *
            ((Nat.choose r k : ℚ) * bernoulliNum k * (x + 1) ^ (r - k)) := by ring
  rw [hinner]
  field_simp [hr0]

theorem bernoulliDiffQuot_one (x w : ℚ) :
    bernoulliDiffQuot 1 x w = (x + w + 1) / 2 := by
  unfold bernoulliDiffQuot
  rw [intervalSum_succ_right (by omega : 0 ≤ 1),
      intervalSum_succ_right (Nat.le_refl 0), intervalSum_self,
      bernoulliNum_zero, bernoulliNum_one]
  simp only [Nat.choose, intervalSum, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-! ### 4. Bivariate Monomial Orthogonality Transfer -/

private theorem doubleSum_mul_const (c d : ℕ) (C : ℚ) (H G : ℕ → ℕ → ℚ) :
    intervalSum (fun x => intervalSum (fun w => H x w * (C * G x w)) c d) c d =
      C * intervalSum (fun x => intervalSum (fun w => H x w * G x w) c d) c d := by
  rw [← intervalSum_mul_const]
  apply intervalSum_congr_local
  intro x _ _
  rw [← intervalSum_mul_const]
  apply intervalSum_congr_local
  intro w _ _
  ring

private theorem doubleSum_intervalSum_swap (c d m : ℕ) (H : ℕ → ℕ → ℚ) (F : ℕ → ℕ → ℕ → ℚ) :
    intervalSum
        (fun x => intervalSum (fun w => H x w * intervalSum (fun k => F k x w) 0 m) c d) c d =
      intervalSum
        (fun k => intervalSum (fun x => intervalSum (fun w => H x w * F k x w) c d) c d) 0 m := by
  have h1 :
      intervalSum
          (fun x => intervalSum (fun w => H x w * intervalSum (fun k => F k x w) 0 m) c d) c d =
        intervalSum
          (fun x => intervalSum (fun k => intervalSum (fun w => H x w * F k x w) c d) 0 m) c d := by
    apply intervalSum_congr_local
    intro x _ _
    have hw :
        intervalSum (fun w => H x w * intervalSum (fun k => F k x w) 0 m) c d =
          intervalSum (fun w => intervalSum (fun k => H x w * F k x w) 0 m) c d := by
      apply intervalSum_congr_local
      intro w _ _
      rw [← intervalSum_mul_const]
    rw [hw, intervalSum_comm]
  rw [h1, intervalSum_comm]

/-- If `H(x, w)` is orthogonal to `x^a w^b` for `a ≤ j, b ≤ l`, then `H(x, w)` is orthogonal
to `(x + 1)^j (w + 1)^l`. -/
theorem doubleSum_shifted_pow_eq_zero {c d j l : ℕ} {H : ℕ → ℕ → ℚ}
    (hMom : ∀ a b : ℕ, a ≤ j → b ≤ l →
      intervalSum
        (fun x => intervalSum (fun w => H x w * (x : ℚ) ^ a * (w : ℚ) ^ b) c d) c d = 0) :
    intervalSum
      (fun x => intervalSum (fun w => H x w * ((x : ℚ) + 1) ^ j * ((w : ℚ) + 1) ^ l) c d)
      c d = 0 := by
  have hexp_x :
      intervalSum
          (fun x => intervalSum (fun w => H x w * ((x : ℚ) + 1) ^ j * ((w : ℚ) + 1) ^ l) c d)
          c d =
        intervalSum
          (fun x =>
            intervalSum
              (fun w =>
                H x w *
                  intervalSum
                    (fun a => (Nat.choose j a : ℚ) * ((x : ℚ) ^ a * ((w : ℚ) + 1) ^ l))
                    0 (j + 1))
              c d)
          c d := by
    apply intervalSum_congr_local
    intro x _ _
    apply intervalSum_congr_local
    intro w _ _
    rw [add_one_pow_eq_intervalSum (x : ℚ) j]
    have hr :
        H x w * intervalSum (fun a => (Nat.choose j a : ℚ) * (x : ℚ) ^ a) 0 (j + 1) *
            ((w : ℚ) + 1) ^ l =
          H x w * (((w : ℚ) + 1) ^ l *
            intervalSum (fun a => (Nat.choose j a : ℚ) * (x : ℚ) ^ a) 0 (j + 1)) := by ring
    rw [hr, ← intervalSum_mul_const]
    congr 1
    apply intervalSum_congr_local
    intro a _ _
    ring
  rw [hexp_x, doubleSum_intervalSum_swap]
  apply intervalSum_eq_zero
  intro a _ ha
  rw [doubleSum_mul_const]
  suffices hb0 :
      intervalSum
        (fun x => intervalSum (fun w => H x w * ((x : ℚ) ^ a * ((w : ℚ) + 1) ^ l)) c d) c d = 0 by
    rw [hb0, mul_zero]
  have hexp_w :
      intervalSum
          (fun x => intervalSum (fun w => H x w * ((x : ℚ) ^ a * ((w : ℚ) + 1) ^ l)) c d) c d =
        intervalSum
          (fun x =>
            intervalSum
              (fun w =>
                H x w *
                  intervalSum (fun b => (Nat.choose l b : ℚ) * ((x : ℚ) ^ a * (w : ℚ) ^ b))
                    0 (l + 1))
              c d)
          c d := by
    apply intervalSum_congr_local
    intro x _ _
    apply intervalSum_congr_local
    intro w _ _
    rw [add_one_pow_eq_intervalSum (w : ℚ) l, ← intervalSum_mul_const]
    congr 1
    apply intervalSum_congr_local
    intro b _ _
    ring
  rw [hexp_w, doubleSum_intervalSum_swap]
  apply intervalSum_eq_zero
  intro b _ hb
  rw [doubleSum_mul_const]
  have hassoc_hw :
      intervalSum (fun x => intervalSum (fun w => H x w * ((x : ℚ) ^ a * (w : ℚ) ^ b)) c d) c d =
        intervalSum
          (fun x => intervalSum (fun w => H x w * (x : ℚ) ^ a * (w : ℚ) ^ b) c d) c d := by
    apply intervalSum_congr_local
    intro x _ _
    apply intervalSum_congr_local
    intro w _ _
    ring
  rw [hassoc_hw, hMom a b (by omega) (by omega), mul_zero]

/-- **Bivariate Moment Orthogonality Transfer to `Φ_r`**:
If `H(x, w)` is orthogonal on `[c, d)²` to all monomials `x^a w^b` of total degree `a + b ≤ r`,
then `∑_{x=c}^{d-1} ∑_{w=c}^{d-1} H(x, w) Φ_r(x, w) = 0`. -/
theorem doubleSum_bernoulliDiffQuot_eq_zero {c d r : ℕ} {H : ℕ → ℕ → ℚ}
    (hMom : ∀ a b : ℕ, a + b ≤ r →
      intervalSum
        (fun x => intervalSum (fun w => H x w * (x : ℚ) ^ a * (w : ℚ) ^ b) c d) c d = 0) :
    intervalSum
      (fun x => intervalSum
        (fun w => H x w * bernoulliDiffQuot r (x : ℚ) (w : ℚ)) c d)
      c d = 0 := by
  unfold bernoulliDiffQuot
  rw [doubleSum_mul_const, doubleSum_intervalSum_swap]
  suffices hk0 :
      intervalSum
        (fun k =>
          intervalSum
            (fun x =>
              intervalSum
                (fun w =>
                  H x w *
                    ((Nat.choose (r + 1) k : ℚ) * bernoulliNum k *
                      intervalSum (fun j => ((x : ℚ) + 1) ^ j * ((w : ℚ) + 1) ^ (r - k - j))
                        0 (r - k + 1)))
                c d)
            c d)
        0 (r + 1) = 0 by
    rw [hk0, mul_zero]
  apply intervalSum_eq_zero
  intro k _ hk
  rw [doubleSum_mul_const, doubleSum_intervalSum_swap]
  suffices hj0 :
      intervalSum
        (fun j =>
          intervalSum
            (fun x =>
              intervalSum
                (fun w => H x w * (((x : ℚ) + 1) ^ j * ((w : ℚ) + 1) ^ (r - k - j)))
                c d)
            c d)
        0 (r - k + 1) = 0 by
    rw [hj0, mul_zero]
  apply intervalSum_eq_zero
  intro j _ hj
  have hassoc_p :
      intervalSum
          (fun x =>
            intervalSum (fun w => H x w * (((x : ℚ) + 1) ^ j * ((w : ℚ) + 1) ^ (r - k - j))) c d)
          c d =
        intervalSum
          (fun x =>
            intervalSum (fun w => H x w * ((x : ℚ) + 1) ^ j * ((w : ℚ) + 1) ^ (r - k - j)) c d)
          c d := by
    apply intervalSum_congr_local
    intro x _ _
    apply intervalSum_congr_local
    intro w _ _
    ring
  rw [hassoc_p]
  exact doubleSum_shifted_pow_eq_zero fun a b ha hb => hMom a b (by omega)

end Horizon

end ConstructiveContinuum
