/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exterior Flux Operator, Hyperplane Rank Collapse, and Constructive Lemma A (`ExteriorFlux`)

File path: `ConstructiveContinuum/Horizon/ExteriorFlux.lean`

This file builds the purely constructive (`ℤ`/`ℚ`, `Real`-free, `Classical.choice`-free)
engine for the Horizon Trichotomy and Constructive Transcendence Criterion:
1. **Structural Finite Sums (`finSum`) & Horizon States (`HorizonVec M`)**: Zero `Fintype` or
   `Equiv.Perm` dependencies; `dotInt c w = ∑_{j=0}^M c_j w_j ∈ ℤ`.
2. **Constructive Exterior Flux (`exteriorFlux`, `Ω_M`)**: Self-contained Laplace cofactor
   determinant in `ℤ`, with closed formulas for `M = 0, 1, 2`.
3. **Choice-Free Hyperplane Rank Collapse (`exteriorFlux_eq_zero_of_ortho`)**: Proved via
   upper-triangular pairing on `swapAdjCol` and direct column-`0` substitution over `ℚ`.
4. **Constructive Lemma A Kernel (`persistent_flux_repels_hyperplane`)**: Integer discrete-gap
   rigidity (`|z| < 1 ↔ z = 0`) forces `1 ≤ |⟨c, w_B⟩|` infinitely often whenever `Ω_M ≠ 0`
   persists across arbitrarily deep horizons.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Horizon

/-! ### 1. Structural `Fin` Sums, Horizon Vectors, and Discrete Gap Rigidity -/

/-- Constructive sum over `Fin n` by structural recursion, requiring zero `Fintype` instances. -/
def finSum {R : Type*} [AddCommMonoid R] : {n : ℕ} → (Fin n → R) → R
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun j => f j.succ)

theorem finSum_zero {R : Type*} [AddCommMonoid R] :
    {n : ℕ} → finSum (fun _ : Fin n => (0 : R)) = 0
  | 0 => rfl
  | _ + 1 => by
    unfold finSum
    rw [zero_add, finSum_zero]

theorem finSum_congr {R : Type*} [AddCommMonoid R] {n : ℕ} {f g : Fin n → R}
    (h : ∀ i, f i = g i) : finSum f = finSum g :=
  congrArg finSum (funext h)

theorem finSum_eq_zero {R : Type*} [AddCommMonoid R] {n : ℕ} {f : Fin n → R}
    (h : ∀ i, f i = 0) : finSum f = 0 := by
  rw [finSum_congr h, finSum_zero]

theorem finSum_add {R : Type*} [AddCommMonoid R] :
    {n : ℕ} → (f g : Fin n → R) → finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => (add_zero 0).symm
  | _ + 1, f, g => by
    unfold finSum
    dsimp only
    rw [finSum_add (fun j => f j.succ) (fun j => g j.succ)]
    ac_rfl

theorem finSum_neg {R : Type*} [AddCommGroup R] :
    {n : ℕ} → (f : Fin n → R) → finSum (fun i => -f i) = -finSum f
  | 0, _ => neg_zero.symm
  | _ + 1, f => by
    unfold finSum
    dsimp only
    rw [finSum_neg (fun j => f j.succ), neg_add]

theorem finSum_mul_left {R : Type*} [Semiring R] :
    {n : ℕ} → (c : R) → (f : Fin n → R) → finSum (fun i => c * f i) = c * finSum f
  | 0, c, _ => (mul_zero c).symm
  | _ + 1, c, f => by
    unfold finSum
    dsimp only
    rw [finSum_mul_left c (fun j => f j.succ), mul_add]

theorem finSum_mul_right {R : Type*} [Semiring R] :
    {n : ℕ} → (f : Fin n → R) → (c : R) → finSum (fun i => f i * c) = finSum f * c
  | 0, _, c => (zero_mul c).symm
  | _ + 1, f, c => by
    unfold finSum
    dsimp only
    rw [finSum_mul_right (fun j => f j.succ) c, add_mul]

/-- Fubini interchange for nested `finSum`. -/
theorem finSum_comm {R : Type*} [AddCommMonoid R] :
    {m n : ℕ} → (F : Fin m → Fin n → R) →
    finSum (fun i => finSum (fun j => F i j)) = finSum (fun j => finSum (fun i => F i j))
  | 0, n, _ => (finSum_zero (R := R) (n := n)).symm
  | m + 1, _, F => by
    conv_lhs => unfold finSum
    rw [finSum_comm (fun (i : Fin m) j => F i.succ j), ← finSum_add]
    rfl

theorem finSum_one {R : Type*} [AddCommMonoid R] (f : Fin 1 → R) :
    finSum f = f 0 :=
  add_zero (f 0)

theorem finSum_two {R : Type*} [AddCommMonoid R] (f : Fin 2 → R) :
    finSum f = f 0 + f 1 := by
  change f 0 + (f 1 + 0) = f 0 + f 1
  rw [add_zero]

theorem finSum_three {R : Type*} [AddCommMonoid R] (f : Fin 3 → R) :
    finSum f = f 0 + f 1 + f 2 := by
  change f 0 + (f 1 + (f 2 + 0)) = f 0 + f 1 + f 2
  rw [add_zero, add_assoc]

theorem finSum_int_cast : {n : ℕ} → (f : Fin n → ℤ) →
    ((finSum f : ℤ) : ℚ) = finSum (fun i => (f i : ℚ))
  | 0, _ => rfl
  | _ + 1, f => by
    unfold finSum
    dsimp only
    rw [Int.cast_add, finSum_int_cast (fun j => f j.succ)]

/-- A degree-`M` shared-denominator horizon state `(w_0, w_1, ..., w_M) ∈ ℤ^{M+1}`. -/
abbrev HorizonVec (M : ℕ) : Type := Fin (M + 1) → ℤ

/-- Construct a `Fin 2 → α` tuple `(a₀, a₁)` without `OfNat` pattern matching. -/
def vec2 {α : Type*} (a₀ a₁ : α) : Fin 2 → α :=
  fun i => if i.val = 0 then a₀ else a₁

/-- Construct a `Fin 3 → α` tuple `(a₀, a₁, a₂)` without `OfNat` pattern matching. -/
def vec3 {α : Type*} (a₀ a₁ a₂ : α) : Fin 3 → α :=
  fun i => if i.val = 0 then a₀ else if i.val = 1 then a₁ else a₂

@[simp] theorem vec2_zero {α : Type*} (a₀ a₁ : α) : vec2 a₀ a₁ 0 = a₀ := rfl
@[simp] theorem vec2_one {α : Type*} (a₀ a₁ : α) : vec2 a₀ a₁ 1 = a₁ := rfl
@[simp] theorem vec3_zero {α : Type*} (a₀ a₁ a₂ : α) : vec3 a₀ a₁ a₂ 0 = a₀ := rfl
@[simp] theorem vec3_one {α : Type*} (a₀ a₁ a₂ : α) : vec3 a₀ a₁ a₂ 1 = a₁ := rfl
@[simp] theorem vec3_two {α : Type*} (a₀ a₁ a₂ : α) : vec3 a₀ a₁ a₂ 2 = a₂ := rfl

/-- Integer polynomial linear form `⟨c, w⟩ = ∑_{j=0}^{n-1} c_j * w_j ∈ ℤ`. -/
def dotInt {n : ℕ} (c w : Fin n → ℤ) : ℤ :=
  finSum fun j => c j * w j

/-- Rational inner product `⟨c, w⟩ = ∑_{j=0}^{n-1} c_j * w_j ∈ ℚ`. -/
def dotRat {n : ℕ} (c w : Fin n → ℚ) : ℚ :=
  finSum fun j => c j * w j

theorem dotInt_two (c w : Fin 2 → ℤ) :
    dotInt c w = c 0 * w 0 + c 1 * w 1 :=
  finSum_two _

theorem dotInt_three (c w : Fin 3 → ℤ) :
    dotInt c w = c 0 * w 0 + c 1 * w 1 + c 2 * w 2 :=
  finSum_three _

theorem dotRat_cast {n : ℕ} (c w : Fin n → ℤ) :
    dotRat (fun j => (c j : ℚ)) (fun j => (w j : ℚ)) = (dotInt c w : ℚ) := by
  unfold dotRat dotInt
  rw [finSum_int_cast]
  apply finSum_congr
  intro j
  exact (Int.cast_mul (c j) (w j)).symm

/-- Constructive witness that an integer coefficient vector `c` is non-zero. -/
def IsNonZeroVec {n : ℕ} (c : Fin n → ℤ) : Prop :=
  ∃ j : Fin n, c j ≠ 0

/-- **Integer Discrete Gap Rigidity**: `|z| < 1 → z = 0` in `ℤ` and when cast to `ℚ`. -/
theorem int_eq_zero_of_natAbs_lt_one {z : ℤ} (h : z.natAbs < 1) : z = 0 := by
  omega

theorem int_eq_zero_of_rat_abs_lt_one {z : ℤ} (h : |(z : ℚ)| < 1) : z = 0 := by
  by_cases hz : 0 ≤ z
  · have hpos : |(z : ℚ)| = (z : ℚ) := abs_of_nonneg (by exact_mod_cast hz)
    rw [hpos] at h
    have hlt : z < 1 := by exact_mod_cast h
    omega
  · have hneg : |(z : ℚ)| = -(z : ℚ) := abs_of_neg (by exact_mod_cast (by omega : z < 0))
    rw [hneg] at h
    have hgt : -1 < z := by
      have h2 : (-1 : ℚ) < (z : ℚ) := by linarith
      exact_mod_cast h2
    omega

/-! ### 2. Self-Contained Determinant (`ringDet`) and `exteriorFlux` -/

/-- Order-preserving index skip mapping `Fin n → Fin (n + 1)` omitting `r`. -/
def skipIdx {n : ℕ} (r : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < r.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem val_skipIdx {n : ℕ} (r : Fin (n + 1)) (i : Fin n) :
    (skipIdx r i).val = if i.val < r.val then i.val else i.val + 1 := by
  unfold skipIdx
  split <;> rfl

/-- Delete row `r` and column `0` to form an `n × n` submatrix (column-`0` Laplace minor). -/
def col0Minor {R : Type*} {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → R)
    (r : Fin (n + 1)) : Fin n → Fin n → R :=
  fun i j => A (skipIdx r i) j.succ

/-- Constructive Laplace determinant expanding along column `0` over any commutative ring `R`. -/
def ringDet {R : Type*} [CommRing R] : {n : ℕ} → (Fin n → Fin n → R) → R
  | 0, _ => 1
  | _ + 1, A =>
    finSum fun r => ((-1 : R) ^ r.val) * A r 0 * ringDet (col0Minor A r)

/-- **The Exterior Flux Operator `Ω_M`** (`exteriorFlux M W ∈ ℤ`):
Evaluates `w_0 ∧ w_1 ∧ ... ∧ w_M ∈ ⋀^{M+1} ℤ^{M+1} ≅ ℤ` for `M + 1` horizon vectors. -/
def exteriorFlux (M : ℕ) (W : Fin (M + 1) → HorizonVec M) : ℤ :=
  ringDet W

theorem exteriorFlux_zero (W : Fin 1 → HorizonVec 0) :
    exteriorFlux 0 W = W 0 0 := by
  unfold exteriorFlux ringDet
  rw [finSum_one]
  unfold ringDet
  simp

/-- Closed formula for `M = 1` (`2 × 2` Wronskian/Shoelace determinant):
`Ω_1(u, v) = u_0 v_1 - u_1 v_0`. -/
theorem exteriorFlux_one (W : Fin 2 → HorizonVec 1) :
    exteriorFlux 1 W = W 0 0 * W 1 1 - W 0 1 * W 1 0 := by
  unfold exteriorFlux ringDet
  rw [finSum_two]
  unfold ringDet
  rw [finSum_one, finSum_one]
  unfold ringDet col0Minor
  have s0 : skipIdx (0 : Fin 2) (0 : Fin 1) = 1 := rfl
  have s1 : skipIdx (1 : Fin 2) (0 : Fin 1) = 0 := rfl
  have c1 : (0 : Fin 1).succ = 1 := rfl
  rw [s0, s1, c1]
  change ((-1 : ℤ) ^ (0 : ℕ)) * W 0 0 * (((-1 : ℤ) ^ (0 : ℕ)) * W 1 1 * 1) +
    ((-1 : ℤ) ^ (1 : ℕ)) * W 1 0 * (((-1 : ℤ) ^ (0 : ℕ)) * W 0 1 * 1) =
    W 0 0 * W 1 1 - W 0 1 * W 1 0
  ring

/-- Closed formula for `M = 2` (`3 × 3` Sarrus exterior flux). -/
theorem exteriorFlux_two (W : Fin 3 → HorizonVec 2) :
    exteriorFlux 2 W =
      W 0 0 * (W 1 1 * W 2 2 - W 1 2 * W 2 1) -
      W 0 1 * (W 1 0 * W 2 2 - W 1 2 * W 2 0) +
      W 0 2 * (W 1 0 * W 2 1 - W 1 1 * W 2 0) := by
  unfold exteriorFlux ringDet
  rw [finSum_three]
  unfold ringDet
  rw [finSum_two, finSum_two, finSum_two]
  unfold ringDet
  rw [finSum_one, finSum_one, finSum_one, finSum_one, finSum_one, finSum_one]
  unfold ringDet col0Minor
  have h00 : skipIdx (0 : Fin 3) (0 : Fin 2) = 1 := rfl
  have h01 : skipIdx (0 : Fin 3) (1 : Fin 2) = 2 := rfl
  have h10 : skipIdx (1 : Fin 3) (0 : Fin 2) = 0 := rfl
  have h11 : skipIdx (1 : Fin 3) (1 : Fin 2) = 2 := rfl
  have h20 : skipIdx (2 : Fin 3) (0 : Fin 2) = 0 := rfl
  have h21 : skipIdx (2 : Fin 3) (1 : Fin 2) = 1 := rfl
  have k0 : skipIdx (0 : Fin 2) (0 : Fin 1) = 1 := rfl
  have k1 : skipIdx (1 : Fin 2) (0 : Fin 1) = 0 := rfl
  rw [k0, k1, h00, h01, h10, h11, h20, h21]
  change ((-1 : ℤ) ^ (0 : ℕ)) * W 0 0 *
      (((-1 : ℤ) ^ (0 : ℕ)) * W 1 1 * (((-1 : ℤ) ^ (0 : ℕ)) * W 2 2 * 1) +
       ((-1 : ℤ) ^ (1 : ℕ)) * W 2 1 * (((-1 : ℤ) ^ (0 : ℕ)) * W 1 2 * 1)) +
    ((-1 : ℤ) ^ (1 : ℕ)) * W 1 0 *
      (((-1 : ℤ) ^ (0 : ℕ)) * W 0 1 * (((-1 : ℤ) ^ (0 : ℕ)) * W 2 2 * 1) +
       ((-1 : ℤ) ^ (1 : ℕ)) * W 2 1 * (((-1 : ℤ) ^ (0 : ℕ)) * W 0 2 * 1)) +
    ((-1 : ℤ) ^ (2 : ℕ)) * W 2 0 *
      (((-1 : ℤ) ^ (0 : ℕ)) * W 0 1 * (((-1 : ℤ) ^ (0 : ℕ)) * W 1 2 * 1) +
       ((-1 : ℤ) ^ (1 : ℕ)) * W 1 1 * (((-1 : ℤ) ^ (0 : ℕ)) * W 0 2 * 1)) = _
  ring

/-- Casting `ringDet` from `ℤ` to `ℚ` commutes identically with entrywise casting. -/
theorem ringDet_int_cast : {n : ℕ} → (A : Fin n → Fin n → ℤ) →
    ((ringDet A : ℤ) : ℚ) = ringDet (fun i j => (A i j : ℚ))
  | 0, _ => by simp [ringDet]
  | _ + 1, A => by
    unfold ringDet
    rw [finSum_int_cast]
    apply finSum_congr
    intro r
    rw [Int.cast_mul, Int.cast_mul, ringDet_int_cast (col0Minor A r)]
    push_cast
    rfl

/-! ### 3. Upper-Triangular Pairing, Column Swap, and Choice-Free Hyperplane Collapse -/

private theorem cond_pos {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split
  · rfl
  · next hn => exact absurd h hn

private theorem cond_neg {α : Type*} {P : Prop} [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b := by
  split
  · next hp => exact absurd hp h
  · rfl

private theorem skip_skip_val_eq {r s i : ℕ} (hrs : r ≤ s) :
    (if (if i < s then i else i + 1) < r then
        (if i < s then i else i + 1)
     else
        (if i < s then i else i + 1) + 1) =
    (if (if i < r then i else i + 1) < s + 1 then
        (if i < r then i else i + 1)
     else
        (if i < r then i else i + 1) + 1) := by
  by_cases hir : i < r
  · have his : i < s := lt_of_lt_of_le hir hrs
    have his1 : i < s + 1 := by omega
    rw [cond_pos his, cond_pos hir, cond_pos his1]
  · by_cases his : i < s
    · have hi1s1 : i + 1 < s + 1 := by omega
      rw [cond_pos his, cond_neg hir, cond_pos hi1s1]
    · have hi1r : ¬(i + 1 < r) := by omega
      have hi1s1 : ¬(i + 1 < s + 1) := by omega
      rw [cond_neg his, cond_neg hi1r, cond_neg hir, cond_neg hi1s1]

private theorem sum_range_head {R : Type*} [AddCommMonoid R] (g : ℕ → R) (n : ℕ) :
    (Finset.range (n + 1)).sum g = g 0 + (Finset.range n).sum (fun k => g (k + 1)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ac_rfl

private theorem sum_range_neg {R : Type*} [AddCommGroup R] (n : ℕ) (g : ℕ → R) :
    (Finset.range n).sum (fun k => -g k) = -(Finset.range n).sum g := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, neg_add_rev, add_comm]

private theorem finSum_eq_sum_range {R : Type*} [AddCommMonoid R] :
    {n : ℕ} → (f : Fin n → R) → (g : ℕ → R) → (∀ i : Fin n, f i = g i.val) →
    finSum f = (Finset.range n).sum g
  | 0, _, _, _ => by simp [finSum]
  | n + 1, f, g, hfg => by
    unfold finSum
    rw [sum_range_head g n, hfg 0]
    congr 1
    exact finSum_eq_sum_range (fun j => f j.succ) (fun k => g (k + 1)) (fun j => hfg j.succ)

/-- **Off-Diagonal Rectangular-to-Triangular Pairing Identity**:
For any `F : ℕ → ℕ → R`, summing over `(r, s) ∈ [0, m + 1) × [0, m)` pairs `(r, s)` with
`(s + 1, r)` over the upper triangle `0 ≤ r ≤ s < m`. -/
private theorem double_range_sum_triangle {R : Type*} [AddCommMonoid R]
    (m : ℕ) (F : ℕ → ℕ → R) :
    (Finset.range (m + 1)).sum (fun r => (Finset.range m).sum (fun s => F r s)) =
      (Finset.range m).sum (fun s =>
        (Finset.range (s + 1)).sum (fun r => F r s + F (s + 1) r)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ (fun r => (Finset.range (k + 1)).sum (fun s => F r s)) (k + 1)]
    have hsplit :
        (Finset.range (k + 1)).sum (fun r => (Finset.range (k + 1)).sum (fun s => F r s)) =
          (Finset.range (k + 1)).sum (fun r => (Finset.range k).sum (fun s => F r s)) +
            (Finset.range (k + 1)).sum (fun r => F r k) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      exact Finset.sum_range_succ (fun s => F r s) k
    rw [hsplit, ih, add_assoc, ← Finset.sum_add_distrib,
        ← Finset.sum_range_succ
          (fun s => (Finset.range (s + 1)).sum (fun r => F r s + F (s + 1) r)) k]

/-- Swap adjacent columns `m` and `m + 1` (`m + 1 < n`) of an `n × n` matrix via plain `ite`. -/
def swapAdjCol {R : Type*} {n : ℕ} (m : ℕ) (hm : m + 1 < n) (A : Fin n → Fin n → R) :
    Fin n → Fin n → R :=
  fun i j =>
    if j.val = m then A i ⟨m + 1, hm⟩
    else if j.val = m + 1 then A i ⟨m, by omega⟩
    else A i j

/-- Two-column Laplace summand at row indices `(r, s)` with a single conjunctive guard. -/
private def twoColTerm {R : Type*} [CommRing R] {d : ℕ}
    (M : Fin (d + 2) → Fin (d + 2) → R) (r s : ℕ) : R :=
  if h : r < d + 2 ∧ s < d + 1 then
    ((-1 : R) ^ r) * M ⟨r, h.1⟩ 0 *
      (((-1 : R) ^ s) * M (skipIdx ⟨r, h.1⟩ ⟨s, h.2⟩) ⟨1, by omega⟩ *
        ringDet (col0Minor (col0Minor M ⟨r, h.1⟩) ⟨s, h.2⟩))
  else 0

private theorem twoColTerm_of_lt {R : Type*} [CommRing R] {d r s : ℕ}
    (M : Fin (d + 2) → Fin (d + 2) → R) (hr : r < d + 2) (hs : s < d + 1) :
    twoColTerm M r s =
      ((-1 : R) ^ r) * M ⟨r, hr⟩ 0 *
        (((-1 : R) ^ s) * M (skipIdx ⟨r, hr⟩ ⟨s, hs⟩) ⟨1, by omega⟩ *
          ringDet (col0Minor (col0Minor M ⟨r, hr⟩) ⟨s, hs⟩)) := by
  unfold twoColTerm
  split
  · rfl
  · next hn => exact absurd ⟨hr, hs⟩ hn

private theorem ringDet_eq_double_sum_twoColTerm {R : Type*} [CommRing R] {d : ℕ}
    (M : Fin (d + 2) → Fin (d + 2) → R) :
    ringDet M =
      (Finset.range (d + 2)).sum (fun r =>
        (Finset.range (d + 1)).sum (fun s => twoColTerm M r s)) := by
  conv_lhs => rw [ringDet]
  rw [finSum_eq_sum_range _
    (fun r => (Finset.range (d + 1)).sum (fun s => twoColTerm M r s))]
  intro rF
  have hr : rF.val < d + 2 := rF.isLt
  conv_lhs => rw [show ringDet (col0Minor M rF) =
    finSum (fun sF : Fin (d + 1) =>
      ((-1 : R) ^ sF.val) * (col0Minor M rF) sF 0 *
        ringDet (col0Minor (col0Minor M rF) sF)) from rfl]
  rw [finSum_eq_sum_range _
    (fun s => if hs : s < d + 1 then
      ((-1 : R) ^ s) * M (skipIdx rF ⟨s, hs⟩) ⟨1, by omega⟩ *
        ringDet (col0Minor (col0Minor M rF) ⟨s, hs⟩) else 0)]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs_mem
    have hs : s < d + 1 := Finset.mem_range.mp hs_mem
    rw [twoColTerm_of_lt M hr hs]
    have hr_eq : (⟨rF.val, hr⟩ : Fin (d + 2)) = rF := Fin.ext rfl
    rw [hr_eq]
    split
    · rfl
    · next hns => exact absurd hs hns
  · intro sF
    have hs : sF.val < d + 1 := sF.isLt
    split
    · have hs_eq : (⟨sF.val, hs⟩ : Fin (d + 1)) = sF := Fin.ext rfl
      rw [hs_eq]
      rfl
    · next hns => exact absurd hs hns

/-- Swapping columns `0` and `1` negates `ringDet`. -/
theorem ringDet_swapAdjCol_zero {R : Type*} [CommRing R] {d : ℕ}
    (hm : 0 + 1 < d + 2) (A : Fin (d + 2) → Fin (d + 2) → R) :
    ringDet (swapAdjCol 0 hm A) = -ringDet A := by
  rw [ringDet_eq_double_sum_twoColTerm (swapAdjCol 0 hm A),
      ringDet_eq_double_sum_twoColTerm A,
      double_range_sum_triangle (d + 1) (twoColTerm (swapAdjCol 0 hm A)),
      double_range_sum_triangle (d + 1) (twoColTerm A),
      ← sum_range_neg]
  apply Finset.sum_congr rfl
  intro s hs_mem
  have hs : s < d + 1 := Finset.mem_range.mp hs_mem
  rw [← sum_range_neg]
  apply Finset.sum_congr rfl
  intro r hr_mem
  have hrs : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
  have hr : r < d + 2 := by omega
  have hs1 : s + 1 < d + 2 := by omega
  have hr1 : r < d + 1 := by omega
  rw [twoColTerm_of_lt (swapAdjCol 0 hm A) hr hs,
      twoColTerm_of_lt (swapAdjCol 0 hm A) hs1 hr1,
      twoColTerm_of_lt A hr hs,
      twoColTerm_of_lt A hs1 hr1]
  have hskip1 : skipIdx ⟨r, hr⟩ ⟨s, hs⟩ = (⟨s + 1, hs1⟩ : Fin (d + 2)) := by
    apply Fin.ext
    rw [val_skipIdx]
    change (if s < r then s else s + 1) = s + 1
    exact cond_neg (by omega) s (s + 1)
  have hskip2 : skipIdx ⟨s + 1, hs1⟩ ⟨r, hr1⟩ = (⟨r, hr⟩ : Fin (d + 2)) := by
    apply Fin.ext
    rw [val_skipIdx]
    change (if r < s + 1 then r else r + 1) = r
    exact cond_pos (by omega) r (r + 1)
  have hsw0 : ∀ x : Fin (d + 2), swapAdjCol 0 hm A x 0 = A x ⟨1, by omega⟩ := fun _ => rfl
  have hsw1 : ∀ x : Fin (d + 2), swapAdjCol 0 hm A x ⟨1, by omega⟩ = A x 0 := fun _ => rfl
  have hmin_sw : ∀ (x : Fin (d + 2)) (y : Fin (d + 1)),
      col0Minor (col0Minor (swapAdjCol 0 hm A) x) y = col0Minor (col0Minor A x) y :=
    fun x y => by
      ext i j
      unfold col0Minor swapAdjCol
      have hj0 : (j.succ.succ).val ≠ 0 := by change j.val + 2 ≠ 0; omega
      have hj1 : (j.succ.succ).val ≠ 0 + 1 := by change j.val + 2 ≠ 1; omega
      rw [cond_neg hj0, cond_neg hj1]
  have hmin_eq : col0Minor (col0Minor A ⟨r, hr⟩) ⟨s, hs⟩ =
      col0Minor (col0Minor A ⟨s + 1, hs1⟩) ⟨r, hr1⟩ := by
    ext i j
    unfold col0Minor
    congr 1
    apply Fin.ext
    rw [val_skipIdx, val_skipIdx, val_skipIdx, val_skipIdx]
    exact skip_skip_val_eq hrs
  rw [hskip1, hskip2, hsw0, hsw0, hsw1, hsw1, hmin_sw, hmin_sw, hmin_eq, pow_succ (-1 : R) s]
  ring

/-- Swapping any adjacent columns `m` and `m + 1` (`m + 1 < n`) negates `ringDet`. -/
theorem ringDet_swapAdjCol {R : Type*} [CommRing R] :
    {n : ℕ} → (m : ℕ) → (hm : m + 1 < n) → (A : Fin n → Fin n → R) →
    ringDet (swapAdjCol m hm A) = -ringDet A
  | 0, _, hm, _ => absurd hm (by omega)
  | 1, _, hm, _ => absurd hm (by omega)
  | _ + 2, 0, hm, A => ringDet_swapAdjCol_zero hm A
  | d + 3, m' + 1, hm, A => by
    conv_lhs => rw [ringDet]
    conv_rhs => rw [ringDet]
    rw [← finSum_neg]
    apply finSum_congr
    intro r
    have hcol0 : swapAdjCol (m' + 1) hm A r 0 = A r 0 := by
      unfold swapAdjCol
      have h01 : (0 : Fin (d + 3)).val ≠ m' + 1 := by change 0 ≠ m' + 1; omega
      have h02 : (0 : Fin (d + 3)).val ≠ m' + 1 + 1 := by change 0 ≠ m' + 2; omega
      rw [cond_neg h01, cond_neg h02]
    have hm' : m' + 1 < d + 2 := by omega
    have hmin : col0Minor (swapAdjCol (m' + 1) hm A) r =
        swapAdjCol m' hm' (col0Minor A r) := by
      ext i j
      unfold col0Minor swapAdjCol
      have hjv : (j.succ).val = j.val + 1 := rfl
      by_cases h1 : j.val = m'
      · have hs1 : (j.succ).val = m' + 1 := by rw [hjv, h1]
        rw [cond_pos hs1, cond_pos h1]
        rfl
      · by_cases h2 : j.val = m' + 1
        · have hs_ne1 : (j.succ).val ≠ m' + 1 := by rw [hjv]; omega
          have hs2 : (j.succ).val = m' + 1 + 1 := by rw [hjv, h2]
          rw [cond_neg hs_ne1, cond_pos hs2, cond_neg h1, cond_pos h2]
          rfl
        · have hs_ne1 : (j.succ).val ≠ m' + 1 := by rw [hjv]; omega
          have hs_ne2 : (j.succ).val ≠ m' + 1 + 1 := by rw [hjv]; omega
          rw [cond_neg hs_ne1, cond_neg hs_ne2, cond_neg h1, cond_neg h2]
    rw [hcol0, hmin, ringDet_swapAdjCol m' hm' (col0Minor A r)]
    ring

/-- Over `ℚ`, if column `0` equals column `m + 1`, then `ringDet B = 0`. -/
theorem ringDet_rat_col0_eq_col {d : ℕ} :
    (m : ℕ) → (hm : m + 1 < d + 2) → (B : Fin (d + 2) → Fin (d + 2) → ℚ) →
    (∀ i, B i 0 = B i ⟨m + 1, hm⟩) → ringDet B = 0
  | 0, hm, B, hcol => by
    have hself : swapAdjCol 0 hm B = B := by
      ext i j
      unfold swapAdjCol
      split
      · next ha =>
        have hj0 : j = 0 := Fin.ext ha
        exact (hcol i).symm.trans (congrArg (B i) hj0.symm)
      · split
        · next hb =>
          have hj1 : j = ⟨1, hm⟩ := Fin.ext hb
          exact (hcol i).trans (congrArg (B i) hj1.symm)
        · rfl
    have hneg := ringDet_swapAdjCol 0 hm B
    rw [hself] at hneg
    linarith [hneg]
  | m' + 1, hm, B, hcol => by
    let B' := swapAdjCol (m' + 1) hm B
    have hneg : ringDet B' = -ringDet B := ringDet_swapAdjCol (m' + 1) hm B
    have hB'0 : ringDet B' = 0 := by
      apply ringDet_rat_col0_eq_col m' (by omega) B'
      intro i
      have hlhs : B' i 0 = B i 0 := by
        dsimp only [B']
        unfold swapAdjCol
        have h01 : (0 : Fin (d + 2)).val ≠ m' + 1 := by change 0 ≠ m' + 1; omega
        have h02 : (0 : Fin (d + 2)).val ≠ m' + 1 + 1 := by change 0 ≠ m' + 2; omega
        rw [cond_neg h01, cond_neg h02]
      have hrhs : B' i ⟨m' + 1, by omega⟩ = B i ⟨m' + 2, hm⟩ := by
        dsimp only [B']
        unfold swapAdjCol
        exact cond_pos rfl _ _
      rw [hlhs, hrhs]
      exact hcol i
    linarith [hneg, hB'0]

/-- Over `ℚ`, if a non-zero `c : Fin n → ℚ` annihilates every row of `A`, `ringDet A = 0`. -/
theorem ringDet_rat_eq_zero_of_ortho :
    {n : ℕ} → (A : Fin n → Fin n → ℚ) → (c : Fin n → ℚ) →
    (∃ p : Fin n, c p ≠ 0) → (∀ i : Fin n, dotRat c (A i) = 0) → ringDet A = 0
  | 0, _, _, ⟨p, _⟩, _ => Fin.elim0 p
  | n + 1, A, c, ⟨p, hp⟩, hortho => by
    by_cases hc0 : c 0 = 0
    · have hp_pos : 0 < p.val := by
        rcases Nat.eq_zero_or_pos p.val with hp0 | hpos
        · exfalso
          have hpeq : p = 0 := Fin.ext hp0
          rw [hpeq] at hp
          exact hp hc0
        · exact hpos
      let k₀ : Fin n := ⟨p.val - 1, by have hlt := p.isLt; omega⟩
      have hk₀_eq : k₀.succ = p := Fin.ext (by dsimp only [k₀, Fin.val_succ]; omega)
      have hck₀ : c k₀.succ ≠ 0 := by rw [hk₀_eq]; exact hp
      conv_lhs => rw [ringDet]
      apply finSum_eq_zero
      intro r
      have hmin0 : ringDet (col0Minor A r) = 0 := by
        apply ringDet_rat_eq_zero_of_ortho (col0Minor A r) (fun k => c k.succ) ⟨k₀, hck₀⟩
        intro i
        have hrow := hortho (skipIdx r i)
        unfold dotRat at hrow ⊢
        unfold finSum at hrow
        dsimp only at hrow
        rw [hc0, zero_mul, zero_add] at hrow
        exact hrow
      rw [hmin0, mul_zero]
    · rcases n with _ | d
      · have h0 := hortho 0
        unfold dotRat at h0
        rw [finSum_one] at h0
        have ha0 : A 0 0 = 0 := (mul_eq_zero.mp h0).resolve_left hc0
        conv_lhs => rw [ringDet]
        rw [finSum_one, ha0, mul_zero, zero_mul]
      · have hAr0 : ∀ r : Fin (d + 2),
            A r 0 = finSum (fun k : Fin (d + 1) => (-(c k.succ / c 0)) * A r k.succ) := by
          intro r
          have hrow := hortho r
          unfold dotRat at hrow
          conv at hrow => lhs; unfold finSum
          dsimp only at hrow
          have hmul : c 0 * finSum (fun k : Fin (d + 1) => (-(c k.succ / c 0)) * A r k.succ) =
              -finSum (fun k : Fin (d + 1) => c k.succ * A r k.succ) := by
            rw [← finSum_mul_left, ← finSum_neg]
            apply finSum_congr
            intro k
            calc
              c 0 * (-(c k.succ / c 0) * A r k.succ)
                = -(c 0 * (c k.succ / c 0)) * A r k.succ := by ring
              _ = -(c k.succ) * A r k.succ := by rw [mul_div_cancel₀ _ hc0]
              _ = -(c k.succ * A r k.succ) := by ring
          have h1 : c 0 * A r 0 = -finSum (fun k : Fin (d + 1) => c k.succ * A r k.succ) := by
            linarith [hrow]
          have hdiff :
              c 0 * (A r 0 - finSum (fun k : Fin (d + 1) => (-(c k.succ / c 0)) * A r k.succ)) =
                0 := by
            rw [mul_sub, h1, hmul, sub_self]
          rcases mul_eq_zero.mp hdiff with h0 | hsub
          · exact absurd h0 hc0
          · linarith [hsub]
        conv_lhs => rw [ringDet]
        have hrew :
            (fun r : Fin (d + 2) => ((-1 : ℚ) ^ r.val) * A r 0 * ringDet (col0Minor A r)) =
            (fun r : Fin (d + 2) => finSum fun k : Fin (d + 1) =>
              (-(c k.succ / c 0)) *
                (((-1 : ℚ) ^ r.val) * A r k.succ * ringDet (col0Minor A r))) := by
          ext r
          rw [hAr0 r, ← finSum_mul_left, ← finSum_mul_right]
          apply finSum_congr
          intro k
          ring
        rw [hrew, finSum_comm]
        apply finSum_eq_zero
        intro k
        rw [finSum_mul_left]
        let B_k : Fin (d + 2) → Fin (d + 2) → ℚ :=
          fun i j => if j.val = 0 then A i k.succ else A i j
        have hBk_eq :
            finSum (fun r : Fin (d + 2) =>
              ((-1 : ℚ) ^ r.val) * A r k.succ * ringDet (col0Minor A r)) = ringDet B_k := by
          conv_rhs => rw [ringDet]
          apply finSum_congr
          intro r
          have hb0 : B_k r 0 = A r k.succ := rfl
          have hmin : col0Minor B_k r = col0Minor A r := by
            ext i j
            unfold col0Minor B_k
            have hj0 : (j.succ).val ≠ 0 := by change j.val + 1 ≠ 0; omega
            exact cond_neg hj0 _ _
          rw [hb0, hmin]
        have hBk_zero : ringDet B_k = 0 := by
          apply ringDet_rat_col0_eq_col k.val (by have hk := k.isLt; omega) B_k
          intro i
          have hlhs : B_k i 0 = A i k.succ := rfl
          have hrhs : B_k i ⟨k.val + 1, by have hk := k.isLt; omega⟩ = A i k.succ := by
            dsimp only [B_k]
            have hne : (⟨k.val + 1, by have hk := k.isLt; omega⟩ : Fin (d + 2)).val ≠ 0 := by
              change k.val + 1 ≠ 0
              omega
            exact cond_neg hne _ _
          rw [hlhs, hrhs]
        rw [hBk_eq, hBk_zero, mul_zero]

/-- **Choice-Free Hyperplane Rank Collapse Theorem**:
If a non-zero integer coefficient vector `c ∈ ℤ^{M+1} \ {0}` satisfies `⟨c, W_i⟩ = 0`
for all `0 ≤ i ≤ M`, then the exterior flux collapses identically: `Ω_M(W) = 0`. -/
theorem exteriorFlux_eq_zero_of_ortho {M : ℕ} (W : Fin (M + 1) → HorizonVec M)
    (c : HorizonVec M) (hc : IsNonZeroVec c)
    (hortho : ∀ i : Fin (M + 1), dotInt c (W i) = 0) :
    exteriorFlux M W = 0 := by
  rcases hc with ⟨p, hp⟩
  have hcast : ((exteriorFlux M W : ℤ) : ℚ) = 0 := by
    unfold exteriorFlux
    rw [ringDet_int_cast]
    apply ringDet_rat_eq_zero_of_ortho
      (fun i j => (W i j : ℚ))
      (fun j => (c j : ℚ))
      ⟨p, Int.cast_ne_zero.mpr hp⟩
    intro i
    rw [dotRat_cast, hortho i, Int.cast_zero]
  exact_mod_cast hcast

/-! ### 4. Constructive Lemma A Kernel: Discrete Gap Lock & Hyperplane Repulsion -/

/-- Sample `M + 1` horizon vectors along a budget index tuple `B : Fin (M + 1) → ℕ`. -/
def sampleHorizons {M : ℕ} (w : ℕ → HorizonVec M) (B : Fin (M + 1) → ℕ) :
    Fin (M + 1) → HorizonVec M :=
  fun i => w (B i)

/-- Monotonicity of a finite horizon tuple `B : Fin (M + 1) → ℕ` (requiring zero `Preorder`). -/
def IsMonotoneTuple {M : ℕ} (B : Fin (M + 1) → ℕ) : Prop :=
  ∀ i j : Fin (M + 1), i.val ≤ j.val → B i ≤ B j

/-- Strict growth of a finite horizon tuple `B_min ≤ B_0 < B_1 < ... < B_M`. -/
def IsStrictlyIncreasingFrom {M : ℕ} (B_min : ℕ) (B : Fin (M + 1) → ℕ) : Prop :=
  B_min ≤ B 0 ∧ ∀ i j : Fin (M + 1), i.val < j.val → B i < B j

theorem IsStrictlyIncreasingFrom.toMonotone {M B_min : ℕ} {B : Fin (M + 1) → ℕ}
    (h : IsStrictlyIncreasingFrom B_min B) : IsMonotoneTuple B := by
  intro i j hij
  rcases eq_or_lt_of_le hij with heq | hlt
  · have hij_eq : i = j := Fin.ext heq
    rw [hij_eq]
  · exact Nat.le_of_lt (h.2 i j hlt)

/-- **Discrete Gap Hyperplane Lock**:
If an integer vector `c ≠ 0` satisfies `|⟨c, w_B⟩| < 1` for all `B ≥ B_c`, then
`⟨c, w_B⟩ = 0` identically for all `B ≥ B_c`, and every exterior flux `Ω_M` sampled above
`B_c` collapses identically to `0`. -/
theorem discrete_gap_hyperplane_lock {M : ℕ} (w : ℕ → HorizonVec M)
    (c : HorizonVec M) (hc : IsNonZeroVec c) (B_c : ℕ)
    (hsmall : ∀ B ≥ B_c, (dotInt c (w B)).natAbs < 1) :
    (∀ B ≥ B_c, dotInt c (w B) = 0) ∧
    (∀ B_seq : Fin (M + 1) → ℕ, B_c ≤ B_seq 0 → IsMonotoneTuple B_seq →
      exteriorFlux M (sampleHorizons w B_seq) = 0) := by
  have hexact : ∀ B ≥ B_c, dotInt c (w B) = 0 := fun B hB =>
    int_eq_zero_of_natAbs_lt_one (hsmall B hB)
  refine ⟨hexact, fun B_seq hB0 hmono => ?_⟩
  apply exteriorFlux_eq_zero_of_ortho _ c hc
  intro i
  apply hexact (B_seq i)
  exact le_trans hB0 (hmono 0 i (Nat.zero_le i.val))

/-- **Persistent Exterior Flux Predicate (`HasPersistentFlux M w`)**:
For every threshold `B_min : ℕ`, there exist strictly increasing horizons
`B_min ≤ B_0 < B_1 < ... < B_M` with non-vanishing exterior flux `Ω_M ≠ 0`. -/
def HasPersistentFlux (M : ℕ) (w : ℕ → HorizonVec M) : Prop :=
  ∀ B_min : ℕ, ∃ B_seq : Fin (M + 1) → ℕ,
    IsStrictlyIncreasingFrom B_min B_seq ∧
    exteriorFlux M (sampleHorizons w B_seq) ≠ 0

/-- **Constructive Lemma A Kernel (Hyperplane Repulsion Theorem)**:
If `w : ℕ → HorizonVec M` sustains `HasPersistentFlux M w`, then for **every** non-zero
integer polynomial vector `c ∈ ℤ^{M+1} \ {0}` and every threshold `N₀ : ℕ`, there exists
`B ≥ N₀` where the integer evaluation is repelled across the discrete gap:
`1 ≤ |⟨c, w_B⟩|` (`⟨c, w_B⟩ ≠ 0`). -/
theorem persistent_flux_repels_hyperplane {M : ℕ} {w : ℕ → HorizonVec M}
    (hflux : HasPersistentFlux M w) (c : HorizonVec M) (hc : IsNonZeroVec c) (N₀ : ℕ) :
    ∃ B ≥ N₀, 1 ≤ (dotInt c (w B)).natAbs := by
  obtain ⟨B_seq, hinc, hne⟩ := hflux N₀
  have hmono := hinc.toMonotone
  have hexists_i : ∃ i : Fin (M + 1), dotInt c (w (B_seq i)) ≠ 0 := by
    by_contra hall_not
    have hall_zero : ∀ i : Fin (M + 1), dotInt c (w (B_seq i)) = 0 := fun i =>
      Decidable.byContradiction fun hnz => hall_not ⟨i, hnz⟩
    exact hne (exteriorFlux_eq_zero_of_ortho (sampleHorizons w B_seq) c hc hall_zero)
  rcases hexists_i with ⟨i, hnz⟩
  refine ⟨B_seq i, le_trans hinc.1 (hmono 0 i (Nat.zero_le i.val)), ?_⟩
  omega

end Horizon

end ConstructiveContinuum
