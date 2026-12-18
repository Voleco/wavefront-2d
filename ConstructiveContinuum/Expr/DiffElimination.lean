/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Expr.WavefrontFingerprints
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computable Multivariate Difference Elimination (`DiffElimination`)

File path: `ConstructiveContinuum/Expr/DiffElimination.lean`

Fifth layer of the computable expression-algebra engine (`ConstructiveContinuum/Expr/`),
implementing the discrete **Kolchin--Ostrowski Difference Elimination Theorem** strictly without
`noncomputable`, `grlex` orderings, or `Classical.choice`:

1. **Computable Multi-Indices (`monomsEq`, `monomsLe`, `subMonoms`)**:
   Duplicate-free enumeration of exponent tuples `α ∈ ℕ^m` with exact/bounded total degree and
   closed-form multivariate binomial expansion over `ℚ` and `QRatFunc`.
2. **Difference-Twisted Polynomial Operator (`sigmaPoly`)**:
   Maps `P(B, Y)` to `P(B + 1, Y + f(B))` via binomial coefficients, reducing top homogeneous
   terms (`|β| = D`) to `(P β).shift` and sub-leading terms (`|β| = D - 1`) to exact linear
   combinations of step generators `f_i`.
3. **Strong `(D, countNonzero)` Elimination (`alg_indep_of_cohom_indep_ratFunc` / `_poly`)**:
   Proves that cohomological linear independence of `{f_i}` modulo `QRatFunc.delta` implies
   complete vanishing of any polynomial in `ℚ(B)[Y_0, ..., Y_{m-1}]` (or `ℚ[B][Y_0, ..., Y_{m-1}]`)
   that vanishes on `(B, seq_0(B), ..., seq_{m-1}(B))` for all sufficiently large `B`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Expr

/-! ### 1. Self-Contained List Sums, Ranges, and Binomial Coefficients -/

/-- Polymorphic computable sum over a list (`ℚ` or `QRatFunc`). -/
def listSum [AddCommMonoid M] (g : α → M) : List α → M
  | [] => 0
  | x :: xs => g x + listSum g xs

@[simp] theorem listSum_nil [AddCommMonoid M] (g : α → M) : listSum g [] = 0 := rfl
@[simp] theorem listSum_cons [AddCommMonoid M] (g : α → M) (x : α) (xs : List α) :
    listSum g (x :: xs) = g x + listSum g xs := rfl

theorem listSum_append [AddCommMonoid M] (g : α → M) (xs ys : List α) :
    listSum g (xs ++ ys) = listSum g xs + listSum g ys := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih, _root_.add_assoc]

theorem listSum_map [AddCommMonoid M] (g : β → M) (h : α → β) (xs : List α) :
    listSum g (xs.map h) = listSum (fun x => g (h x)) xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem listSum_congr [AddCommMonoid M] {f g : α → M} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : listSum f xs = listSum g xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [listSum_cons]
    rw [h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem a hx)]

theorem listSum_eq_zero_of_zero [AddCommMonoid M] {g : α → M} {xs : List α}
    (h : ∀ x ∈ xs, g x = 0) : listSum g xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp [h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem a hx)]

theorem listSum_add_distrib [AddCommMonoid M] (f g : α → M) (xs : List α) :
    listSum (fun x => f x + g x) xs = listSum f xs + listSum g xs := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [listSum_cons, ih]
    ac_rfl

theorem listSum_sub_distrib [AddCommGroup G] (f g : α → G) (xs : List α) :
    listSum (fun x => f x - g x) xs = listSum f xs - listSum g xs := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [listSum_cons, listSum_cons, listSum_cons, ih]
    simp only [sub_eq_add_neg, neg_add]
    ac_rfl

theorem listSum_mul_left [CommSemiring R] (c : R) (g : α → R) (xs : List α) :
    c * listSum g xs = listSum (fun x => c * g x) xs := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [_root_.left_distrib, ih]

theorem listSum_mul_right [CommSemiring R] (g : α → R) (c : R) (xs : List α) :
    listSum g xs * c = listSum (fun x => g x * c) xs := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [_root_.right_distrib, ih]

theorem listSum_swap [AddCommMonoid M] (xs : List α) (ys : List β) (h : α → β → M) :
    listSum (fun x => listSum (fun y => h x y) ys) xs =
      listSum (fun y => listSum (fun x => h x y) xs) ys := by
  induction xs with
  | nil =>
    symm
    exact listSum_eq_zero_of_zero fun _ _ => rfl
  | cons a rest ih =>
    simp only [listSum_cons, ih, ← listSum_add_distrib]

/-- Remove first occurrence of `a` from a list (for bijection/sublist reindexing). -/
private def eraseOne [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | y :: ys => if a = y then ys else y :: eraseOne a ys

private theorem eraseOne_spec [DecidableEq α] [AddCommMonoid M] (g : α → M)
    {a : α} {ys : List α} (hnd : ys.Nodup) (hmem : a ∈ ys) :
    listSum g ys = g a + listSum g (eraseOne a ys) ∧
      (eraseOne a ys).Nodup ∧
      ∀ z, z ∈ eraseOne a ys ↔ z ∈ ys ∧ z ≠ a := by
  induction ys with
  | nil => simp at hmem
  | cons y rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hy_not, hnd_rest⟩
    unfold eraseOne
    by_cases hay : a = y
    · subst hay
      simp only [↓reduceIte, listSum_cons, true_and]
      refine ⟨hnd_rest, fun z => ⟨fun hz => ⟨List.mem_cons_of_mem a hz, ?_⟩, ?_⟩⟩
      · intro hza; subst hza; exact hy_not hz
      · rintro ⟨hz_cons, hzne⟩
        rcases List.mem_cons.mp hz_cons with rfl | hz
        · exact absurd rfl hzne
        · exact hz
    · have ha_rest : a ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact absurd rfl hay
        · exact h
      obtain ⟨hsum, hnd_e, hmem_e⟩ := ih hnd_rest ha_rest
      simp only [hay, ↓reduceIte, listSum_cons]
      refine ⟨?_, ?_, ?_⟩
      · rw [hsum]; ac_rfl
      · rw [List.nodup_cons]
        refine ⟨fun hy_e => hy_not ((hmem_e y).mp hy_e).1, hnd_e⟩
      · intro z
        simp only [List.mem_cons, hmem_e]
        constructor
        · rintro (rfl | ⟨hz, hza⟩)
          · exact ⟨Or.inl rfl, Ne.symm hay⟩
          · exact ⟨Or.inr hz, hza⟩
        · rintro ⟨rfl | hz, hza⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hz, hza⟩

set_option linter.unusedDecidableInType false in
/-- Reindex a duplicate-free sum onto a larger duplicate-free list where extra elements vanish. -/
theorem listSum_eq_of_mem_iff [DecidableEq α] [AddCommMonoid M] (g : α → M)
    {xs ys : List α} (hnd_x : xs.Nodup) (hnd_y : ys.Nodup)
    (hsub : ∀ z, z ∈ xs → z ∈ ys)
    (hzero : ∀ z ∈ ys, z ∉ xs → g z = 0) :
    listSum g xs = listSum g ys := by
  induction xs generalizing ys with
  | nil =>
    symm
    exact listSum_eq_zero_of_zero fun z hz => hzero z hz (by simp)
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd_x
    rcases hnd_x with ⟨ha_not, hnd_rest⟩
    obtain ⟨hsum_y, hnd_e, hmem_e⟩ := eraseOne_spec g hnd_y (hsub a List.mem_cons_self)
    rw [listSum_cons, hsum_y]
    congr 1
    apply ih hnd_rest hnd_e
    · intro z hz
      exact (hmem_e z).mpr ⟨hsub z (List.mem_cons_of_mem a hz),
        fun hza => ha_not (hza ▸ hz)⟩
    · intro z hz hz_not
      obtain ⟨hzy, hza⟩ := (hmem_e z).mp hz
      apply hzero z hzy
      intro hz_cons
      rcases List.mem_cons.mp hz_cons with rfl | hzr
      · exact hza rfl
      · exact hz_not hzr

private theorem nodup_append_disj {xs ys : List α} (hx : xs.Nodup) (hy : ys.Nodup)
    (hdisj : ∀ z, z ∈ xs → z ∈ ys → False) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => simpa using hy
  | cons a rest ih =>
    rw [List.nodup_cons] at hx
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
    refine ⟨⟨hx.1, fun hay => hdisj a List.mem_cons_self hay⟩,
      ih hx.2 fun z hz hyz => hdisj z (List.mem_cons_of_mem a hz) hyz⟩

private theorem nodup_map_inj {f : α → β} {xs : List α} (hx : xs.Nodup)
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hx
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hx.2 fun x hx' y hy' hxy =>
      hinj x (List.mem_cons_of_mem a hx') y (List.mem_cons_of_mem a hy') hxy⟩
    rintro ⟨b, hb, hba⟩
    have hab : b = a := hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hba
    exact hx.1 (hab ▸ hb)

/-- Version-proof `[0, 1, ..., n - 1]` matching `ratFuncRangeSum`'s right-append recursion. -/
def natRange : ℕ → List ℕ
  | 0 => []
  | n + 1 => natRange n ++ [n]

theorem mem_natRange {k n : ℕ} : k ∈ natRange n ↔ k < n := by
  induction n with
  | zero => simp [natRange]
  | succ m ih =>
    simp only [natRange, List.mem_append, List.mem_singleton, ih]
    omega

theorem nodup_natRange (n : ℕ) : (natRange n).Nodup := by
  induction n with
  | zero => simp [natRange]
  | succ m ih =>
    apply nodup_append_disj ih (by simp)
    intro z hz1 hz2
    rw [mem_natRange] at hz1
    simp only [List.mem_singleton] at hz2
    omega

theorem natRange_succ_head (n : ℕ) :
    natRange (n + 1) = 0 :: (natRange n).map (fun j => j + 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold natRange
    rw [ih, List.cons_append, List.map_append]
    rfl

theorem listSum_natRange_eq_ratFuncRangeSum (g : ℕ → QRatFunc) (m : ℕ) :
    listSum g (natRange m) = ratFuncRangeSum g m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold natRange ratFuncRangeSum
    rw [listSum_append, ih]
    simp

/-- Version-proof `flatMap` over `0 .. n - 1`. -/
def rangeFlatMap (f : ℕ → List α) : ℕ → List α
  | 0 => []
  | n + 1 => rangeFlatMap f n ++ f n

theorem mem_rangeFlatMap {f : ℕ → List α} {n : ℕ} {x : α} :
    x ∈ rangeFlatMap f n ↔ ∃ a < n, x ∈ f a := by
  induction n with
  | zero => simp [rangeFlatMap]
  | succ m ih =>
    simp only [rangeFlatMap, List.mem_append, ih]
    constructor
    · rintro (⟨a, ha, hx⟩ | hx)
      · exact ⟨a, by omega, hx⟩
      · exact ⟨m, by omega, hx⟩
    · rintro ⟨a, ha, hx⟩
      by_cases ham : a = m
      · subst ham; exact Or.inr hx
      · exact Or.inl ⟨a, by omega, hx⟩

theorem nodup_rangeFlatMap {f : ℕ → List α} {n : ℕ}
    (hnd : ∀ a < n, (f a).Nodup)
    (hdisj : ∀ a₁ < n, ∀ a₂ < n, a₁ ≠ a₂ → ∀ x, x ∈ f a₁ → x ∈ f a₂ → False) :
    (rangeFlatMap f n).Nodup := by
  induction n with
  | zero => simp [rangeFlatMap]
  | succ m ih =>
    apply nodup_append_disj
      (ih (fun a ha => hnd a (by omega))
        (fun a₁ h1 a₂ h2 hne x hx1 hx2 => hdisj a₁ (by omega) a₂ (by omega) hne x hx1 hx2))
      (hnd m (Nat.lt_succ_self m))
    intro x hx1 hx2
    rw [mem_rangeFlatMap] at hx1
    rcases hx1 with ⟨a, ha, hxa⟩
    exact hdisj a (by omega) m (Nat.lt_succ_self m) (by omega) x hxa hx2

theorem listSum_rangeFlatMap [AddCommMonoid M] (g : α → M) (f : ℕ → List α) (n : ℕ) :
    listSum g (rangeFlatMap f n) = listSum (fun a => listSum g (f a)) (natRange n) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold rangeFlatMap natRange
    rw [listSum_append, listSum_append, ih]
    simp

/-- Self-contained computable binomial coefficient `C(n, k)`. -/
def binom : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_eq_zero_of_lt {n k : ℕ} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ r =>
      unfold binom
      rw [ih (by omega), ih (by omega)]

@[simp] theorem binom_self (n : ℕ) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold binom
    rw [ih, binom_eq_zero_of_lt (Nat.lt_succ_self m)]

@[simp] theorem binom_succ_self (n : ℕ) : binom (n + 1) n = n + 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change binom (m + 1) m + binom (m + 1) (m + 1) = m + 2
    rw [ih, binom_self]

/-- **1D Binomial Theorem in `ℚ`**: `(y + s)^a = ∑_{b=0}^a C(a, b) s^(a - b) y^b`. -/
theorem rat_add_pow (y s : ℚ) (a : ℕ) :
    (y + s) ^ a =
      listSum (fun b => (binom a b : ℚ) * s ^ (a - b) * y ^ b) (natRange (a + 1)) := by
  induction a with
  | zero =>
    simp [natRange, binom]
  | succ m ih =>
    let term : ℕ → ℕ → ℚ := fun n b => (binom n b : ℚ) * s ^ (n - b) * y ^ b
    change (y + s) ^ (m + 1) = listSum (term (m + 1)) (natRange (m + 2))
    have hlhs : (y + s) ^ (m + 1) =
        s * listSum (term m) (natRange (m + 1)) +
          y * listSum (term m) (natRange (m + 1)) := by
      rw [_root_.pow_succ', ih]
      ring
    rw [hlhs]
    have hs_part : s * listSum (term m) (natRange (m + 1)) =
        term (m + 1) 0 + listSum (fun j => s * term m (j + 1)) (natRange m) := by
      conv_lhs => rw [natRange_succ_head m]
      rw [listSum_cons, _root_.left_distrib, listSum_map, listSum_mul_left]
      congr 1
      dsimp [term, binom]
      simp only [binom, _root_.pow_succ']
      ring
    have hy_part : y * listSum (term m) (natRange (m + 1)) =
        listSum (fun j => y * term m j) (natRange m) + term (m + 1) (m + 1) := by
      conv_lhs => unfold natRange
      rw [listSum_append, _root_.left_distrib, listSum_mul_left]
      simp only [listSum_cons, listSum_nil, _root_.add_zero]
      congr 1
      dsimp [term]
      rw [binom_self, binom_self, Nat.sub_self, Nat.sub_self, _root_.pow_succ']
      ring
    have hrhs : listSum (term (m + 1)) (natRange (m + 2)) =
        term (m + 1) 0 +
          listSum (fun j => term (m + 1) (j + 1)) (natRange m) +
          term (m + 1) (m + 1) := by
      rw [natRange_succ_head (m + 1)]
      conv_lhs => arg 2; arg 2; unfold natRange
      rw [List.map_append, listSum_cons, listSum_append, listSum_map]
      simp [ _root_.add_assoc]
    have hmid :
        listSum (fun j => s * term m (j + 1)) (natRange m) +
            listSum (fun j => y * term m j) (natRange m) =
          listSum (fun j => term (m + 1) (j + 1)) (natRange m) := by
      rw [← listSum_add_distrib]
      apply listSum_congr
      intro j hj
      have hj_lt : j < m := mem_natRange.mp hj
      have hsub1 : m + 1 - (j + 1) = m - j := by omega
      have hsub2 : m - j = (m - (j + 1)) + 1 := by omega
      dsimp [term]
      rw [hsub1]
      conv_rhs => rw [hsub2]
      conv_lhs => arg 2; rw [hsub2]
      change s * ((binom m (j + 1) : ℚ) * s ^ (m - (j + 1)) * y ^ (j + 1)) +
          y * ((binom m j : ℚ) * s ^ ((m - (j + 1)) + 1) * y ^ j) =
        (((binom m j + binom m (j + 1) : ℕ) : ℚ) *
          s ^ ((m - (j + 1)) + 1) * y ^ (j + 1))
      push_cast
      rw [_root_.pow_succ' s (m - (j + 1)), _root_.pow_succ' y j]
      ring
    rw [hs_part, hy_part, hrhs]
    linarith [hmid]

/-! ### 2. Multi-Indices (`monomsEq`, `monomsLe`, `subMonoms`) & Multivariate Binomial Law -/

/-- Total degree `∑ α_i` of an exponent tuple `α : List ℕ`. -/
def natListSum : List ℕ → ℕ
  | [] => 0
  | a :: rest => a + natListSum rest

@[simp] theorem natListSum_nil : natListSum [] = 0 := rfl
@[simp] theorem natListSum_cons (a : ℕ) (rest : List ℕ) :
    natListSum (a :: rest) = a + natListSum rest := rfl

theorem natListSum_replicate_zero (m : ℕ) : natListSum (List.replicate m 0) = 0 := by
  induction m with
  | zero => rfl
  | succ _ ih => simp [List.replicate, ih]

/-- Componentwise dominance `β ≤ α` (automatically enforces `β.length = α.length`). -/
def monomLe : List ℕ → List ℕ → Bool
  | [], [] => true
  | b :: bs, a :: as => decide (b ≤ a) && monomLe bs as
  | _, _ => false

theorem monomLe_refl (α : List ℕ) : monomLe α α = true := by
  induction α with
  | nil => rfl
  | cons a rest ih => simp [monomLe, ih]

theorem monomLe_cons {b a : ℕ} {bs as : List ℕ} :
    monomLe (b :: bs) (a :: as) = true ↔ b ≤ a ∧ monomLe bs as = true := by
  simp [monomLe]

theorem length_eq_of_monomLe {β α : List ℕ} (h : monomLe β α = true) :
    β.length = α.length := by
  induction β generalizing α with
  | nil =>
    cases α with
    | nil => rfl
    | cons _ _ => simp [monomLe] at h
  | cons b bs ih =>
    cases α with
    | nil => simp [monomLe] at h
    | cons a as =>
      rw [monomLe_cons] at h
      simp [ih h.2]

theorem natListSum_le_of_monomLe {β α : List ℕ} (h : monomLe β α = true) :
    natListSum β ≤ natListSum α := by
  induction β generalizing α with
  | nil => simp
  | cons b bs ih =>
    cases α with
    | nil => simp [monomLe] at h
    | cons a as =>
      rw [monomLe_cons] at h
      have hrest := ih h.2
      unfold natListSum
      omega

theorem eq_of_monomLe_of_sum_le {β α : List ℕ}
    (hle : monomLe β α = true) (hsum : natListSum α ≤ natListSum β) : α = β := by
  induction β generalizing α with
  | nil =>
    cases α with
    | nil => rfl
    | cons _ _ => simp [monomLe] at hle
  | cons b bs ih =>
    cases α with
    | nil => simp [monomLe] at hle
    | cons a as =>
      rw [monomLe_cons] at hle
      have hbs_le := natListSum_le_of_monomLe hle.2
      unfold natListSum at hsum
      have hab : a = b := by omega
      have has : as = bs := ih hle.2 (by omega)
      rw [hab, has]

/-- Increment index `k` of `β` by `1`. -/
def incMonom : List ℕ → ℕ → List ℕ
  | [], _ => []
  | b :: bs, 0 => (b + 1) :: bs
  | b :: bs, k + 1 => b :: incMonom bs k

/-- Decrement index `k` of `β` by `1`. -/
def decMonom : List ℕ → ℕ → List ℕ
  | [], _ => []
  | b :: bs, 0 => (b - 1) :: bs
  | b :: bs, k + 1 => b :: decMonom bs k

theorem incMonom_spec (β : List ℕ) {k : ℕ} (hk : k < β.length) :
    (incMonom β k).length = β.length ∧
      natListSum (incMonom β k) = natListSum β + 1 ∧
      monomLe β (incMonom β k) = true := by
  induction β generalizing k with
  | nil => simp at hk
  | cons b bs ih =>
    cases k with
    | zero =>
      simp only [incMonom, List.length_cons, natListSum_cons, monomLe_cons, monomLe_refl, and_true]
      exact ⟨trivial, by omega, by omega⟩
    | succ j =>
      obtain ⟨hl, hs, hm⟩ := ih (by simp at hk; omega)
      simp only [incMonom, List.length_cons, natListSum_cons, monomLe_cons, le_refl, true_and]
      exact ⟨congrArg (· + 1) hl, by omega, hm⟩

theorem incMonom_inj (β : List ℕ) {k₁ k₂ : ℕ} (h1 : k₁ < β.length) (h2 : k₂ < β.length)
    (heq : incMonom β k₁ = incMonom β k₂) : k₁ = k₂ := by
  induction β generalizing k₁ k₂ with
  | nil => simp at h1
  | cons b bs ih =>
    cases k₁ with
    | zero =>
      cases k₂ with
      | zero => rfl
      | succ _ =>
        simp only [incMonom, List.cons.injEq] at heq
        omega
    | succ j₁ =>
      cases k₂ with
      | zero =>
        simp only [incMonom, List.cons.injEq] at heq
        omega
      | succ j₂ =>
        simp only [incMonom, List.cons.injEq] at heq
        exact congrArg (· + 1) (ih (by simp at h1; omega) (by simp at h2; omega) heq.2)

theorem exists_incMonom_of_monomLe_succ {β α : List ℕ}
    (hle : monomLe β α = true) (hsum : natListSum α = natListSum β + 1) :
    ∃ k < β.length, α = incMonom β k := by
  induction β generalizing α with
  | nil =>
    cases α with
    | nil => simp at hsum
    | cons _ _ => simp [monomLe] at hle
  | cons b bs ih =>
    cases α with
    | nil => simp [monomLe] at hle
    | cons a as =>
      rw [monomLe_cons] at hle
      have hbs_le := natListSum_le_of_monomLe hle.2
      unfold natListSum at hsum
      by_cases hab : a = b + 1
      · have has : as = bs := eq_of_monomLe_of_sum_le hle.2 (by omega)
        refine ⟨0, by simp, ?_⟩
        simp [incMonom, hab, has]
      · have hab_eq : a = b := by omega
        obtain ⟨k', hk', has⟩ := ih hle.2 (by omega)
        refine ⟨k' + 1, by simp [hk'], ?_⟩
        simp [incMonom, hab_eq, has]

theorem exists_pos_at_of_sum_pos {α : List ℕ} (hpos : 0 < natListSum α) :
    ∃ k < α.length, 1 ≤ listAt 0 α k := by
  induction α with
  | nil => simp at hpos
  | cons a rest ih =>
    by_cases ha : 1 ≤ a
    · exact ⟨0, by simp, ha⟩
    · have ha0 : a = 0 := by omega
      subst ha0
      obtain ⟨k', hk', hge1⟩ := ih (by simpa using hpos)
      exact ⟨k' + 1, by simp [hk'], hge1⟩

theorem decMonom_spec {β₀ : List ℕ} {k₀ : ℕ} (hk₀ : k₀ < β₀.length)
    (hge1 : 1 ≤ listAt 0 β₀ k₀) :
    (decMonom β₀ k₀).length = β₀.length ∧
      natListSum (decMonom β₀ k₀) + 1 = natListSum β₀ ∧
      incMonom (decMonom β₀ k₀) k₀ = β₀ ∧
      listAt 0 (decMonom β₀ k₀) k₀ + 1 = listAt 0 β₀ k₀ := by
  induction β₀ generalizing k₀ with
  | nil => simp at hk₀
  | cons b bs ih =>
    cases k₀ with
    | zero =>
      dsimp [listAt] at hge1
      simp only [decMonom, incMonom, List.length_cons, natListSum_cons, listAt]
      exact ⟨trivial, by omega, congrArg (· :: bs) (by omega), by omega⟩
    | succ j =>
      dsimp [listAt] at hge1
      obtain ⟨hl, hs, hinc, hat⟩ := ih (by simp at hk₀; omega) hge1
      simp only [decMonom, incMonom, List.length_cons, natListSum_cons, listAt]
      exact ⟨congrArg (· + 1) hl, by omega, congrArg (b :: ·) hinc, hat⟩

/-- Duplicate-free list of all `m`-tuples `α` with `natListSum α = d`. -/
def monomsEq : ℕ → ℕ → List (List ℕ)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | m + 1, d =>
    rangeFlatMap (fun a => (monomsEq m (d - a)).map (fun rest => a :: rest)) (d + 1)

/-- Duplicate-free list of all `m`-tuples `α` with `natListSum α ≤ D`. -/
def monomsLe (m D : ℕ) : List (List ℕ) :=
  rangeFlatMap (monomsEq m) (D + 1)

theorem mem_monomsEq_iff {m d : ℕ} {α : List ℕ} :
    α ∈ monomsEq m d ↔ α.length = m ∧ natListSum α = d := by
  induction m generalizing d α with
  | zero =>
    cases d with
    | zero =>
      simp only [monomsEq, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
    | succ k =>
      simp only [monomsEq, List.not_mem_nil, false_iff]
      rintro ⟨hlen, hsum⟩
      rw [List.eq_nil_of_length_eq_zero hlen] at hsum
      simp at hsum
  | succ r ih =>
    unfold monomsEq
    rw [mem_rangeFlatMap]
    constructor
    · rintro ⟨a, ha_lt, hmem_map⟩
      rw [List.mem_map] at hmem_map
      rcases hmem_map with ⟨rest, hrest, rfl⟩
      obtain ⟨hlen, hsum⟩ := (ih (d := d - a) (α := rest)).mp hrest
      simp only [List.length_cons, natListSum_cons, hlen, hsum]
      exact ⟨trivial, by omega⟩
    · rintro ⟨hlen, hsum⟩
      cases α with
      | nil => simp at hlen
      | cons a rest =>
        simp only [List.length_cons, natListSum_cons] at hlen hsum
        refine ⟨a, by omega, List.mem_map.mpr ⟨rest, ?_, rfl⟩⟩
        exact ih.mpr ⟨by omega, by omega⟩

theorem nodup_monomsEq (m d : ℕ) : (monomsEq m d).Nodup := by
  induction m generalizing d with
  | zero =>
    cases d <;> simp [monomsEq]
  | succ r ih =>
    unfold monomsEq
    apply nodup_rangeFlatMap
    · intro a _
      exact nodup_map_inj (ih (d - a)) fun x _ y _ hxy => (List.cons.inj hxy).2
    · intro a₁ _ a₂ _ hne x hx1 hx2
      rw [List.mem_map] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, heq⟩
      exact hne (List.cons.inj heq).1.symm

theorem mem_monomsLe_iff {m D : ℕ} {α : List ℕ} :
    α ∈ monomsLe m D ↔ α.length = m ∧ natListSum α ≤ D := by
  unfold monomsLe
  rw [mem_rangeFlatMap]
  constructor
  · rintro ⟨d, hd, hmem⟩
    obtain ⟨hl, hs⟩ := mem_monomsEq_iff.mp hmem
    exact ⟨hl, by omega⟩
  · rintro ⟨hl, hs⟩
    exact ⟨natListSum α, by omega, mem_monomsEq_iff.mpr ⟨hl, rfl⟩⟩

theorem nodup_monomsLe (m D : ℕ) : (monomsLe m D).Nodup := by
  unfold monomsLe
  apply nodup_rangeFlatMap (fun d _ => nodup_monomsEq m d)
  intro d₁ _ d₂ _ hne x hx1 hx2
  have hs1 := (mem_monomsEq_iff.mp hx1).2
  have hs2 := (mem_monomsEq_iff.mp hx2).2
  omega

theorem monomsEq_zero_deg (m : ℕ) : monomsEq m 0 = [List.replicate m 0] := by
  induction m with
  | zero => rfl
  | succ r ih =>
    unfold monomsEq
    change [] ++ (monomsEq r 0).map (0 :: ·) = [0 :: List.replicate r 0]
    rw [ih]
    rfl

/-- Duplicate-free list of all `β` with `monomLe β α = true`. -/
def subMonoms : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: rest =>
    rangeFlatMap (fun b => (subMonoms rest).map (fun bs => b :: bs)) (a + 1)

theorem mem_subMonoms_iff {α β : List ℕ} :
    β ∈ subMonoms α ↔ monomLe β α = true := by
  induction α generalizing β with
  | nil =>
    simp only [subMonoms, List.mem_singleton]
    cases β <;> simp [monomLe]
  | cons a rest ih =>
    unfold subMonoms
    rw [mem_rangeFlatMap]
    cases β with
    | nil =>
      simp only [monomLe, Bool.false_eq_true, iff_false, not_exists, not_and]
      intro b _ hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨_, _, h⟩
      nomatch h
    | cons b bs =>
      rw [monomLe_cons]
      constructor
      · rintro ⟨b', hb'_lt, hmem⟩
        rw [List.mem_map] at hmem
        rcases hmem with ⟨bs', hbs', heq⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        exact ⟨by omega, ih.mp hbs'⟩
      · rintro ⟨hba, hbs⟩
        exact ⟨b, by omega, List.mem_map.mpr ⟨bs, ih.mpr hbs, rfl⟩⟩

theorem nodup_subMonoms (α : List ℕ) : (subMonoms α).Nodup := by
  induction α with
  | nil => simp [subMonoms]
  | cons a rest ih =>
    unfold subMonoms
    apply nodup_rangeFlatMap
    · intro b _
      exact nodup_map_inj ih fun x _ y _ hxy => (List.cons.inj hxy).2
    · intro b₁ _ b₂ _ hne x hx1 hx2
      rw [List.mem_map] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, heq⟩
      exact hne (List.cons.inj heq).1.symm

/-- Monomial evaluation `∏_{i < m} y_i^{α_i}`. -/
def monomEval : List ℕ → (ℕ → ℚ) → ℚ
  | [], _ => 1
  | a :: rest, y => (y 0) ^ a * monomEval rest (fun i => y (i + 1))

theorem monomEval_congr (α : List ℕ) {y₁ y₂ : ℕ → ℚ}
    (h : ∀ i < α.length, y₁ i = y₂ i) : monomEval α y₁ = monomEval α y₂ := by
  induction α generalizing y₁ y₂ with
  | nil => rfl
  | cons a rest ih =>
    unfold monomEval
    rw [h 0 (by simp), ih fun i hi => h (i + 1) (by simp [hi])]

theorem monomEval_replicate_zero (m : ℕ) (y : ℕ → ℚ) :
    monomEval (List.replicate m 0) y = 1 := by
  induction m generalizing y with
  | zero => rfl
  | succ r ih =>
    simp [List.replicate, monomEval, ih]

/-- Rational binomial term `∏_i C(α_i, β_i) s_i^{α_i - β_i}`. -/
def binomTermRat : List ℕ → List ℕ → (ℕ → ℚ) → ℚ
  | [], _, _ => 1
  | _, [], _ => 1
  | a :: as, b :: bs, s =>
    (binom a b : ℚ) * (s 0) ^ (a - b) * binomTermRat as bs (fun i => s (i + 1))

/-- **Multivariate Binomial Theorem in `ℚ`**:
`∏_i (y_i + s_i)^{α_i} = ∑_{β ∈ subMonoms α} binomTermRat α β s * monomEval β y`. -/
theorem monomEval_add_eq_subMonoms (α : List ℕ) (y s : ℕ → ℚ) :
    monomEval α (fun i => y i + s i) =
      listSum (fun β => binomTermRat α β s * monomEval β y) (subMonoms α) := by
  induction α generalizing y s with
  | nil => simp [monomEval, subMonoms, binomTermRat]
  | cons a rest ih =>
    unfold monomEval subMonoms
    rw [rat_add_pow (y 0) (s 0) a, ih (fun i => y (i + 1)) (fun i => s (i + 1)),
        listSum_rangeFlatMap, listSum_mul_right]
    apply listSum_congr
    intro b _
    rw [listSum_map, listSum_mul_left]
    apply listSum_congr
    intro bs _
    simp only [binomTermRat]
    ring

/-! ### 3. Difference-Twisted Operator `sigmaPoly` and Homogeneous Layer Reductions -/

/-- `QRatFunc` binomial term `∏_i C(α_i, β_i) • (f_i)^{α_i - β_i}`. -/
def binomTermRF : List ℕ → List ℕ → (ℕ → QRatFunc) → QRatFunc
  | [], _, _ => 1
  | _, [], _ => 1
  | a :: as, b :: bs, f =>
    QRatFunc.smul (binom a b : ℚ) ((f 0) ^ (a - b)) *
      binomTermRF as bs (fun i => f (i + 1))

theorem binomTermRF_self (β : List ℕ) (f : ℕ → QRatFunc) :
    binomTermRF β β f = 1 := by
  induction β generalizing f with
  | nil => rfl
  | cons b bs ih =>
    unfold binomTermRF
    rw [binom_self, Nat.sub_self, pow_zero, ih]
    change QRatFunc.const ((1 : ℕ) : ℚ) * 1 * 1 = 1
    have hc1 : QRatFunc.const ((1 : ℕ) : ℚ) = 1 := rfl
    rw [hc1]
    ring

theorem binomTermRF_incMonom (β : List ℕ) {k : ℕ} (hk : k < β.length) (f : ℕ → QRatFunc) :
    binomTermRF (incMonom β k) β f =
      QRatFunc.smul (((listAt 0 β k + 1 : ℕ) : ℚ)) (f k) := by
  induction β generalizing k f with
  | nil => simp at hk
  | cons b bs ih =>
    cases k with
    | zero =>
      unfold incMonom binomTermRF listAt
      rw [binom_succ_self, show b + 1 - b = 1 by omega, pow_one, binomTermRF_self, _root_.mul_one]
    | succ j =>
      unfold incMonom binomTermRF listAt
      rw [binom_self, Nat.sub_self, pow_zero, ih (by simp at hk; omega)]
      have h1 : QRatFunc.smul ((1 : ℕ) : ℚ) 1 = 1 := by
        change QRatFunc.const 1 * 1 = 1
        exact _root_.one_mul 1
      rw [h1, _root_.one_mul]

private theorem eval_pow_of_den_ne {g : QRatFunc} {x : ℚ} (hg : g.den.eval x ≠ 0) (r : ℕ) :
    (g ^ r).den.eval x ≠ 0 ∧ (g ^ r).eval x = (g.eval x) ^ r := by
  induction r with
  | zero =>
    refine ⟨by change (1 : QPoly).eval x ≠ 0; simp, by simp⟩
  | succ k ih =>
    change (g ^ k * g).den.eval x ≠ 0 ∧ (g ^ k * g).eval x = (g.eval x) ^ (k + 1)
    obtain ⟨hden, hev⟩ := QRatFunc.eval_mul_of_den_ne ih.1 hg
    refine ⟨hden, ?_⟩
    rw [hev, ih.2, pow_succ]

theorem eval_binomTermRF {α β : List ℕ} {f : ℕ → QRatFunc} {x : ℚ}
    (hlen : β.length = α.length) (hf : ∀ i < α.length, (f i).den.eval x ≠ 0) :
    (binomTermRF α β f).den.eval x ≠ 0 ∧
      (binomTermRF α β f).eval x = binomTermRat α β (fun i => (f i).eval x) := by
  induction α generalizing β f with
  | nil =>
    cases β with
    | nil =>
      refine ⟨by change (1 : QPoly).eval x ≠ 0; simp, by simp [binomTermRF, binomTermRat]⟩
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases β with
    | nil => simp at hlen
    | cons b bs =>
      obtain ⟨hpow_den, hpow_ev⟩ := eval_pow_of_den_ne (hf 0 (by simp)) (a - b)
      have hsmul_den := den_eval_smul_ne_zero (binom a b : ℚ) hpow_den
      obtain ⟨hrest_den, hrest_ev⟩ :=
        ih (f := fun i => f (i + 1)) (by simp at hlen; omega)
          (fun i hi => hf (i + 1) (by simp [hi]))
      obtain ⟨hmul_den, hmul_ev⟩ := QRatFunc.eval_mul_of_den_ne hsmul_den hrest_den
      unfold binomTermRF binomTermRat
      refine ⟨hmul_den, ?_⟩
      rw [hmul_ev, QRatFunc.eval_smul, hpow_ev, hrest_ev]

theorem eval_listSumRF {xs : List γ} {G : γ → QRatFunc} {x : ℚ}
    (hden : ∀ a ∈ xs, (G a).den.eval x ≠ 0) :
    (listSum G xs).den.eval x ≠ 0 ∧
      (listSum G xs).eval x = listSum (fun a => (G a).eval x) xs := by
  induction xs with
  | nil =>
    refine ⟨by change (1 : QPoly).eval x ≠ 0; simp, by simp⟩
  | cons a rest ih =>
    obtain ⟨hden_r, hev_r⟩ := ih fun z hz => hden z (List.mem_cons_of_mem a hz)
    obtain ⟨hden_add, hev_add⟩ :=
      QRatFunc.eval_add_of_den_ne (hden a List.mem_cons_self) hden_r
    simp only [listSum_cons]
    exact ⟨hden_add, hev_add.trans (congrArg _ hev_r)⟩

/-- Multivariate evaluation `P(x, y_0, ..., y_{m-1})` over `monomsLe m D`. -/
def evalMv (m D : ℕ) (P : List ℕ → QRatFunc) (x : ℚ) (y : ℕ → ℚ) : ℚ :=
  listSum (fun α => (P α).eval x * monomEval α y) (monomsLe m D)

/-- Difference-twisted polynomial `(σP)(B, Y) = P(B + 1, Y + f(B))`. -/
def sigmaPoly (m D : ℕ) (f : ℕ → QRatFunc) (P : List ℕ → QRatFunc) (β : List ℕ) : QRatFunc :=
  listSum (fun α =>
    if monomLe β α then (P α).shift * binomTermRF α β f else 0) (monomsLe m D)

/-- Uniform natural-number bound above which every `(F a).den.eval x ≠ 0` (`x ≥ bound`). -/
def listDenBound (F : γ → QRatFunc) : List γ → ℕ
  | [] => 1
  | a :: rest => max (QPoly.natUpper (F a).den.rootBound) (listDenBound F rest)

theorem den_ne_zero_of_listDenBound_le {F : γ → QRatFunc} {xs : List γ} {x : ℚ}
    (hx : (listDenBound F xs : ℚ) ≤ x) :
    ∀ a ∈ xs, (F a).den.eval x ≠ 0 := by
  induction xs with
  | nil => intro _ h; simp at h
  | cons a rest ih =>
    unfold listDenBound at hx
    have h1 : (QPoly.natUpper (F a).den.rootBound : ℚ) ≤ x :=
      le_trans (Nat.cast_le.mpr (le_max_left _ _)) hx
    have h2 : (listDenBound F rest : ℚ) ≤ x :=
      le_trans (Nat.cast_le.mpr (le_max_right _ _)) hx
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzr
    · have hlt : (F z).den.rootBound < x := lt_of_lt_of_le (QPoly.lt_natUpper _) h1
      have hpos : 0 ≤ x :=
        le_trans (by norm_num) (le_trans (QPoly.one_le_rootBound _) (le_of_lt hlt))
      exact QPoly.eval_ne_zero_of_rootBound_le (F z).den_ne_zero
        (by rw [abs_of_nonneg hpos]; exact le_of_lt hlt)
    · exact ih h2 z hzr

/-- **Pointwise Twist Identity**:
Whenever denominators of `f` at `x` and `P` at `1 + x` do not vanish,
`evalMv m D (sigmaPoly m D f P) x y = evalMv m D P (1 + x) (y + f(x))`. -/
theorem evalMv_sigmaPoly (m D : ℕ) (f : ℕ → QRatFunc) (P : List ℕ → QRatFunc)
    {x : ℚ} (y : ℕ → ℚ)
    (hf : ∀ i < m, (f i).den.eval x ≠ 0)
    (hP : ∀ α ∈ monomsLe m D, (P α).den.eval (1 + x) ≠ 0) :
    (∀ β ∈ monomsLe m D, (sigmaPoly m D f P β).den.eval x ≠ 0) ∧
      evalMv m D (sigmaPoly m D f P) x y =
        evalMv m D P (1 + x) (fun i => y i + (f i).eval x) := by
  have hterm_ok : ∀ β ∈ monomsLe m D, ∀ α ∈ monomsLe m D,
      (if monomLe β α then (P α).shift * binomTermRF α β f else (0 : QRatFunc)).den.eval x ≠ 0 ∧
        (if monomLe β α then (P α).shift * binomTermRF α β f else (0 : QRatFunc)).eval x =
          if monomLe β α then
            (P α).eval (1 + x) * binomTermRat α β (fun i => (f i).eval x)
          else 0 := by
    intro β hβ α hα
    by_cases hle : monomLe β α = true
    · simp only [hle, ↓reduceIte]
      have hα_len : α.length = m := (mem_monomsLe_iff.mp hα).1
      have hβ_len : β.length = m := (mem_monomsLe_iff.mp hβ).1
      obtain ⟨hsh_den, hsh_ev⟩ := QRatFunc.eval_shiftBy_of_den_ne 1 (hP α hα)
      obtain ⟨hbin_den, hbin_ev⟩ :=
        eval_binomTermRF (α := α) (β := β) (hβ_len.trans hα_len.symm)
          (fun i hi => hf i (hα_len ▸ hi))
      obtain ⟨hmul_den, hmul_ev⟩ := QRatFunc.eval_mul_of_den_ne hsh_den hbin_den
      exact ⟨hmul_den, hmul_ev.trans (congrArg₂ (· * ·) hsh_ev hbin_ev)⟩
    · have hfalse : monomLe β α = false := Bool.eq_false_iff.mpr hle
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, QRatFunc.eval_zero, and_true]
      change (1 : QPoly).eval x ≠ 0
      simp
  refine ⟨fun β hβ => (eval_listSumRF fun α hα => (hterm_ok β hβ α hα).1).1, ?_⟩
  unfold evalMv
  have hlhs :
      listSum (fun β => (sigmaPoly m D f P β).eval x * monomEval β y) (monomsLe m D) =
        listSum (fun β => listSum (fun α =>
          (if monomLe β α then
            (P α).eval (1 + x) * binomTermRat α β (fun i => (f i).eval x)
          else 0) * monomEval β y) (monomsLe m D)) (monomsLe m D) := by
    apply listSum_congr
    intro β hβ
    unfold sigmaPoly
    rw [(eval_listSumRF fun α hα => (hterm_ok β hβ α hα).1).2, listSum_mul_right]
    apply listSum_congr
    intro α hα
    rw [(hterm_ok β hβ α hα).2]
  rw [hlhs, listSum_swap]
  apply listSum_congr
  intro α hα
  obtain ⟨hα_len, hα_sum⟩ := mem_monomsLe_iff.mp hα
  have hinner :
      listSum (fun β =>
        (if monomLe β α then
          (P α).eval (1 + x) * binomTermRat α β (fun i => (f i).eval x)
        else 0) * monomEval β y) (monomsLe m D) =
      (P α).eval (1 + x) *
        listSum (fun β => binomTermRat α β (fun i => (f i).eval x) * monomEval β y)
          (subMonoms α) := by
    rw [listSum_mul_left]
    symm
    have hrew :
        listSum (fun β => (P α).eval (1 + x) *
            (binomTermRat α β (fun i => (f i).eval x) * monomEval β y)) (subMonoms α) =
          listSum (fun β =>
            (if monomLe β α then
              (P α).eval (1 + x) * binomTermRat α β (fun i => (f i).eval x)
            else 0) * monomEval β y) (subMonoms α) := by
      apply listSum_congr
      intro β hβ
      rw [mem_subMonoms_iff.mp hβ]
      simp [_root_.mul_assoc]
    rw [hrew]
    apply listSum_eq_of_mem_iff _ (nodup_subMonoms α) (nodup_monomsLe m D)
    · intro β hβ
      have hle := mem_subMonoms_iff.mp hβ
      exact mem_monomsLe_iff.mpr
        ⟨(length_eq_of_monomLe hle).trans hα_len,
         le_trans (natListSum_le_of_monomLe hle) hα_sum⟩
    · intro β _ hnot
      have hle_f : ¬(monomLe β α = true) := mt mem_subMonoms_iff.mpr hnot
      simp [hle_f]
  rw [hinner, ← monomEval_add_eq_subMonoms]

/-- **Top Homogeneous Layer Reduction (`|β| = D`)**:
For `β ∈ monomsEq m D`, `(sigmaPoly m D f P) β = (P β).shift`. -/
theorem sigmaPoly_top {m D : ℕ} (f : ℕ → QRatFunc) (P : List ℕ → QRatFunc)
    {β : List ℕ} (hβ : β ∈ monomsEq m D) :
    sigmaPoly m D f P β = (P β).shift := by
  obtain ⟨hβ_len, hβ_sum⟩ := mem_monomsEq_iff.mp hβ
  unfold sigmaPoly
  have hsingle := listSum_eq_of_mem_iff
    (fun α => if monomLe β α then (P α).shift * binomTermRF α β f else (0 : QRatFunc))
    (xs := [β]) (ys := monomsLe m D) (by simp) (nodup_monomsLe m D)
    (fun z hz => by
      simp only [List.mem_singleton] at hz; subst hz
      exact mem_monomsLe_iff.mpr ⟨hβ_len, le_of_eq hβ_sum⟩)
    (fun z hz hz_not => by
      simp only [List.mem_singleton] at hz_not
      by_cases hle : monomLe β z = true
      · exfalso
        have hsum_z := (mem_monomsLe_iff.mp hz).2
        exact hz_not (eq_of_monomLe_of_sum_le hle (by omega))
      · simp [hle])
  rw [← hsingle]
  simp [monomLe_refl, binomTermRF_self]

/-- **Sub-Leading Layer Reduction (`|β| = d` inside `D = d + 1`)**:
`(sigmaPoly m (d + 1) f P) β` equals
`(P β).shift + ∑_{k < m} (P (incMonom β k)).shift * ((β_k + 1) • f_k)`. -/
theorem sigmaPoly_sub_top {m d : ℕ} (f : ℕ → QRatFunc) (P : List ℕ → QRatFunc)
    {β : List ℕ} (hβ : β ∈ monomsEq m d) :
    sigmaPoly m (d + 1) f P β =
      (P β).shift +
        ratFuncRangeSum
          (fun k => (P (incMonom β k)).shift *
            QRatFunc.smul (((listAt 0 β k + 1 : ℕ) : ℚ)) (f k)) m := by
  obtain ⟨hβ_len, hβ_sum⟩ := mem_monomsEq_iff.mp hβ
  have hsplit : sigmaPoly m (d + 1) f P β =
      sigmaPoly m d f P β +
        listSum (fun α =>
          if monomLe β α then (P α).shift * binomTermRF α β f else 0) (monomsEq m (d + 1)) := by
    unfold sigmaPoly monomsLe
    change listSum _ (rangeFlatMap (monomsEq m) (d + 1) ++ monomsEq m (d + 1)) = _
    exact listSum_append _ _ _
  rw [hsplit, sigmaPoly_top f P hβ]
  congr 1
  have hnd_inc : ((natRange m).map (incMonom β)).Nodup :=
    nodup_map_inj (nodup_natRange m) fun k₁ h1 k₂ h2 heq =>
      incMonom_inj β (hβ_len.symm ▸ mem_natRange.mp h1)
        (hβ_len.symm ▸ mem_natRange.mp h2) heq
  have hmatch := listSum_eq_of_mem_iff
    (fun α => if monomLe β α then (P α).shift * binomTermRF α β f else (0 : QRatFunc))
    (xs := (natRange m).map (incMonom β)) (ys := monomsEq m (d + 1))
    hnd_inc (nodup_monomsEq m (d + 1))
    (fun z hz => by
      rw [List.mem_map] at hz
      rcases hz with ⟨k, hk, rfl⟩
      obtain ⟨hl, hs, _⟩ := incMonom_spec β (hβ_len.symm ▸ mem_natRange.mp hk)
      exact mem_monomsEq_iff.mpr ⟨hl.trans hβ_len, by omega⟩)
    (fun z hz hz_not => by
      by_cases hle : monomLe β z = true
      · exfalso
        have hz_sum := (mem_monomsEq_iff.mp hz).2
        obtain ⟨k, hk, rfl⟩ := exists_incMonom_of_monomLe_succ hle (by omega)
        exact hz_not (List.mem_map.mpr ⟨k, mem_natRange.mpr (hβ_len ▸ hk), rfl⟩)
      · simp [hle])
  rw [← hmatch, listSum_map, ← listSum_natRange_eq_ratFuncRangeSum]
  apply listSum_congr
  intro k hk
  have hk_lt : k < β.length := hβ_len.symm ▸ mem_natRange.mp hk
  obtain ⟨_, _, hm⟩ := incMonom_spec β hk_lt
  simp only [hm, ↓reduceIte, binomTermRF_incMonom β hk_lt f]

/-! ### 4. Strong `(D, countNonzero)` Difference Elimination Theorem -/

/-- Count of non-zero coefficients of `P` on a list of multi-indices. -/
def countNonzero (P : List ℕ → QRatFunc) : List (List ℕ) → ℕ
  | [] => 0
  | α :: rest => (if P α = 0 then 0 else 1) + countNonzero P rest

private theorem countNonzero_eq_zero_iff {P : List ℕ → QRatFunc} {xs : List (List ℕ)} :
    countNonzero P xs = 0 ↔ ∀ α ∈ xs, P α = 0 := by
  induction xs with
  | nil => simp [countNonzero]
  | cons a rest ih =>
    unfold countNonzero
    constructor
    · intro h z hz
      rcases List.mem_cons.mp hz with rfl | hzr
      · split at h
        · assumption
        · omega
      · exact ih.mp (by omega) z hzr
    · intro h
      have ha : P a = 0 := h a List.mem_cons_self
      have hr : countNonzero P rest = 0 := ih.mpr fun z hz => h z (List.mem_cons_of_mem a hz)
      simp [ha, hr]

private theorem exists_mem_ne_zero_of_countNonzero_pos {P : List ℕ → QRatFunc}
    {xs : List (List ℕ)} (h : 0 < countNonzero P xs) :
    ∃ α ∈ xs, P α ≠ 0 := by
  induction xs with
  | nil => simp [countNonzero] at h
  | cons a rest ih =>
    unfold countNonzero at h
    by_cases ha : P a = 0
    · simp only [ha, ↓reduceIte, _root_.zero_add] at h
      obtain ⟨α, hα, hne⟩ := ih h
      exact ⟨α, List.mem_cons_of_mem a hα, hne⟩
    · exact ⟨a, List.mem_cons_self, ha⟩

private theorem countNonzero_congr_zero {P₁ P₂ : List ℕ → QRatFunc} (xs : List (List ℕ))
    (h : ∀ α ∈ xs, P₁ α = 0 ↔ P₂ α = 0) :
    countNonzero P₁ xs = countNonzero P₂ xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    unfold countNonzero
    have ha := h a List.mem_cons_self
    have hr := ih fun z hz => h z (List.mem_cons_of_mem a hz)
    by_cases hp1 : P₁ a = 0
    · have hp2 : P₂ a = 0 := ha.mp hp1
      simp [hp1, hp2, hr]
    · have hp2 : P₂ a ≠ 0 := mt ha.mpr hp1
      simp [hp1, hp2, hr]

private theorem countNonzero_le_of_imp {P Q : List ℕ → QRatFunc} {xs : List (List ℕ)}
    (himp : ∀ α ∈ xs, P α = 0 → Q α = 0) :
    countNonzero Q xs ≤ countNonzero P xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    unfold countNonzero
    have hr := ih fun z hz => himp z (List.mem_cons_of_mem a hz)
    by_cases hp : P a = 0
    · have hq : Q a = 0 := himp a List.mem_cons_self hp
      simp [hp, hq, hr]
    · split <;> simp <;> omega

private theorem countNonzero_lt_of_imp_and_kill {P Q : List ℕ → QRatFunc}
    {xs : List (List ℕ)} {β₀ : List ℕ}
    (hmem : β₀ ∈ xs) (himp : ∀ α ∈ xs, P α = 0 → Q α = 0)
    (hp : P β₀ ≠ 0) (hq : Q β₀ = 0) :
    countNonzero Q xs < countNonzero P xs := by
  induction xs with
  | nil => simp at hmem
  | cons a rest ih =>
    unfold countNonzero
    by_cases hba : β₀ = a
    · subst hba
      have hr := countNonzero_le_of_imp fun z hz => himp z (List.mem_cons_of_mem β₀ hz)
      simp [hp, hq]
      omega
    · have hmem_r : β₀ ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact absurd rfl hba
        · exact h
      have hr := ih hmem_r (fun z hz => himp z (List.mem_cons_of_mem a hz))
      by_cases hpa : P a = 0
      · have hqa : Q a = 0 := himp a List.mem_cons_self hpa
        simp [hpa, hqa, hr]
      · split <;> simp <;> omega

private theorem eq_const_eval_zero_of_delta_eq_zero {g : QRatFunc} (h : g.delta = 0) :
    g = QRatFunc.const (g.eval 0) := by
  obtain ⟨c, hc⟩ := (QRatFunc.delta_eq_zero_iff g).mp h
  have hc0 : g.eval 0 = c := by rw [hc, QRatFunc.eval_const]
  rw [hc0, hc]

private theorem ratFunc_const_mul_smul (a b : ℚ) (g : QRatFunc) :
    QRatFunc.const a * QRatFunc.smul b g = QRatFunc.smul (a * b) g := by
  change QRatFunc.const a * (QRatFunc.const b * g) = QRatFunc.const (a * b) * g
  have hcab : QRatFunc.const a * QRatFunc.const b = QRatFunc.const (a * b) := by
    rw [QRatFunc.eq_iff_eventually_eval_eq]
    refine ⟨0, fun B _ => ?_⟩
    obtain ⟨_, hev⟩ := QRatFunc.eval_mul_of_den_ne (f := QRatFunc.const a) (g := QRatFunc.const b)
      (x := (B : ℚ)) (by change (1 : QPoly).eval _ ≠ 0; simp)
      (by change (1 : QPoly).eval _ ≠ 0; simp)
    rw [hev, QRatFunc.eval_const, QRatFunc.eval_const, QRatFunc.eval_const]
  rw [← _root_.mul_assoc, hcab]


private theorem twist_diff_eventually_zero {m d B_step B₁ : ℕ}
    {f : ℕ → QRatFunc} {seq : ℕ → ℕ → ℚ} {P₁ : List ℕ → QRatFunc}
    (hstep : ∀ B : ℕ, B_step ≤ B → ∀ i < m,
      (f i).den.eval (B : ℚ) ≠ 0 ∧ seq i (B + 1) - seq i B = (f i).eval (B : ℚ))
    (hP₁_van : ∀ B : ℕ, B₁ ≤ B →
      evalMv m (d + 1) P₁ (B : ℚ) (fun i => seq i B) = 0) :
    ∃ B₂ : ℕ, ∀ B : ℕ, B₂ ≤ B →
      evalMv m (d + 1) (fun β => sigmaPoly m (d + 1) f P₁ β - P₁ β)
        (B : ℚ) (fun i => seq i B) = 0 := by
  let Q : List ℕ → QRatFunc := fun β => sigmaPoly m (d + 1) f P₁ β - P₁ β
  refine ⟨max (max B₁ B_step) (listDenBound P₁ (monomsLe m (d + 1))), fun B hB => ?_⟩
  have hB₁_le : B₁ ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hB)
  have hB_st : B_step ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hB)
  have hB_P₁ : (listDenBound P₁ (monomsLe m (d + 1)) : ℚ) ≤ (B : ℚ) :=
    Nat.cast_le.mpr (le_trans (le_max_right _ _) hB)
  have hP₁_den_B : ∀ α ∈ monomsLe m (d + 1), (P₁ α).den.eval (B : ℚ) ≠ 0 :=
    den_ne_zero_of_listDenBound_le hB_P₁
  have hP₁_den_B1 : ∀ α ∈ monomsLe m (d + 1), (P₁ α).den.eval (1 + (B : ℚ)) ≠ 0 :=
    den_ne_zero_of_listDenBound_le (by linarith)
  have hf_den : ∀ i < m, (f i).den.eval (B : ℚ) ≠ 0 := fun i hi => (hstep B hB_st i hi).1
  obtain ⟨hsig_den, hsig_ev⟩ :=
    evalMv_sigmaPoly m (d + 1) f P₁ (fun i => seq i B) hf_den hP₁_den_B1
  have hQ_split :
      evalMv m (d + 1) Q (B : ℚ) (fun i => seq i B) =
        evalMv m (d + 1) (sigmaPoly m (d + 1) f P₁) (B : ℚ) (fun i => seq i B) -
          evalMv m (d + 1) P₁ (B : ℚ) (fun i => seq i B) := by
    unfold evalMv
    rw [← listSum_sub_distrib]
    apply listSum_congr
    intro β hβ
    dsimp [Q]
    rw [(QRatFunc.eval_sub_of_den_ne (hsig_den β hβ) (hP₁_den_B β hβ)).2]
    ring
  have hseq_next :
      evalMv m (d + 1) P₁ (1 + (B : ℚ)) (fun i => seq i B + (f i).eval (B : ℚ)) =
        evalMv m (d + 1) P₁ (((B + 1 : ℕ) : ℚ)) (fun i => seq i (B + 1)) := by
    have hc : (1 : ℚ) + (B : ℚ) = ((B + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [hc]
    unfold evalMv
    apply listSum_congr
    intro α hα
    have hα_len : α.length = m := (mem_monomsLe_iff.mp hα).1
    congr 1
    apply monomEval_congr
    intro i hi
    have hst := (hstep B hB_st i (hα_len ▸ hi)).2
    linarith
  change evalMv m (d + 1) Q (B : ℚ) (fun i => seq i B) = 0
  rw [hQ_split, hsig_ev, hseq_next,
      hP₁_van (B + 1) (by omega), hP₁_van B hB₁_le, sub_self]

/-- **Master Kolchin--Ostrowski Difference Elimination Theorem (`QRatFunc` Coefficients)**:
If `{f_i}_{i < m}` are linearly independent over `ℚ` modulo `QRatFunc.delta` and
`seq_i(B + 1) - seq_i(B) = f_i(B)`, then any polynomial `P ∈ ℚ(B)[Y_0, ..., Y_{m-1}]` of bounded
degree `≤ D` that vanishes asymptotically on `(B, seq(B))` has **identically zero coefficients**. -/
theorem alg_indep_of_cohom_indep_ratFunc {m : ℕ} {f : ℕ → QRatFunc} {seq : ℕ → ℕ → ℚ}
    {B_step : ℕ}
    (hstep : ∀ B : ℕ, B_step ≤ B → ∀ i < m,
      (f i).den.eval (B : ℚ) ≠ 0 ∧ seq i (B + 1) - seq i B = (f i).eval (B : ℚ))
    (hcohom : ∀ (u : ℕ → ℚ) (R : QRatFunc),
      ratFuncRangeSum (fun i => QRatFunc.smul (u i) (f i)) m = R.delta →
        ∀ i < m, u i = 0) :
    ∀ (D : ℕ) (P : List ℕ → QRatFunc),
      (∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → evalMv m D P (B : ℚ) (fun i => seq i B) = 0) →
      ∀ α ∈ monomsLe m D, P α = 0 := by
  intro D
  induction D using Nat.strongRecOn with
  | ind D ihD =>
    rcases Nat.eq_zero_or_pos D with rfl | hD_pos
    · -- Base case `D = 0`
      intro P ⟨B₀, hB₀⟩ α hα
      have hm0 : monomsLe m 0 = [List.replicate m 0] := by
        unfold monomsLe
        change [] ++ monomsEq m 0 = _
        exact monomsEq_zero_deg m
      rw [hm0, List.mem_singleton] at hα
      subst hα
      apply (QRatFunc.eq_iff_eventually_eval_eq _ 0).mpr
      refine ⟨B₀, fun B hB => ?_⟩
      have hev := hB₀ B hB
      unfold evalMv at hev
      rw [hm0, listSum_cons, listSum_nil, monomEval_replicate_zero,
          _root_.mul_one, _root_.add_zero] at hev
      simpa using hev
    · -- Inductive case `D = d + 1`
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hD_pos
      rw [Nat.add_comm 1 d] at ihD ⊢
      suffices hinner : ∀ (k : ℕ) (P : List ℕ → QRatFunc),
          countNonzero P (monomsEq m (d + 1)) = k →
          (∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → evalMv m (d + 1) P (B : ℚ) (fun i => seq i B) = 0) →
          ∀ α ∈ monomsLe m (d + 1), P α = 0 from
        fun P hvan => hinner (countNonzero P (monomsEq m (d + 1))) P rfl hvan
      intro k
      induction k using Nat.strongRecOn with
      | ind k ihk =>
        intro P hcnt ⟨B₀, hB₀⟩
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · -- Subcase `k = 0`: top homogeneous layer already zero, drop to `d`
          have htop0 : ∀ α ∈ monomsEq m (d + 1), P α = 0 :=
            countNonzero_eq_zero_iff.mp hcnt
          have hlow0 : ∀ α ∈ monomsLe m d, P α = 0 := by
            apply ihD d (Nat.lt_succ_self d) P
            refine ⟨B₀, fun B hB => ?_⟩
            have hev := hB₀ B hB
            unfold evalMv monomsLe at hev ⊢
            change listSum _ (rangeFlatMap (monomsEq m) (d + 1) ++ monomsEq m (d + 1)) = 0 at hev
            rw [listSum_append] at hev
            have htail0 :
                listSum (fun α => (P α).eval (B : ℚ) * monomEval α (fun i => seq i B))
                  (monomsEq m (d + 1)) = 0 :=
              listSum_eq_zero_of_zero fun α hα => by rw [htop0 α hα]; simp
            linarith [hev, htail0]
          intro α hα
          change α ∈ monomsLe m d ++ monomsEq m (d + 1) at hα
          rcases List.mem_append.mp hα with h1 | h2
          · exact hlow0 α h1
          · exact htop0 α h2
        · -- Subcase `k ≥ 1`: normalize a top term `β₀`, twist, and derive contradiction
          exfalso
          obtain ⟨β₀, hβ₀_mem, hβ₀_ne⟩ :=
            exists_mem_ne_zero_of_countNonzero_pos (hk_pos.trans_eq hcnt.symm)
          let w : QRatFunc := (P β₀)⁻¹
          have hw_ne : w ≠ 0 := fun hw0 => by
            have h1 : P β₀ * w = 1 := QRatFunc.mul_inv_cancel hβ₀_ne
            rw [hw0] at h1
            exact QRatFunc.one_ne_zero (by rw [← h1]; ring)
          let P₁ : List ℕ → QRatFunc := fun α => w * P α
          have hP₁_β₀ : P₁ β₀ = 1 := QRatFunc.inv_mul_cancel hβ₀_ne
          have hcnt_P₁ : countNonzero P₁ (monomsEq m (d + 1)) = k := by
            rw [← hcnt]
            apply countNonzero_congr_zero
            intro α _
            dsimp [P₁]
            exact ⟨fun h0 => (mul_eq_zero.mp h0).resolve_left hw_ne,
              fun h0 => by rw [h0]; ring⟩
          let B₁ : ℕ :=
            max B₀ (max (QPoly.natUpper w.den.rootBound)
              (listDenBound P (monomsLe m (d + 1))))
          have hP₁_van : ∀ B : ℕ, B₁ ≤ B →
              evalMv m (d + 1) P₁ (B : ℚ) (fun i => seq i B) = 0 := by
            intro B hB
            have hB₀_le : B₀ ≤ B := le_trans (le_max_left _ _) hB
            have hw_root : w.den.rootBound ≤ |(B : ℚ)| := by
              rw [abs_of_nonneg (Nat.cast_nonneg B)]
              exact le_of_lt (lt_of_lt_of_le (QPoly.lt_natUpper _)
                (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hB))))
            have hw_den : w.den.eval (B : ℚ) ≠ 0 :=
              QPoly.eval_ne_zero_of_rootBound_le w.den_ne_zero hw_root
            have hP_den : ∀ α ∈ monomsLe m (d + 1), (P α).den.eval (B : ℚ) ≠ 0 :=
              den_ne_zero_of_listDenBound_le
                (Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hB)))
            unfold evalMv
            have hfactor :
                listSum (fun α => (P₁ α).eval (B : ℚ) * monomEval α (fun i => seq i B))
                    (monomsLe m (d + 1)) =
                  w.eval (B : ℚ) * evalMv m (d + 1) P (B : ℚ) (fun i => seq i B) := by
              unfold evalMv
              rw [listSum_mul_left]
              apply listSum_congr
              intro α hα
              dsimp [P₁]
              rw [(QRatFunc.eval_mul_of_den_ne hw_den (hP_den α hα)).2, _root_.mul_assoc]
            rw [hfactor, hB₀ B hB₀_le]
            ring
          -- Form difference polynomial `Q = σ(P₁) - P₁`
          let Q : List ℕ → QRatFunc := fun β => sigmaPoly m (d + 1) f P₁ β - P₁ β
          have hQ_van_ex := twist_diff_eventually_zero hstep hP₁_van
          -- On `monomsEq m (d + 1)`, `Q α = (P₁ α).delta`, killing `β₀`
          have hQ_top : ∀ α ∈ monomsEq m (d + 1), Q α = (P₁ α).delta := by
            intro α hα
            dsimp [Q]
            rw [sigmaPoly_top f P₁ hα]
            rfl
          have hQ_cnt_lt : countNonzero Q (monomsEq m (d + 1)) < k := by
            rw [← hcnt_P₁]
            apply countNonzero_lt_of_imp_and_kill hβ₀_mem
            · intro α hα hp0
              rw [hQ_top α hα, hp0]
              exact (QRatFunc.delta_eq_zero_iff 0).mpr ⟨0, rfl⟩
            · rw [hP₁_β₀]; exact QRatFunc.one_ne_zero
            · rw [hQ_top β₀ hβ₀_mem, hP₁_β₀]
              exact (QRatFunc.delta_eq_zero_iff 1).mpr ⟨1, rfl⟩
          -- Inner induction hypothesis forces `Q` to vanish identically!
          have hQ_zero : ∀ β ∈ monomsLe m (d + 1), Q β = 0 :=
            ihk _ hQ_cnt_lt Q rfl hQ_van_ex
          have htop_const : ∀ α ∈ monomsEq m (d + 1), P₁ α = QRatFunc.const ((P₁ α).eval 0) := by
            intro α hα
            have hmem_le : α ∈ monomsLe m (d + 1) := by
              obtain ⟨hl, hs⟩ := mem_monomsEq_iff.mp hα
              exact mem_monomsLe_iff.mpr ⟨hl, le_of_eq hs⟩
            apply eq_const_eval_zero_of_delta_eq_zero
            rw [← hQ_top α hα]
            exact hQ_zero α hmem_le
          -- Extract sub-leading contradiction at `β₁ = decMonom β₀ k₀`
          obtain ⟨hβ₀_len, hβ₀_sum⟩ := mem_monomsEq_iff.mp hβ₀_mem
          obtain ⟨k₀, hk₀_lt, hk₀_ge1⟩ := exists_pos_at_of_sum_pos (α := β₀) (by omega)
          let β₁ : List ℕ := decMonom β₀ k₀
          have hβ₁_spec : β₁.length = β₀.length ∧
              natListSum β₁ + 1 = natListSum β₀ ∧
              incMonom β₁ k₀ = β₀ ∧
              listAt 0 β₁ k₀ + 1 = listAt 0 β₀ k₀ :=
            decMonom_spec hk₀_lt hk₀_ge1
          rcases hβ₁_spec with ⟨hβ₁_len, hβ₁_sum, hinc_k₀, hat_k₀⟩
          have hβ₁_eq_d : β₁ ∈ monomsEq m d :=
            mem_monomsEq_iff.mpr ⟨hβ₁_len.trans hβ₀_len, by omega⟩
          have hβ₁_le : β₁ ∈ monomsLe m (d + 1) :=
            mem_monomsLe_iff.mpr ⟨hβ₁_len.trans hβ₀_len, by omega⟩
          have hQ_β₁ : Q β₁ = 0 := hQ_zero β₁ hβ₁_le
          dsimp [Q] at hQ_β₁
          rw [sigmaPoly_sub_top f P₁ hβ₁_eq_d] at hQ_β₁
          let u : ℕ → ℚ := fun i =>
            (P₁ (incMonom β₁ i)).eval 0 * ((listAt 0 β₁ i + 1 : ℕ) : ℚ)
          have hsum_u :
              ratFuncRangeSum
                  (fun i => (P₁ (incMonom β₁ i)).shift *
                    QRatFunc.smul (((listAt 0 β₁ i + 1 : ℕ) : ℚ)) (f i)) m =
                ratFuncRangeSum (fun i => QRatFunc.smul (u i) (f i)) m := by
            rw [← listSum_natRange_eq_ratFuncRangeSum, ← listSum_natRange_eq_ratFuncRangeSum]
            apply listSum_congr
            intro i hi
            have hi_lt : i < β₁.length := (hβ₁_len.trans hβ₀_len).symm ▸ mem_natRange.mp hi
            obtain ⟨hl_i, hs_i, _⟩ := incMonom_spec β₁ hi_lt
            have hinc_mem : incMonom β₁ i ∈ monomsEq m (d + 1) :=
              mem_monomsEq_iff.mpr ⟨hl_i.trans (hβ₁_len.trans hβ₀_len), by omega⟩
            rw [htop_const _ hinc_mem]
            have hsh_c : (QRatFunc.const ((P₁ (incMonom β₁ i)).eval 0)).shift =
                QRatFunc.const ((P₁ (incMonom β₁ i)).eval 0) :=
              QRatFunc.shiftBy_const 1 _
            rw [hsh_c, ratFunc_const_mul_smul]
          rw [hsum_u] at hQ_β₁
          have hdelta_neg : (-P₁ β₁).delta = -(P₁ β₁).delta := by
            unfold QRatFunc.delta QRatFunc.shift
            rw [QRatFunc.shiftBy_neg]
            ring
          have hrel_u :
              ratFuncRangeSum (fun i => QRatFunc.smul (u i) (f i)) m = (-P₁ β₁).delta := by
            rw [hdelta_neg]
            change (P₁ β₁).shift +
              ratFuncRangeSum (fun i => QRatFunc.smul (u i) (f i)) m - P₁ β₁ = 0 at hQ_β₁
            unfold QRatFunc.delta
            calc
              ratFuncRangeSum (fun i => QRatFunc.smul (u i) (f i)) m
                = ((P₁ β₁).shift + ratFuncRangeSum (fun i => QRatFunc.smul (u i) (f i)) m -
                    P₁ β₁) - ((P₁ β₁).shift - P₁ β₁) := by ring
              _ = 0 - ((P₁ β₁).shift - P₁ β₁) := by rw [hQ_β₁]
              _ = -((P₁ β₁).shift - P₁ β₁) := by ring
          have hu0 := hcohom u (-P₁ β₁) hrel_u k₀ (hβ₀_len ▸ hk₀_lt)
          dsimp [u] at hu0
          rw [hinc_k₀, hP₁_β₀, QRatFunc.eval_one, hat_k₀, _root_.one_mul] at hu0
          have hpos_k₀ : (0 : ℚ) < ((listAt (0 : ℕ) β₀ k₀ : ℕ) : ℚ) :=
            Nat.cast_pos.mpr (by omega : 0 < listAt (0 : ℕ) β₀ k₀)
          linarith

/-- Multivariate evaluation of a `QPoly`-coefficient polynomial `P ∈ ℚ[B][Y_0, ..., Y_{m-1}]`. -/
def evalMvPoly (m D : ℕ) (P : List ℕ → QPoly) (x : ℚ) (y : ℕ → ℚ) : ℚ :=
  listSum (fun α => (P α).eval x * monomEval α y) (monomsLe m D)

/-- **Kolchin--Ostrowski Difference Elimination over `QPoly` (`ℚ[B][Y_0, ..., Y_{m-1}]`)**:
Immediate specialization of `alg_indep_of_cohom_indep_ratFunc` via `QRatFunc.ofPoly`. -/
theorem alg_indep_of_cohom_indep_poly {m : ℕ} {f : ℕ → QRatFunc} {seq : ℕ → ℕ → ℚ}
    {B_step : ℕ}
    (hstep : ∀ B : ℕ, B_step ≤ B → ∀ i < m,
      (f i).den.eval (B : ℚ) ≠ 0 ∧ seq i (B + 1) - seq i B = (f i).eval (B : ℚ))
    (hcohom : ∀ (u : ℕ → ℚ) (R : QRatFunc),
      ratFuncRangeSum (fun i => QRatFunc.smul (u i) (f i)) m = R.delta →
        ∀ i < m, u i = 0)
    (D : ℕ) (P : List ℕ → QPoly)
    (hvan : ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → evalMvPoly m D P (B : ℚ) (fun i => seq i B) = 0) :
    ∀ α ∈ monomsLe m D, P α = 0 := by
  let P_rf : List ℕ → QRatFunc := fun α => QRatFunc.ofPoly (P α)
  have hvan_rf : ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B →
      evalMv m D P_rf (B : ℚ) (fun i => seq i B) = 0 := by
    rcases hvan with ⟨B₀, hB₀⟩
    refine ⟨B₀, fun B hB => ?_⟩
    simpa [evalMv, evalMvPoly, P_rf] using hB₀ B hB
  have hzero := alg_indep_of_cohom_indep_ratFunc hstep hcohom D P_rf hvan_rf
  intro α hα
  have hrf0 : QRatFunc.ofPoly (P α) = 0 := hzero α hα
  exact (QRatFunc.num_eq_zero_iff (QRatFunc.ofPoly (P α))).mpr hrf0

end Expr

end ConstructiveContinuum
