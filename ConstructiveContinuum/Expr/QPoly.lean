/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical Computable Rational Polynomials and Euclidean Division (`QPoly`)

File path: `ConstructiveContinuum/Expr/QPoly.lean`

First layer of the computable expression-algebra engine (`ConstructiveContinuum/Expr/`), strictly
adhering to the **Zero-`noncomputable` Policy** (bypassing Mathlib's `Finsupp`-backed `Polynomial`):

1. **Canonical `QPoly`**: Trailing-zero-trimmed univariate polynomials `ℚ[B]` with `DecidableEq`.
2. **Horner Evaluation & Cauchy Root Bound (`rootBound`)**: Purely rational `(M, δ)` lower-envelope
   pair proving the **Polynomial Identity Theorem** (`eq_zero_of_eventually_eval_zero`) and
   **Evaluation Extensionality** (`eq_of_eval_eq`).
3. **`CommRing` & `IsDomain` Instances**: Derived cleanly via `eq_of_eval_eq`.
4. **Computable Taylor Shift (`taylorShift`)**: `p(a + T)` with all ring-homomorphism properties.
5. **Computable Euclidean Division (`divMod`, `div`, `mod`)**: Fuel-free recursion on
   `coeffs.length` proving `p = q * d + r` with `r = 0 ∨ r.natDegree < d.natDegree`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Expr

/-! ### 1. Trimmed Coefficient Lists and List-Level Polynomial Operations -/

/-- Version-proof coefficient lookup on `List ℚ`. -/
def listCoeff : List ℚ → ℕ → ℚ
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, i + 1 => listCoeff cs i

theorem listCoeff_eq_zero_of_ge (cs : List ℚ) (i : ℕ) (hi : cs.length ≤ i) :
    listCoeff cs i = 0 := by
  induction cs generalizing i with
  | nil => rfl
  | cons _ rest ih =>
    cases i with
    | zero => simp at hi
    | succ j => exact ih j (by simp at hi; omega)

/-- Structural canonicality predicate: no trailing zero coefficients. -/
def isTrimmed : List ℚ → Prop
  | [] => True
  | [c] => c ≠ 0
  | _ :: b :: cs => isTrimmed (b :: cs)

/-- Drop trailing zeros from a coefficient list. -/
def trimRight : List ℚ → List ℚ
  | [] => []
  | c :: cs =>
    match trimRight cs with
    | [] => if c = 0 then [] else [c]
    | d :: ds => c :: d :: ds

theorem isTrimmed_trimRight (cs : List ℚ) : isTrimmed (trimRight cs) := by
  induction cs with
  | nil => trivial
  | cons c rest ih =>
    unfold trimRight
    split
    · split
      · trivial
      · next hne => exact hne
    · next d ds heq =>
      rw [heq] at ih
      exact ih

theorem listCoeff_trimRight (cs : List ℚ) (i : ℕ) :
    listCoeff (trimRight cs) i = listCoeff cs i := by
  induction cs generalizing i with
  | nil => rfl
  | cons c rest ih =>
    unfold trimRight
    split
    · next heq =>
      cases i with
      | zero =>
        split
        · next hc0 => subst hc0; rfl
        · rfl
      | succ j =>
        have ihj := ih j
        rw [heq] at ihj
        split <;> exact ihj
    · next d ds heq =>
      cases i with
      | zero => rfl
      | succ j =>
        have ihj := ih j
        rw [heq] at ihj
        exact ihj

theorem isTrimmed_eq_nil_of_all_zero {cs : List ℚ} (ht : isTrimmed cs)
    (hz : ∀ i, listCoeff cs i = 0) : cs = [] := by
  induction cs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => exact absurd (hz 0) ht
    | cons b tail =>
      have htail : b :: tail = [] := ih ht (fun j => hz (j + 1))
      nomatch htail

theorem isTrimmed_ext {xs ys : List ℚ} (hx : isTrimmed xs) (hy : isTrimmed ys)
    (heq : ∀ i, listCoeff xs i = listCoeff ys i) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    symm
    exact isTrimmed_eq_nil_of_all_zero hy fun i => (heq i).symm
  | cons a xs' ih =>
    cases ys with
    | nil => exact isTrimmed_eq_nil_of_all_zero hx heq
    | cons b ys' =>
      have hab : a = b := heq 0
      subst hab
      congr 1
      cases xs' with
      | nil =>
        symm
        cases ys' with
        | nil => rfl
        | cons _ _ => exact isTrimmed_eq_nil_of_all_zero hy fun j => (heq (j + 1)).symm
      | cons _ _ =>
        cases ys' with
        | nil => exact isTrimmed_eq_nil_of_all_zero hx fun j => heq (j + 1)
        | cons _ _ => exact ih hx hy fun j => heq (j + 1)

def listLast : List ℚ → ℚ
  | [] => 0
  | [c] => c
  | _ :: b :: cs => listLast (b :: cs)

theorem listLast_ne_zero {cs : List ℚ} (ht : isTrimmed cs) (hne : cs ≠ []) :
    listLast cs ≠ 0 := by
  induction cs with
  | nil => exact absurd rfl hne
  | cons _ rest ih =>
    cases rest with
    | nil => exact ht
    | cons _ _ => exact ih ht (by simp)

theorem listCoeff_length_sub_one {cs : List ℚ} (hne : cs ≠ []) :
    listCoeff cs (cs.length - 1) = listLast cs := by
  induction cs with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      have hlen : (a :: b :: tail).length - 1 = (b :: tail).length - 1 + 1 := by simp
      rw [hlen]
      exact ih (by simp)

def listAdd : List ℚ → List ℚ → List ℚ
  | [], ys => ys
  | xs, [] => xs
  | a :: xs, b :: ys => (a + b) :: listAdd xs ys

def listNeg : List ℚ → List ℚ
  | [] => []
  | a :: xs => (-a) :: listNeg xs

def listSmul (c : ℚ) : List ℚ → List ℚ
  | [] => []
  | a :: xs => (c * a) :: listSmul c xs

def listMul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: xs, ys => listAdd (listSmul a ys) (0 :: listMul xs ys)

def shiftList : ℕ → List ℚ → List ℚ
  | 0, cs => cs
  | n + 1, cs => 0 :: shiftList n cs

theorem listCoeff_listAdd (xs ys : List ℚ) (i : ℕ) :
    listCoeff (listAdd xs ys) i = listCoeff xs i + listCoeff ys i := by
  induction xs generalizing ys i with
  | nil => simp [listAdd, listCoeff]
  | cons a xs' ih =>
    cases ys with
    | nil => simp [listAdd, listCoeff]
    | cons b ys' =>
      cases i with
      | zero => rfl
      | succ j => exact ih ys' j

theorem listCoeff_listNeg (xs : List ℚ) (i : ℕ) :
    listCoeff (listNeg xs) i = -listCoeff xs i := by
  induction xs generalizing i with
  | nil => simp [listNeg, listCoeff]
  | cons a xs' ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

theorem listCoeff_listSmul (c : ℚ) (xs : List ℚ) (i : ℕ) :
    listCoeff (listSmul c xs) i = c * listCoeff xs i := by
  induction xs generalizing i with
  | nil => simp [listSmul, listCoeff]
  | cons a xs' ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

theorem listCoeff_shiftList (n : ℕ) (xs : List ℚ) (i : ℕ) :
    listCoeff (shiftList n xs) i = if i < n then 0 else listCoeff xs (i - n) := by
  induction n generalizing i with
  | zero => simp [shiftList]
  | succ k ih =>
    cases i with
    | zero => simp [shiftList, listCoeff]
    | succ j =>
      change listCoeff (shiftList k xs) j =
        if j + 1 < k + 1 then 0 else listCoeff xs (j + 1 - (k + 1))
      rw [ih j]
      by_cases h : j < k
      · have h1 : j + 1 < k + 1 := by omega
        simp [h, h1]
      · have h1 : ¬(j + 1 < k + 1) := by omega
        have hsub : j + 1 - (k + 1) = j - k := by omega
        simp [h, h1, hsub]

def hornerEval (x : ℚ) : List ℚ → ℚ
  | [] => 0
  | c :: cs => c + x * hornerEval x cs

theorem hornerEval_trimRight (x : ℚ) (cs : List ℚ) :
    hornerEval x (trimRight cs) = hornerEval x cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    unfold trimRight
    split
    · next heq =>
      rw [heq] at ih
      split
      · next hc0 => subst hc0; simp [hornerEval, ← ih]
      · simp [hornerEval, ← ih]
    · next d ds heq =>
      rw [heq] at ih
      change c + x * hornerEval x (d :: ds) = c + x * hornerEval x rest
      rw [ih]

theorem hornerEval_listAdd (x : ℚ) (xs ys : List ℚ) :
    hornerEval x (listAdd xs ys) = hornerEval x xs + hornerEval x ys := by
  induction xs generalizing ys with
  | nil => simp [listAdd, hornerEval]
  | cons a xs' ih =>
    cases ys with
    | nil => simp [listAdd, hornerEval]
    | cons b ys' =>
      simp only [listAdd, hornerEval, ih]
      ring

theorem hornerEval_listNeg (x : ℚ) (xs : List ℚ) :
    hornerEval x (listNeg xs) = -hornerEval x xs := by
  induction xs with
  | nil => simp [listNeg, hornerEval]
  | cons a xs' ih =>
    simp only [listNeg, hornerEval, ih]
    ring

theorem hornerEval_listSmul (x c : ℚ) (xs : List ℚ) :
    hornerEval x (listSmul c xs) = c * hornerEval x xs := by
  induction xs with
  | nil => simp [listSmul, hornerEval]
  | cons a xs' ih =>
    simp only [listSmul, hornerEval, ih]
    ring

theorem hornerEval_listMul (x : ℚ) (xs ys : List ℚ) :
    hornerEval x (listMul xs ys) = hornerEval x xs * hornerEval x ys := by
  induction xs with
  | nil => simp [listMul, hornerEval]
  | cons a xs' ih =>
    simp only [listMul, hornerEval_listAdd, hornerEval_listSmul, hornerEval, ih]
    ring

theorem hornerEval_shiftList (x : ℚ) (n : ℕ) (xs : List ℚ) :
    hornerEval x (shiftList n xs) = x ^ n * hornerEval x xs := by
  induction n with
  | zero => simp [shiftList]
  | succ k ih =>
    simp only [shiftList, hornerEval, ih, pow_succ]
    ring

/-! ### 2. Canonical `QPoly`, Basic Operations, and Evaluation -/

/-- Canonical computable rational polynomial `p(B) ∈ ℚ[B]`. -/
structure QPoly where
  coeffs : List ℚ
  trimmed : isTrimmed coeffs
  deriving DecidableEq

namespace QPoly

def coeff (p : QPoly) (i : ℕ) : ℚ := listCoeff p.coeffs i

@[ext]
theorem ext {p q : QPoly} (h : ∀ i, p.coeff i = q.coeff i) : p = q := by
  cases p; cases q
  congr 1
  exact isTrimmed_ext ‹_› ‹_› h

def ofList (cs : List ℚ) : QPoly := ⟨trimRight cs, isTrimmed_trimRight cs⟩

@[simp]
theorem coeff_ofList (cs : List ℚ) (i : ℕ) : (ofList cs).coeff i = listCoeff cs i :=
  listCoeff_trimRight cs i

theorem coeff_eq_zero_of_ge (p : QPoly) {i : ℕ} (hi : p.coeffs.length ≤ i) :
    p.coeff i = 0 :=
  listCoeff_eq_zero_of_ge p.coeffs i hi

def natDegree (p : QPoly) : ℕ := p.coeffs.length - 1
def leadingCoeff (p : QPoly) : ℚ := listLast p.coeffs

def zero : QPoly := ⟨[], trivial⟩
def const (c : ℚ) : QPoly := ofList [c]
def one : QPoly := const 1
def X : QPoly := ofList [0, 1]
def monomial (n : ℕ) (c : ℚ) : QPoly := ofList (shiftList n [c])

def add (p q : QPoly) : QPoly := ofList (listAdd p.coeffs q.coeffs)
def neg (p : QPoly) : QPoly := ofList (listNeg p.coeffs)
def sub (p q : QPoly) : QPoly := add p (neg q)
def smul (c : ℚ) (p : QPoly) : QPoly := ofList (listSmul c p.coeffs)
def mul (p q : QPoly) : QPoly := ofList (listMul p.coeffs q.coeffs)

def pow : QPoly → ℕ → QPoly
  | _, 0 => one
  | p, n + 1 => mul (pow p n) p

def eval (p : QPoly) (x : ℚ) : ℚ := hornerEval x p.coeffs

theorem coeffs_eq_nil_iff (p : QPoly) : p.coeffs = [] ↔ p = zero := by
  constructor
  · intro h; cases p; subst h; rfl
  · intro h; subst h; rfl

theorem leadingCoeff_ne_zero {p : QPoly} (hp : p ≠ zero) : p.leadingCoeff ≠ 0 :=
  listLast_ne_zero p.trimmed (mt (coeffs_eq_nil_iff p).mp hp)

theorem coeff_natDegree {p : QPoly} (hp : p ≠ zero) : p.coeff p.natDegree = p.leadingCoeff :=
  listCoeff_length_sub_one (mt (coeffs_eq_nil_iff p).mp hp)

theorem length_le_of_coeff_eq_zero {p : QPoly} {m : ℕ}
    (h : ∀ i, m ≤ i → p.coeff i = 0) : p.coeffs.length ≤ m := by
  by_contra hgt
  have hlt : m < p.coeffs.length := by omega
  have hne : p.coeffs ≠ [] := by intro hnil; rw [hnil] at hlt; simp at hlt
  have hzero := h (p.coeffs.length - 1) (by omega)
  unfold coeff at hzero
  rw [listCoeff_length_sub_one hne] at hzero
  exact listLast_ne_zero p.trimmed hne hzero

@[simp] theorem eval_ofList (cs : List ℚ) (x : ℚ) : (ofList cs).eval x = hornerEval x cs :=
  hornerEval_trimRight x cs

@[simp] theorem eval_zero (x : ℚ) : zero.eval x = 0 := rfl

@[simp] theorem eval_const (c x : ℚ) : (const c).eval x = c := by
  simp [const, hornerEval]

@[simp] theorem eval_one (x : ℚ) : one.eval x = 1 := eval_const 1 x

@[simp] theorem eval_X (x : ℚ) : X.eval x = x := by
  simp [X, hornerEval]

@[simp] theorem eval_monomial (n : ℕ) (c x : ℚ) : (monomial n c).eval x = c * x ^ n := by
  unfold monomial
  rw [eval_ofList, hornerEval_shiftList]
  simp only [hornerEval]
  ring

@[simp] theorem eval_add (p q : QPoly) (x : ℚ) : (add p q).eval x = p.eval x + q.eval x :=
  (eval_ofList _ x).trans (hornerEval_listAdd x p.coeffs q.coeffs)

@[simp] theorem eval_neg (p : QPoly) (x : ℚ) : (neg p).eval x = -p.eval x :=
  (eval_ofList _ x).trans (hornerEval_listNeg x p.coeffs)

@[simp] theorem eval_sub (p q : QPoly) (x : ℚ) : (sub p q).eval x = p.eval x - q.eval x := by
  unfold sub
  rw [eval_add, eval_neg, _root_.sub_eq_add_neg]

@[simp] theorem eval_smul (c : ℚ) (p : QPoly) (x : ℚ) : (smul c p).eval x = c * p.eval x :=
  (eval_ofList _ x).trans (hornerEval_listSmul x c p.coeffs)

@[simp] theorem eval_mul (p q : QPoly) (x : ℚ) : (mul p q).eval x = p.eval x * q.eval x :=
  (eval_ofList _ x).trans (hornerEval_listMul x p.coeffs q.coeffs)

@[simp] theorem eval_pow (p : QPoly) (n : ℕ) (x : ℚ) : (pow p n).eval x = (p.eval x) ^ n := by
  induction n with
  | zero => simp [pow]
  | succ _ ih =>
    unfold pow
    rw [eval_mul, ih, pow_succ]

theorem eval_zero_eq_coeff_zero (p : QPoly) : p.eval 0 = p.coeff 0 := by
  unfold eval coeff
  cases p.coeffs with
  | nil => rfl
  | cons c cs => simp [hornerEval, listCoeff]

theorem coeff_sub (p q : QPoly) (i : ℕ) : (sub p q).coeff i = p.coeff i - q.coeff i := by
  unfold sub add neg
  rw [coeff_ofList, listCoeff_listAdd]
  change p.coeff i + (ofList (listNeg q.coeffs)).coeff i = p.coeff i - q.coeff i
  rw [coeff_ofList, listCoeff_listNeg]
  change p.coeff i + -q.coeff i = p.coeff i - q.coeff i
  ring

theorem sub_eq_zero_iff (p q : QPoly) : sub p q = zero ↔ p = q := by
  constructor
  · intro h
    ext i
    have hi := congrArg (fun r : QPoly => r.coeff i) h
    rw [coeff_sub] at hi
    change p.coeff i - q.coeff i = 0 at hi
    exact _root_.sub_eq_zero.mp hi
  · intro h
    subst h
    ext i
    rw [coeff_sub]
    exact _root_.sub_self _

/-! ### 3. Cauchy Root Bound, Identity Theorem, and Evaluation Extensionality -/

private theorem abs_bounds_rat (x : ℚ) : -|x| ≤ x ∧ x ≤ |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]; constructor <;> linarith
  · rw [abs_of_neg hx]; constructor <;> linarith

private theorem abs_tri_rat (a b : ℚ) : |a + b| ≤ |a| + |b| := by
  have ha := abs_bounds_rat a
  have hb := abs_bounds_rat b
  rw [abs_le]
  constructor <;> linarith

/-- Recursive `(M, δ)` Cauchy pair on coefficient lists: for non-empty trimmed `cs`,
`1 ≤ M`, `0 < δ`, and `M ≤ |x| → δ ≤ |hornerEval x cs|`. -/
def cauchyPair : List ℚ → ℚ × ℚ
  | [] => (1, 1)
  | [c] => (1, |c|)
  | c :: b :: rest =>
    let (m', d') := cauchyPair (b :: rest)
    (max m' (1 + |c| / d'), d')

def rootBound (p : QPoly) : ℚ := (cauchyPair p.coeffs).1

theorem cauchyPair_spec {cs : List ℚ} (ht : isTrimmed cs) (hne : cs ≠ []) :
    1 ≤ (cauchyPair cs).1 ∧ 0 < (cauchyPair cs).2 ∧
      ∀ x : ℚ, (cauchyPair cs).1 ≤ |x| → (cauchyPair cs).2 ≤ |hornerEval x cs| := by
  induction cs with
  | nil => exact absurd rfl hne
  | cons c rest ih =>
    cases rest with
    | nil =>
      refine ⟨le_refl 1, abs_pos.mpr ht, fun x _ => ?_⟩
      simp [cauchyPair, hornerEval]
    | cons b tail =>
      obtain ⟨hm', hd', hspec⟩ := ih ht (by simp)
      unfold cauchyPair
      dsimp only
      refine ⟨le_trans hm' (le_max_left _ _), hd', fun x hx => ?_⟩
      have hxm : (cauchyPair (b :: tail)).1 ≤ |x| := le_trans (le_max_left _ _) hx
      have hxd : 1 + |c| / (cauchyPair (b :: tail)).2 ≤ |x| := le_trans (le_max_right _ _) hx
      have hrest := hspec x hxm
      have hprod1 :
          (1 + |c| / (cauchyPair (b :: tail)).2) * (cauchyPair (b :: tail)).2 ≤
            |x| * |hornerEval x (b :: tail)| :=
        le_trans (mul_le_mul_of_nonneg_right hxd (le_of_lt hd'))
          (mul_le_mul_of_nonneg_left hrest (abs_nonneg x))
      have hsimp : (1 + |c| / (cauchyPair (b :: tail)).2) * (cauchyPair (b :: tail)).2 =
          (cauchyPair (b :: tail)).2 + |c| := by
        have hd0 : (cauchyPair (b :: tail)).2 ≠ 0 := ne_of_gt hd'
        field_simp [hd0]
      rw [hsimp, ← abs_mul] at hprod1
      have htri := abs_tri_rat (-c) (c + x * hornerEval x (b :: tail))
      have hadd : (-c) + (c + x * hornerEval x (b :: tail)) =
          x * hornerEval x (b :: tail) := by ring
      rw [hadd, abs_neg] at htri
      unfold hornerEval
      linarith [hprod1, htri]

theorem one_le_rootBound (p : QPoly) : 1 ≤ p.rootBound := by
  by_cases hp : p = zero
  · subst hp; simp [rootBound, zero, cauchyPair]
  · exact (cauchyPair_spec p.trimmed (mt (coeffs_eq_nil_iff p).mp hp)).1

theorem eval_ne_zero_of_rootBound_le {p : QPoly} (hp : p ≠ zero) {x : ℚ}
    (hx : p.rootBound ≤ |x|) : p.eval x ≠ 0 := by
  obtain ⟨_, hd, hspec⟩ := cauchyPair_spec p.trimmed (mt (coeffs_eq_nil_iff p).mp hp)
  have hge := hspec x hx
  intro h0
  unfold eval at h0
  rw [h0, abs_zero] at hge
  linarith

/-- Computable strict natural-number upper bound `q < natUpper q` for any `q : ℚ`. -/
def natUpper (q : ℚ) : ℕ := q.num.natAbs + 1

theorem lt_natUpper (q : ℚ) : q < (natUpper q : ℚ) := by
  unfold natUpper
  have hden_pos : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero q.den_nz)
  have hden_ge1 : (1 : ℚ) ≤ (q.den : ℚ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero q.den_nz)
  conv_lhs => rw [← Rat.num_div_den q]
  rw [div_lt_iff₀ hden_pos]
  have hnum_le : (q.num : ℚ) ≤ (q.num.natAbs : ℚ) := by
    have h1 : (q.num : ℚ) ≤ ((q.num.natAbs : ℤ) : ℚ) := Int.cast_le.mpr Int.le_natAbs
    simpa using h1
  have hnn : (0 : ℚ) ≤ (q.num.natAbs : ℚ) := Nat.cast_nonneg _
  have hc1 : ((q.num.natAbs + 1 : ℕ) : ℚ) = (q.num.natAbs : ℚ) + 1 := by push_cast; ring
  rw [hc1]
  nlinarith

/-- **Polynomial Identity Theorem**: If `p(B) = 0` for all `B ≥ B₀`, then `p = 0`. -/
theorem eq_zero_of_eventually_eval_zero {p : QPoly} {B₀ : ℕ}
    (h : ∀ B : ℕ, B₀ ≤ B → p.eval (B : ℚ) = 0) : p = zero := by
  by_contra hp
  let B : ℕ := max B₀ (natUpper p.rootBound)
  have hroot : p.rootBound < (B : ℚ) :=
    lt_of_lt_of_le (lt_natUpper p.rootBound) (Nat.cast_le.mpr (le_max_right _ _))
  have habs : p.rootBound ≤ |(B : ℚ)| := by
    rw [abs_of_nonneg (Nat.cast_nonneg B)]
    exact le_of_lt hroot
  exact eval_ne_zero_of_rootBound_le hp habs (h B (le_max_left _ _))

/-- **Evaluation Extensionality**: Two rational polynomials agree iff they agree at all `x : ℚ`. -/
theorem eq_of_eval_eq {p q : QPoly} (h : ∀ x : ℚ, p.eval x = q.eval x) : p = q := by
  have hsub : sub p q = zero :=
    eq_zero_of_eventually_eval_zero (B₀ := 0) fun B _ => by
      rw [eval_sub, h (B : ℚ), _root_.sub_self]
  exact (sub_eq_zero_iff p q).mp hsub

/-! ### 4. Computable `CommRing` and `IsDomain` Instances (One-Line Proofs via `eq_of_eval_eq`) -/

instance instCommRing : CommRing QPoly where
  zero := zero
  one := one
  add := add
  neg := neg
  sub := sub
  mul := mul
  npow n p := pow p n
  nsmul n p := smul (n : ℚ) p
  zsmul z p := smul (z : ℚ) p
  natCast n := const (n : ℚ)
  intCast z := const (z : ℚ)
  add_assoc a b c := eq_of_eval_eq fun x => by
    change (add (add a b) c).eval x = (add a (add b c)).eval x; simp; ring
  zero_add p := eq_of_eval_eq fun x => by
    change (add zero p).eval x = p.eval x; simp
  add_zero p := eq_of_eval_eq fun x => by
    change (add p zero).eval x = p.eval x; simp
  add_comm p q := eq_of_eval_eq fun x => by
    change (add p q).eval x = (add q p).eval x; simp; ring
  neg_add_cancel p := eq_of_eval_eq fun x => by
    change (add (neg p) p).eval x = zero.eval x; simp
  sub_eq_add_neg _ _ := rfl
  nsmul_zero p := eq_of_eval_eq fun x => by
    change (smul ((0 : ℕ) : ℚ) p).eval x = zero.eval x; simp
  nsmul_succ n p := eq_of_eval_eq fun x => by
    change (smul ((n + 1 : ℕ) : ℚ) p).eval x = (add (smul (n : ℚ) p) p).eval x
    simp; ring
  zsmul_zero' p := eq_of_eval_eq fun x => by
    change (smul ((0 : ℤ) : ℚ) p).eval x = zero.eval x; simp
  zsmul_succ' n p := eq_of_eval_eq fun x => by
    change (smul ((Nat.succ n : ℤ) : ℚ) p).eval x = (add (smul ((n : ℤ) : ℚ) p) p).eval x
    simp; ring
  zsmul_neg' n p := eq_of_eval_eq fun x => by
    change (smul ((Int.negSucc n : ℤ) : ℚ) p).eval x = (neg (smul ((n.succ : ℤ) : ℚ) p)).eval x
    simp [Int.negSucc_eq]; ring
  natCast_zero := eq_of_eval_eq fun x => by
    change (const ((0 : ℕ) : ℚ)).eval x = zero.eval x; simp
  natCast_succ n := eq_of_eval_eq fun x => by
    change (const ((n + 1 : ℕ) : ℚ)).eval x = (add (const (n : ℚ)) one).eval x; simp
  intCast_ofNat n := eq_of_eval_eq fun x => by
    change (const ((n : ℤ) : ℚ)).eval x = (const (n : ℚ)).eval x; simp
  intCast_negSucc n := eq_of_eval_eq fun x => by
    change (const ((Int.negSucc n : ℤ) : ℚ)).eval x = (neg (const ((n + 1 : ℕ) : ℚ))).eval x
    simp [Int.negSucc_eq]
  mul_assoc a b c := eq_of_eval_eq fun x => by
    change (mul (mul a b) c).eval x = (mul a (mul b c)).eval x; simp; ring
  one_mul p := eq_of_eval_eq fun x => by
    change (mul one p).eval x = p.eval x; simp
  mul_one p := eq_of_eval_eq fun x => by
    change (mul p one).eval x = p.eval x; simp
  zero_mul p := eq_of_eval_eq fun x => by
    change (mul zero p).eval x = zero.eval x; simp
  mul_zero p := eq_of_eval_eq fun x => by
    change (mul p zero).eval x = zero.eval x; simp
  left_distrib a b c := eq_of_eval_eq fun x => by
    change (mul a (add b c)).eval x = (add (mul a b) (mul a c)).eval x; simp; ring
  right_distrib a b c := eq_of_eval_eq fun x => by
    change (mul (add a b) c).eval x = (add (mul a c) (mul b c)).eval x; simp; ring
  mul_comm p q := eq_of_eval_eq fun x => by
    change (mul p q).eval x = (mul q p).eval x; simp; ring
  npow_zero _ := rfl
  npow_succ _ _ := rfl

@[simp] theorem eval_zero_ring (x : ℚ) : (0 : QPoly).eval x = 0 := eval_zero x
@[simp] theorem eval_one_ring (x : ℚ) : (1 : QPoly).eval x = 1 := eval_one x
@[simp] theorem eval_add_ring (p q : QPoly) (x : ℚ) :
    (p + q).eval x = p.eval x + q.eval x := eval_add p q x
@[simp] theorem eval_sub_ring (p q : QPoly) (x : ℚ) :
    (p - q).eval x = p.eval x - q.eval x := eval_sub p q x
@[simp] theorem eval_neg_ring (p : QPoly) (x : ℚ) : (-p).eval x = -p.eval x := eval_neg p x
@[simp] theorem eval_mul_ring (p q : QPoly) (x : ℚ) :
    (p * q).eval x = p.eval x * q.eval x := eval_mul p q x

theorem mul_ne_zero {p q : QPoly} (hp : p ≠ zero) (hq : q ≠ zero) : mul p q ≠ zero := by
  let x : ℚ := max p.rootBound q.rootBound
  have hx_nn : 0 ≤ x :=
    le_trans (by norm_num) (le_trans (one_le_rootBound p) (le_max_left _ _))
  have hep : p.eval x ≠ 0 :=
    eval_ne_zero_of_rootBound_le hp (by rw [abs_of_nonneg hx_nn]; exact le_max_left _ _)
  have heq : q.eval x ≠ 0 :=
    eval_ne_zero_of_rootBound_le hq (by rw [abs_of_nonneg hx_nn]; exact le_max_right _ _)
  intro h0
  have hev := congrArg (fun r : QPoly => r.eval x) h0
  rw [eval_mul, eval_zero] at hev
  exact _root_.mul_ne_zero hep heq hev

theorem one_ne_zero : one ≠ zero := by
  intro h
  have := congrArg (fun p : QPoly => p.eval 0) h
  simp at this

theorem pow_ne_zero {p : QPoly} (hp : p ≠ zero) (n : ℕ) : pow p n ≠ zero := by
  induction n with
  | zero => exact one_ne_zero
  | succ _ ih => exact mul_ne_zero ih hp

instance instIsDomain : IsDomain QPoly where
  exists_pair_ne := ⟨zero, one, one_ne_zero.symm⟩
  mul_left_cancel_of_ne_zero {a} ha {b c} h := by
    have ha' : a ≠ zero := ha
    by_contra hbc
    have hne : sub b c ≠ zero := mt (sub_eq_zero_iff b c).mp hbc
    have h0 : mul a (sub b c) = zero := eq_of_eval_eq fun x => by
      have hx := congrArg (fun r : QPoly => r.eval x) h
      simp only [eval_mul_ring] at hx
      rw [eval_mul, eval_sub, eval_zero]
      linarith
    exact mul_ne_zero ha' hne h0
  mul_right_cancel_of_ne_zero {a} ha {b c} h := by
    have ha' : a ≠ zero := ha
    by_contra hbc
    have hne : sub b c ≠ zero := mt (sub_eq_zero_iff b c).mp hbc
    have h0 : mul (sub b c) a = zero := eq_of_eval_eq fun x => by
      have hx := congrArg (fun r : QPoly => r.eval x) h
      simp only [eval_mul_ring] at hx
      rw [eval_mul, eval_sub, eval_zero]
      linarith
    exact mul_ne_zero hne ha' h0

/-! ### 5. Computable Taylor Shift `p(a + T)` (via Evaluation Extensionality) -/

def hornerShift (a : ℚ) : List ℚ → QPoly
  | [] => zero
  | c :: cs => add (const c) (mul (add (const a) X) (hornerShift a cs))

def taylorShift (a : ℚ) (p : QPoly) : QPoly := hornerShift a p.coeffs

theorem eval_hornerShift (a : ℚ) (cs : List ℚ) (t : ℚ) :
    (hornerShift a cs).eval t = hornerEval (a + t) cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp [hornerShift, hornerEval, ih]

@[simp] theorem eval_taylorShift (a : ℚ) (p : QPoly) (t : ℚ) :
    (taylorShift a p).eval t = p.eval (a + t) :=
  eval_hornerShift a p.coeffs t

theorem coeff_zero_taylorShift (a : ℚ) (p : QPoly) :
    (taylorShift a p).coeff 0 = p.eval a := by
  rw [← eval_zero_eq_coeff_zero, eval_taylorShift, _root_.add_zero]

@[simp] theorem taylorShift_zero_poly (a : ℚ) : taylorShift a zero = zero := rfl

@[simp] theorem taylorShift_const (a c : ℚ) : taylorShift a (const c) = const c :=
  eq_of_eval_eq fun t => by simp

@[simp] theorem taylorShift_one (a : ℚ) : taylorShift a one = one := taylorShift_const a 1

@[simp] theorem taylorShift_X (a : ℚ) : taylorShift a X = add (const a) X :=
  eq_of_eval_eq fun t => by simp

theorem taylorShift_add (a : ℚ) (p q : QPoly) :
    taylorShift a (add p q) = add (taylorShift a p) (taylorShift a q) :=
  eq_of_eval_eq fun t => by simp

theorem taylorShift_neg (a : ℚ) (p : QPoly) : taylorShift a (neg p) = neg (taylorShift a p) :=
  eq_of_eval_eq fun t => by simp

theorem taylorShift_sub (a : ℚ) (p q : QPoly) :
    taylorShift a (sub p q) = sub (taylorShift a p) (taylorShift a q) :=
  eq_of_eval_eq fun t => by simp

theorem taylorShift_smul (a c : ℚ) (p : QPoly) :
    taylorShift a (smul c p) = smul c (taylorShift a p) :=
  eq_of_eval_eq fun t => by simp

theorem taylorShift_mul (a : ℚ) (p q : QPoly) :
    taylorShift a (mul p q) = mul (taylorShift a p) (taylorShift a q) :=
  eq_of_eval_eq fun t => by simp

theorem taylorShift_zero_shift (p : QPoly) : taylorShift 0 p = p :=
  eq_of_eval_eq fun t => by simp

theorem taylorShift_taylorShift (a b : ℚ) (p : QPoly) :
    taylorShift b (taylorShift a p) = taylorShift (a + b) p :=
  eq_of_eval_eq fun t => by simp [_root_.add_assoc]

theorem taylorShift_eq_zero_iff (a : ℚ) (p : QPoly) :
    taylorShift a p = zero ↔ p = zero := by
  constructor
  · intro h
    have h2 := congrArg (taylorShift (-a)) h
    rw [taylorShift_taylorShift, _root_.add_neg_cancel, taylorShift_zero_shift,
        taylorShift_zero_poly] at h2
    exact h2
  · intro h; subst h; rfl

/-! ### 6. Computable Euclidean Division (`divMod`, `div`, `mod`) -/

theorem mul_monomial_eq (k : ℕ) (c : ℚ) (d : QPoly) :
    mul (monomial k c) d = ofList (shiftList k (listSmul c d.coeffs)) := by
  apply eq_of_eval_eq
  intro x
  rw [eval_mul, eval_monomial, eval_ofList, hornerEval_shiftList, hornerEval_listSmul]
  unfold eval
  ring

theorem divStep_length_lt {p d : QPoly} (hd : d ≠ zero) (hle : d.coeffs.length ≤ p.coeffs.length) :
    (sub p (mul (monomial (p.coeffs.length - d.coeffs.length)
      (p.leadingCoeff / d.leadingCoeff)) d)).coeffs.length < p.coeffs.length := by
  have hd_ne : d.coeffs ≠ [] := mt (coeffs_eq_nil_iff d).mp hd
  have hd_pos : 1 ≤ d.coeffs.length := by cases h : d.coeffs <;> simp_all
  have hp_pos : 1 ≤ p.coeffs.length := le_trans hd_pos hle
  have hp_ne : p ≠ zero := fun h0 => by subst h0; simp [zero] at hp_pos
  let k := p.coeffs.length - d.coeffs.length
  let c := p.leadingCoeff / d.leadingCoeff
  have hle_sub : (sub p (mul (monomial k c) d)).coeffs.length ≤ p.coeffs.length - 1 := by
    apply length_le_of_coeff_eq_zero
    intro i hi
    rw [coeff_sub, mul_monomial_eq, coeff_ofList, listCoeff_shiftList]
    have hk_le : k ≤ i := by omega
    have hnot_lt : ¬(i < k) := by omega
    simp only [hnot_lt, ↓reduceIte, listCoeff_listSmul]
    by_cases heq : i = p.coeffs.length - 1
    · subst heq
      have hidx : p.coeffs.length - 1 - k = d.natDegree := by
        unfold natDegree; omega
      rw [hidx]
      change p.coeff p.natDegree - c * d.coeff d.natDegree = 0
      rw [coeff_natDegree hp_ne, coeff_natDegree hd]
      dsimp [c]
      rw [div_mul_cancel₀ _ (leadingCoeff_ne_zero hd), _root_.sub_self]
    · have hp_ge : p.coeffs.length ≤ i := by omega
      have hd_ge : d.coeffs.length ≤ i - k := by omega
      rw [coeff_eq_zero_of_ge p hp_ge, listCoeff_eq_zero_of_ge d.coeffs (i - k) hd_ge]
      ring
  dsimp [k, c] at hle_sub
  omega

/-- Fuel-free Euclidean division helper for nonzero divisor `d`. -/
def divModAux (d : QPoly) (hd : d ≠ zero) (p : QPoly) : QPoly × QPoly :=
  if _h : d.coeffs.length ≤ p.coeffs.length then
    let k := p.coeffs.length - d.coeffs.length
    let c := p.leadingCoeff / d.leadingCoeff
    let term := monomial k c
    let p' := sub p (mul term d)
    let qr := divModAux d hd p'
    (add term qr.1, qr.2)
  else
    (zero, p)
termination_by p.coeffs.length
decreasing_by exact divStep_length_lt hd _h

/-- Computable Euclidean division `(quotient, remainder)` in `ℚ[B]`. -/
def divMod (p d : QPoly) : QPoly × QPoly :=
  if hd : d = zero then (zero, p) else divModAux d hd p

def div (p d : QPoly) : QPoly := (divMod p d).1
def mod (p d : QPoly) : QPoly := (divMod p d).2

theorem divModAux_spec (d : QPoly) (hd : d ≠ zero) (p : QPoly) :
    p = add (mul (divModAux d hd p).1 d) (divModAux d hd p).2 ∧
      (divModAux d hd p).2.coeffs.length < d.coeffs.length := by
  by_cases hle : d.coeffs.length ≤ p.coeffs.length
  · rw [divModAux, dite_eq_left  hle]
    dsimp only
    have ih := divModAux_spec d hd
      (sub p (mul (monomial (p.coeffs.length - d.coeffs.length)
        (p.leadingCoeff / d.leadingCoeff)) d))
    refine ⟨?_, ih.2⟩
    apply eq_of_eval_eq
    intro x
    have hih := congrArg (fun u : QPoly => u.eval x) ih.1
    simp only [eval_add, eval_sub, eval_mul] at hih ⊢
    linarith
  · rw [divModAux, dite_eq_right  hle]
    refine ⟨?_, by dsimp only; omega⟩
    apply eq_of_eval_eq
    intro x
    simp
termination_by p.coeffs.length
decreasing_by exact divStep_length_lt hd hle

/-- **Division Algorithm Identity**: `p = (div p d) * d + (mod p d)` for all `p, d : QPoly`. -/
theorem divMod_eq (p d : QPoly) : p = add (mul (div p d) d) (mod p d) := by
  unfold div mod divMod
  split
  · apply eq_of_eval_eq; intro x; simp
  · next hd => exact (divModAux_spec d hd p).1

/-- **Remainder Length Bound**: `(mod p d).coeffs.length < d.coeffs.length` whenever `d ≠ 0`. -/
theorem mod_length_lt {p d : QPoly} (hd : d ≠ zero) :
    (mod p d).coeffs.length < d.coeffs.length := by
  unfold mod divMod
  simp only [hd, ↓reduceDIte]
  exact (divModAux_spec d hd p).2

/-- **Standard Degree Remainder Spec**:
For `d ≠ 0`, `mod p d = 0 ∨ (mod p d).natDegree < d.natDegree`. -/
theorem mod_spec {p d : QPoly} (hd : d ≠ zero) :
    mod p d = zero ∨ (mod p d).natDegree < d.natDegree := by
  by_cases hr : mod p d = zero
  · exact Or.inl hr
  · right
    have hr_ne : (mod p d).coeffs ≠ [] := mt (coeffs_eq_nil_iff _).mp hr
    have hr_pos : 1 ≤ (mod p d).coeffs.length := by cases h : (mod p d).coeffs <;> simp_all
    have hlt := mod_length_lt (p := p) hd
    unfold natDegree
    omega

end QPoly

end Expr

end ConstructiveContinuum
