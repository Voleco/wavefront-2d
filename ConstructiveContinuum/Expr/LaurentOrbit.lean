/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Expr.QRatFunc
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Attach
public import Mathlib.Data.Finset.Range
public import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computable Laurent Extraction, Orbital Residues, and Discrete Stokes' Theorem (`LaurentOrbit`)

File path: `ConstructiveContinuum/Expr/LaurentOrbit.lean`

Third layer of the computable expression-algebra engine (`ConstructiveContinuum/Expr/`):

1. **`QSeries` & `toSeries`**: Computable formal power series `ℚ[[T]]` with `CommRing` structure,
   recursive unit inversion `invSeries` (`invSeries u * u = 1` for `u 0 ≠ 0`), and ring embedding
   `toSeries : QPoly → QSeries`.
2. **Computable Laurent Principal Parts (`laurentCoeff`)**: Extracts `[(B - a)⁻ᵏ] f(B)` (`k ≥ 1`)
   for any `f : QRatFunc`, proving `ℚ`-linearity, polynomial annihilation (`laurentCoeff_ofPoly`),
   shift covariance (`laurentCoeff (a - b) k (shiftBy b f) = laurentCoeff a k f`), and exact polar
   evaluation on `linPow r m`.
3. **Orbital Laurent Functional (`orbitalResidue`) & Discrete Stokes' Theorem**:
   Computable finite-window coset sum `Orb_{c + ℤ, k}(f) = ∑_{n ∈ ℤ} [(B - (c + n))⁻ᵏ] f(B)`
   satisfying `orbitalResidue c k (delta R) = 0` for all `R : QRatFunc`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Expr

/-! ### 1. Computable Formal Power Series (`QSeries`) and Polynomial Embedding -/

/-- Computable formal power series `∑_{n ≥ 0} coeff(n) Tⁿ` over `ℚ`. -/
@[ext]
structure QSeries where
  coeff : ℕ → ℚ

namespace QSeries

def zero : QSeries := ⟨fun _ => 0⟩
def one : QSeries := ⟨fun n => if n = 0 then 1 else 0⟩
def const (c : ℚ) : QSeries := ⟨fun n => if n = 0 then c else 0⟩
def add (s t : QSeries) : QSeries := ⟨fun n => s.coeff n + t.coeff n⟩
def neg (s : QSeries) : QSeries := ⟨fun n => -s.coeff n⟩
def sub (s t : QSeries) : QSeries := ⟨fun n => s.coeff n - t.coeff n⟩
def smul (c : ℚ) (s : QSeries) : QSeries := ⟨fun n => c * s.coeff n⟩

/-- Cauchy convolution product `(s * t)_n = ∑_{i=0}^n s_i t_{n-i}`. -/
def mul (s t : QSeries) : QSeries :=
  ⟨fun n => (Finset.range (n + 1)).sum fun i => s.coeff i * t.coeff (n - i)⟩

def pow : QSeries → ℕ → QSeries
  | _, 0 => one
  | s, n + 1 => mul (pow s n) s

/-- Multiplication by `T` (`shift1 s` has `0` at index `0` and `s_k` at `k + 1`). -/
def shift1 (s : QSeries) : QSeries :=
  ⟨fun n => match n with | 0 => 0 | k + 1 => s.coeff k⟩

def tail (s : QSeries) : QSeries :=
  ⟨fun k => s.coeff (k + 1)⟩

/-- Formal indeterminate `T ∈ ℚ[[T]]`. -/
def T : QSeries := shift1 one

/-- Iterated shift `T^v * s`. -/
def iterShift : ℕ → QSeries → QSeries
  | 0, s => s
  | v + 1, s => shift1 (iterShift v s)

theorem sum_range_zero_head (g : ℕ → ℚ) (n : ℕ) :
    (Finset.range (n + 1)).sum g = g 0 + (Finset.range n).sum (fun j => g (j + 1)) := by
  induction n with
  | zero => simp
  | succ _ ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, _root_.add_assoc]

private theorem sum_range_rev (f : ℕ → ℚ) (m : ℕ) :
    (Finset.range m).sum (fun j => f (m - 1 - j)) = (Finset.range m).sum f := by
  induction m with
  | zero => simp
  | succ d ih =>
    rw [sum_range_zero_head, Finset.sum_range_succ]
    have h0 : d + 1 - 1 - 0 = d := by omega
    have hbody : (Finset.range d).sum (fun j => f (d + 1 - 1 - (j + 1))) =
        (Finset.range d).sum (fun j => f (d - 1 - j)) := by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      omega
    rw [h0, hbody, ih, _root_.add_comm]

theorem add_comm (s t : QSeries) : add s t = add t s := by
  ext n; exact _root_.add_comm _ _

theorem add_assoc (a b c : QSeries) : add (add a b) c = add a (add b c) := by
  ext n; exact _root_.add_assoc _ _ _

theorem zero_add (s : QSeries) : add zero s = s := by
  ext n; exact _root_.zero_add _

theorem add_zero (s : QSeries) : add s zero = s := by
  ext n; exact _root_.add_zero _

theorem neg_add_cancel (s : QSeries) : add (neg s) s = zero := by
  ext n; exact _root_.neg_add_cancel _

theorem sub_eq_add_neg (s t : QSeries) : sub s t = add s (neg t) := by
  ext n; exact _root_.sub_eq_add_neg _ _

theorem add_mul (a b c : QSeries) : mul (add a b) c = add (mul a c) (mul b c) := by
  ext n
  unfold mul add
  dsimp only
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro _ _
  ring

theorem mul_add (a b c : QSeries) : mul a (add b c) = add (mul a b) (mul a c) := by
  ext n
  unfold mul add
  dsimp only
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro _ _
  ring

theorem mul_comm (s t : QSeries) : mul s t = mul t s := by
  ext n
  unfold mul
  dsimp only
  rw [← sum_range_rev (fun i => t.coeff i * s.coeff (n - i)) (n + 1)]
  apply Finset.sum_congr rfl
  intro i hi
  have hlt : i < n + 1 := Finset.mem_range.mp hi
  have hidx1 : n + 1 - 1 - i = n - i := by omega
  have hidx2 : n - (n - i) = i := by omega
  rw [hidx1, hidx2]
  ring

theorem const_mul (c : ℚ) (s : QSeries) : mul (const c) s = smul c s := by
  ext n
  unfold mul const smul
  dsimp only
  rw [sum_range_zero_head]
  have htail : (Finset.range n).sum
      (fun j => (if j + 1 = 0 then c else 0) * s.coeff (n - (j + 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro _ _
    simp
  rw [htail]
  simp

theorem one_mul (s : QSeries) : mul one s = s := by
  have h1 : one = const 1 := rfl
  rw [h1, const_mul]
  ext n
  simp [smul]

theorem mul_one (s : QSeries) : mul s one = s := by
  rw [mul_comm, one_mul]

theorem zero_mul (s : QSeries) : mul zero s = zero := by
  have h0 : zero = const 0 := by ext n; simp [zero, const]
  rw [h0, const_mul]
  ext n
  simp [smul, const]

theorem mul_zero (s : QSeries) : mul s zero = zero := by
  rw [mul_comm, zero_mul]

theorem smul_mul_assoc (c : ℚ) (s t : QSeries) : mul (smul c s) t = smul c (mul s t) := by
  ext n
  unfold mul smul
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  ring

theorem shift1_mul (s t : QSeries) : mul (shift1 s) t = shift1 (mul s t) := by
  ext n
  cases n with
  | zero => simp [mul, shift1]
  | succ m =>
    unfold mul shift1
    dsimp only
    rw [sum_range_zero_head]
    have h0 : (0 : ℚ) * t.coeff (m + 1 - 0) = 0 := by ring
    rw [h0, _root_.zero_add]
    apply Finset.sum_congr rfl
    intro j _
    have hsub : m + 1 - (j + 1) = m - j := by omega
    rw [hsub]

private theorem decomp_head_tail (s : QSeries) :
    s = add (const (s.coeff 0)) (shift1 (tail s)) := by
  ext n
  cases n with
  | zero => simp [add, const, shift1]
  | succ _ => simp [add, const, shift1, tail]

theorem mul_assoc (a b c : QSeries) : mul (mul a b) c = mul a (mul b c) := by
  ext n
  induction n generalizing a b c with
  | zero =>
    simp [mul]
    ring
  | succ _ ih =>
    have ha := decomp_head_tail a
    conv_lhs => rw [ha]
    conv_rhs => rw [ha]
    rw [add_mul, add_mul, add_mul, const_mul, smul_mul_assoc, ← const_mul,
        shift1_mul, shift1_mul, shift1_mul]
    unfold add shift1
    dsimp only
    rw [ih (tail a) b c]

instance instCommRing : CommRing QSeries where
  zero := zero
  one := one
  add := add
  neg := neg
  sub := sub
  mul := mul
  npow n s := pow s n
  nsmul n s := smul (n : ℚ) s
  zsmul z s := smul (z : ℚ) s
  natCast n := const (n : ℚ)
  intCast z := const (z : ℚ)
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_comm := add_comm
  neg_add_cancel := neg_add_cancel
  sub_eq_add_neg := sub_eq_add_neg
  nsmul_zero s := by
    ext i; change ((0 : ℕ) : ℚ) * s.coeff i = 0; push_cast; ring
  nsmul_succ n s := by
    ext i; change ((n + 1 : ℕ) : ℚ) * s.coeff i = (n : ℚ) * s.coeff i + s.coeff i
    push_cast; ring
  zsmul_zero' s := by
    ext i; change ((0 : ℤ) : ℚ) * s.coeff i = 0; push_cast; ring
  zsmul_succ' n s := by
    ext i
    change ((Nat.succ n : ℤ) : ℚ) * s.coeff i = ((n : ℤ) : ℚ) * s.coeff i + s.coeff i
    push_cast; ring
  zsmul_neg' n s := by
    ext i
    change ((Int.negSucc n : ℤ) : ℚ) * s.coeff i = -(((n.succ : ℤ) : ℚ) * s.coeff i)
    rw [Int.negSucc_eq]; push_cast; ring
  natCast_zero := by
    ext i
    cases i with
    | zero => change ((0 : ℕ) : ℚ) = 0; norm_num
    | succ _ => rfl
  natCast_succ n := by
    ext i
    cases i with
    | zero => change ((n + 1 : ℕ) : ℚ) = (n : ℚ) + 1; push_cast; ring
    | succ _ => change (0 : ℚ) = 0 + 0; ring
  intCast_ofNat n := by
    ext i
    cases i with
    | zero => change ((n : ℤ) : ℚ) = (n : ℚ); push_cast; rfl
    | succ _ => rfl
  intCast_negSucc n := by
    ext i
    cases i with
    | zero =>
      change ((Int.negSucc n : ℤ) : ℚ) = -((n + 1 : ℕ) : ℚ)
      rw [Int.negSucc_eq]; push_cast; ring
    | succ _ => change (0 : ℚ) = -(0 : ℚ); ring
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  zero_mul := zero_mul
  mul_zero := mul_zero
  left_distrib := mul_add
  right_distrib := add_mul
  mul_comm := mul_comm
  npow_zero _ := rfl
  npow_succ _ _ := rfl

theorem T_mul (s : QSeries) : T * s = shift1 s :=
  (shift1_mul one s).trans (congrArg shift1 (one_mul s))

theorem T_pow_mul (v : ℕ) (s : QSeries) : T ^ v * s = iterShift v s := by
  induction v with
  | zero => exact _root_.one_mul s
  | succ k ih =>
    have hpow : T ^ (k + 1) * s = T * (T ^ k * s) := by
      change (T ^ k * T) * s = T * (T ^ k * s)
      ring
    rw [hpow, ih, T_mul]
    rfl

theorem iterShift_coeff (v : ℕ) (s : QSeries) (n : ℕ) :
    (iterShift v s).coeff n = if n < v then 0 else s.coeff (n - v) := by
  induction v generalizing n with
  | zero => simp [iterShift]
  | succ k ih =>
    cases n with
    | zero => simp [iterShift, shift1]
    | succ m =>
      unfold iterShift shift1
      dsimp only
      rw [ih m]
      have hlt : (m + 1 < k + 1) ↔ (m < k) := by omega
      have hsub : m + 1 - (k + 1) = m - k := by omega
      simp only [hlt, hsub]

theorem T_pow_mul_coeff (v : ℕ) (s : QSeries) (n : ℕ) :
    (T ^ v * s).coeff n = if n < v then 0 else s.coeff (n - v) := by
  rw [T_pow_mul, iterShift_coeff]

/-- Recursive power-series inverse of `u` when `u.coeff 0 ≠ 0`. -/
def invSeriesAux (u : ℕ → ℚ) (n : ℕ) : ℚ :=
  if n = 0 then
    (u 0)⁻¹
  else
    -(u 0)⁻¹ * (Finset.range n).attach.sum fun ⟨i, hi⟩ =>
      have : i < n := Finset.mem_range.mp hi
      invSeriesAux u i * u (n - i)
termination_by n

def invSeries (u : QSeries) : QSeries :=
  ⟨invSeriesAux u.coeff⟩

theorem invSeries_coeff_zero (u : QSeries) :
    (invSeries u).coeff 0 = (u.coeff 0)⁻¹ := by
  unfold invSeries
  dsimp only
  rw [invSeriesAux]
  simp

theorem invSeries_mul_cancel {u : QSeries} (hu : u.coeff 0 ≠ 0) :
    invSeries u * u = 1 := by
  change mul (invSeries u) u = one
  ext n
  cases n with
  | zero =>
    unfold mul one
    dsimp only
    simp [invSeries_coeff_zero, inv_mul_cancel₀ hu]
  | succ m =>
    unfold mul one
    dsimp only
    have hne : m + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    rw [Finset.sum_range_succ, Nat.sub_self]
    unfold invSeries
    dsimp only
    conv_lhs =>
      arg 2; arg 1
      rw [invSeriesAux]
    simp only [hne, ↓reduceIte]
    have hattach :
        ((Finset.range (m + 1)).attach.sum fun x =>
          invSeriesAux u.coeff x.val * u.coeff (m + 1 - x.val)) =
        (Finset.range (m + 1)).sum (fun i =>
          invSeriesAux u.coeff i * u.coeff (m + 1 - i)) := by
      simpa using (Finset.sum_attach (Finset.range (m + 1))
        (fun i => invSeriesAux u.coeff i * u.coeff (m + 1 - i)))
    rw [hattach]
    set S := (Finset.range (m + 1)).sum (fun i =>
      invSeriesAux u.coeff i * u.coeff (m + 1 - i))
    field_simp [hu]
    ring

theorem mul_invSeries_cancel {u : QSeries} (hu : u.coeff 0 ≠ 0) :
    u * invSeries u = 1 := by
  rw [_root_.mul_comm, invSeries_mul_cancel hu]

theorem eq_invSeries_of_mul_eq_one {u w : QSeries} (hu : u.coeff 0 ≠ 0)
    (hw : w * u = 1) : w = invSeries u := by
  calc
    w = w * 1 := (_root_.mul_one w).symm
    _ = w * (u * invSeries u) := by rw [mul_invSeries_cancel hu]
    _ = (w * u) * invSeries u := by ring
    _ = 1 * invSeries u := by rw [hw]
    _ = invSeries u := _root_.one_mul _

theorem invSeries_mul_distrib {u₁ u₂ : QSeries}
    (hu₁ : u₁.coeff 0 ≠ 0) (hu₂ : u₂.coeff 0 ≠ 0) :
    invSeries (u₁ * u₂) = invSeries u₁ * invSeries u₂ := by
  have hu12 : (u₁ * u₂).coeff 0 ≠ 0 := by
    change (mul u₁ u₂).coeff 0 ≠ 0
    unfold mul
    simp [_root_.mul_ne_zero hu₁ hu₂]
  symm
  apply eq_invSeries_of_mul_eq_one hu12
  calc
    (invSeries u₁ * invSeries u₂) * (u₁ * u₂)
      = (invSeries u₁ * u₁) * (invSeries u₂ * u₂) := by ring
    _ = 1 * 1 := by rw [invSeries_mul_cancel hu₁, invSeries_mul_cancel hu₂]
    _ = 1 := _root_.one_mul 1

end QSeries

/-! #### Embedding `toSeries : QPoly → QSeries` -/

private theorem listCoeff_listMul (xs ys : List ℚ) (n : ℕ) :
    listCoeff (listMul xs ys) n =
      (Finset.range (n + 1)).sum fun i => listCoeff xs i * listCoeff ys (n - i) := by
  induction xs generalizing n with
  | nil =>
    simp [listMul, listCoeff]
  | cons a rest ih =>
    cases n with
    | zero =>
      simp [listMul, listCoeff_listAdd, listCoeff_listSmul, listCoeff]
    | succ m =>
      unfold listMul
      rw [listCoeff_listAdd, listCoeff_listSmul, QSeries.sum_range_zero_head]
      change a * listCoeff ys (m + 1) + listCoeff (listMul rest ys) m =
        a * listCoeff ys (m + 1 - 0) +
          (Finset.range (m + 1)).sum
            (fun j => listCoeff rest j * listCoeff ys (m + 1 - (j + 1)))
      rw [ih m, Nat.sub_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      have hsub : m + 1 - (j + 1) = m - j := by omega
      rw [hsub]

/-- Canonical ring embedding of `QPoly` into `QSeries`. -/
def toSeries (p : QPoly) : QSeries := ⟨p.coeff⟩

@[simp] theorem toSeries_zero : toSeries 0 = 0 := rfl

@[simp] theorem toSeries_const (c : ℚ) : toSeries (QPoly.const c) = QSeries.const c := by
  ext n
  change (QPoly.ofList [c]).coeff n = _
  rw [QPoly.coeff_ofList]
  cases n <;> simp [listCoeff, QSeries.const]

@[simp] theorem toSeries_one : toSeries 1 = 1 := toSeries_const 1

@[simp] theorem toSeries_X : toSeries QPoly.X = QSeries.T := by
  ext n
  change (QPoly.ofList [0, 1]).coeff n = _
  rw [QPoly.coeff_ofList]
  cases n with
  | zero => rfl
  | succ k => cases k <;> rfl

@[simp] theorem toSeries_add (p q : QPoly) : toSeries (p + q) = toSeries p + toSeries q := by
  ext n
  change (QPoly.ofList (listAdd p.coeffs q.coeffs)).coeff n = p.coeff n + q.coeff n
  rw [QPoly.coeff_ofList, listCoeff_listAdd]
  rfl

@[simp] theorem toSeries_neg (p : QPoly) : toSeries (-p) = -toSeries p := by
  ext n
  change (QPoly.ofList (listNeg p.coeffs)).coeff n = -p.coeff n
  rw [QPoly.coeff_ofList, listCoeff_listNeg]
  rfl

@[simp] theorem toSeries_mul (p q : QPoly) : toSeries (p * q) = toSeries p * toSeries q := by
  ext n
  change (QPoly.ofList (listMul p.coeffs q.coeffs)).coeff n = _
  rw [QPoly.coeff_ofList, listCoeff_listMul]
  rfl

@[simp] theorem toSeries_pow (p : QPoly) (m : ℕ) : toSeries (p ^ m) = (toSeries p) ^ m := by
  induction m with
  | zero => exact toSeries_one
  | succ k ih =>
    change toSeries ((p ^ k) * p) = ((toSeries p) ^ k) * toSeries p
    rw [toSeries_mul, ih]

/-! ### 2. Computable Laurent Principal Parts (`laurentCoeff`) -/

private theorem taylorShift_ne_zero (a : ℚ) {p : QPoly} (hp : p ≠ 0) :
    QPoly.taylorShift a p ≠ 0 :=
  mt (QPoly.taylorShift_eq_zero_iff a p).mp hp

private theorem taylorShift_add_ring (a : ℚ) (p q : QPoly) :
    QPoly.taylorShift a (p + q) = QPoly.taylorShift a p + QPoly.taylorShift a q :=
  QPoly.taylorShift_add a p q

private theorem taylorShift_mul_ring (a : ℚ) (p q : QPoly) :
    QPoly.taylorShift a (p * q) = QPoly.taylorShift a p * QPoly.taylorShift a q :=
  QPoly.taylorShift_mul a p q

/-- Strip leading zeros from a coefficient list: returns `(v, rest)` where `v` is the vanishing
multiplicity at `T = 0`. -/
def ordZeroList : List ℚ → ℕ × List ℚ
  | [] => (0, [])
  | c :: cs =>
    if c = 0 then
      let p := ordZeroList cs
      (p.1 + 1, p.2)
    else
      (0, c :: cs)

theorem ordZeroList_spec {cs : List ℚ} (ht : isTrimmed cs) (hne : cs ≠ []) :
    isTrimmed (ordZeroList cs).2 ∧
      listCoeff (ordZeroList cs).2 0 ≠ 0 ∧
      (⟨listCoeff cs⟩ : QSeries) =
        QSeries.T ^ (ordZeroList cs).1 * ⟨listCoeff (ordZeroList cs).2⟩ := by
  induction cs with
  | nil => exact absurd rfl hne
  | cons c rest ih =>
    unfold ordZeroList
    split
    · next hc0 =>
      subst hc0
      have hrest_ne : rest ≠ [] := fun hr => by subst hr; exact ht rfl
      have ht_rest : isTrimmed rest := by
        cases rest with
        | nil => exact absurd rfl hrest_ne
        | cons _ _ => exact ht
      obtain ⟨ht2, h0, hser⟩ := ih ht_rest hrest_ne
      refine ⟨ht2, h0, ?_⟩
      have hpow :
          QSeries.T ^ ((ordZeroList rest).1 + 1) * ⟨listCoeff (ordZeroList rest).2⟩ =
            QSeries.shift1 ⟨listCoeff rest⟩ := by
        calc
          QSeries.T ^ ((ordZeroList rest).1 + 1) * ⟨listCoeff (ordZeroList rest).2⟩
            = QSeries.T * (QSeries.T ^ (ordZeroList rest).1 *
                ⟨listCoeff (ordZeroList rest).2⟩) := by
                change (QSeries.T ^ (ordZeroList rest).1 * QSeries.T) * _ = _
                ring
          _ = QSeries.T * ⟨listCoeff rest⟩ := by rw [← hser]
          _ = QSeries.shift1 ⟨listCoeff rest⟩ := QSeries.T_mul _
      rw [hpow]
      ext n
      cases n <;> rfl
    · next hc_ne =>
      refine ⟨ht, hc_ne, (_root_.one_mul _).symm⟩

/-- Pair-level Laurent coefficient `[(B - a)⁻ᵏ] (n(B) / d(B))`. -/
def laurentCoeffPair (a : ℚ) (k : ℕ) (n d : QPoly) : ℚ :=
  if k = 0 ∨ d = 0 then 0
  else
    let dT := QPoly.taylorShift a d
    let vu := ordZeroList dT.coeffs
    if vu.1 < k then 0
    else
      (toSeries (QPoly.taylorShift a n) * QSeries.invSeries ⟨listCoeff vu.2⟩).coeff (vu.1 - k)

/-- **Computable Laurent Coefficient**: extracts `[(B - a)⁻ᵏ] f(B)` (`0` when `k = 0`). -/
def laurentCoeff (a : ℚ) (k : ℕ) (f : QRatFunc) : ℚ :=
  laurentCoeffPair a k f.num f.den

theorem laurentCoeffPair_eq_of_factor (a : ℚ) {k : ℕ} (hk : 1 ≤ k) (n : QPoly)
    {d : QPoly} (hd : d ≠ 0) {w : ℕ} {u : QSeries} (hu : u.coeff 0 ≠ 0)
    (hfac : toSeries (QPoly.taylorShift a d) = QSeries.T ^ w * u) :
    laurentCoeffPair a k n d =
      if w < k then 0
      else (toSeries (QPoly.taylorShift a n) * QSeries.invSeries u).coeff (w - k) := by
  have hk0 : k ≠ 0 := by omega
  unfold laurentCoeffPair
  have hcond : ¬(k = 0 ∨ d = 0) := by simp [hk0, hd]
  simp only [hcond, ↓reduceIte]
  let dT := QPoly.taylorShift a d
  have hdT_ne : dT ≠ 0 := taylorShift_ne_zero a hd
  have hcs_ne : dT.coeffs ≠ [] := mt (QPoly.coeffs_eq_nil_iff dT).mp hdT_ne
  obtain ⟨_, hu0, hspec⟩ := ordZeroList_spec dT.trimmed hcs_ne
  have heq_ser :
      QSeries.T ^ (ordZeroList dT.coeffs).1 * ⟨listCoeff (ordZeroList dT.coeffs).2⟩ =
        QSeries.T ^ w * u :=
    hspec.symm.trans hfac
  have hvw : (ordZeroList dT.coeffs).1 = w := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hc := congrArg (fun s : QSeries => s.coeff (ordZeroList dT.coeffs).1) heq_ser
      rw [QSeries.T_pow_mul_coeff, QSeries.T_pow_mul_coeff] at hc
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, hlt] at hc
      exact hu0 hc
    · have hc := congrArg (fun s : QSeries => s.coeff w) heq_ser
      rw [QSeries.T_pow_mul_coeff, QSeries.T_pow_mul_coeff] at hc
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, hgt] at hc
      exact hu hc.symm
  have hu_eq : (⟨listCoeff (ordZeroList dT.coeffs).2⟩ : QSeries) = u := by
    ext m
    have hc := congrArg (fun s : QSeries => s.coeff (w + m)) heq_ser
    rw [hvw, QSeries.T_pow_mul_coeff, QSeries.T_pow_mul_coeff] at hc
    have hlt : ¬(w + m < w) := by omega
    have hsub : w + m - w = m := by omega
    simp only [hlt, ↓reduceIte, hsub] at hc
    exact hc
  rw [hvw, hu_eq]

/-- Cross-multiplication invariance of `laurentCoeffPair` on unreduced pairs `(n, d)`. -/
theorem laurentCoeffPair_congr (a : ℚ) (k : ℕ) {n₁ d₁ n₂ d₂ : QPoly}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hcross : n₁ * d₂ = n₂ * d₁) :
    laurentCoeffPair a k n₁ d₁ = laurentCoeffPair a k n₂ d₂ := by
  by_cases hk : k = 0
  · subst hk; simp [laurentCoeffPair]
  · have hk1 : 1 ≤ k := by omega
    let dTf := QPoly.taylorShift a d₁
    let dTg := QPoly.taylorShift a d₂
    have hdf_ne : dTf.coeffs ≠ [] :=
      mt (QPoly.coeffs_eq_nil_iff dTf).mp (taylorShift_ne_zero a hd₁)
    have hdg_ne : dTg.coeffs ≠ [] :=
      mt (QPoly.coeffs_eq_nil_iff dTg).mp (taylorShift_ne_zero a hd₂)
    obtain ⟨_, huf, hsf⟩ := ordZeroList_spec dTf.trimmed hdf_ne
    obtain ⟨_, hug, hsg⟩ := ordZeroList_spec dTg.trimmed hdg_ne
    set vf := (ordZeroList dTf.coeffs).1
    set uf : QSeries := ⟨listCoeff (ordZeroList dTf.coeffs).2⟩
    set vg := (ordZeroList dTg.coeffs).1
    set ug : QSeries := ⟨listCoeff (ordZeroList dTg.coeffs).2⟩
    have hsf' : toSeries (QPoly.taylorShift a d₁) = QSeries.T ^ vf * uf := hsf
    have hsg' : toSeries (QPoly.taylorShift a d₂) = QSeries.T ^ vg * ug := hsg
    rw [laurentCoeffPair_eq_of_factor a hk1 n₁ hd₁ huf hsf',
        laurentCoeffPair_eq_of_factor a hk1 n₂ hd₂ hug hsg']
    let Nf := toSeries (QPoly.taylorShift a n₁)
    let Ng := toSeries (QPoly.taylorShift a n₂)
    have hcross_ser : Nf * (QSeries.T ^ vg * ug) = Ng * (QSeries.T ^ vf * uf) := by
      have hp := congrArg (fun p => toSeries (QPoly.taylorShift a p)) hcross
      simp only [taylorShift_mul_ring, toSeries_mul] at hp
      rw [hsf', hsg'] at hp
      exact hp
    let Sf := Nf * QSeries.invSeries uf
    let Sg := Ng * QSeries.invSeries ug
    have hmaster : QSeries.T ^ vg * Sf = QSeries.T ^ vf * Sg := by
      calc
        QSeries.T ^ vg * Sf
          = QSeries.T ^ vg * (Nf * QSeries.invSeries uf) * (ug * QSeries.invSeries ug) := by
              rw [QSeries.mul_invSeries_cancel hug, _root_.mul_one]
        _ = (Nf * (QSeries.T ^ vg * ug)) * (QSeries.invSeries uf * QSeries.invSeries ug) := by
              ring
        _ = (Ng * (QSeries.T ^ vf * uf)) * (QSeries.invSeries uf * QSeries.invSeries ug) := by
              rw [hcross_ser]
        _ = QSeries.T ^ vf * (Ng * QSeries.invSeries ug) * (uf * QSeries.invSeries uf) := by
              ring
        _ = QSeries.T ^ vf * Sg := by
              rw [QSeries.mul_invSeries_cancel huf, _root_.mul_one]
    by_cases hvf : vf < k
    · by_cases hvg : vg < k
      · simp [hvf, hvg]
      · have hc := congrArg (fun s : QSeries => s.coeff (vf + vg - k)) hmaster
        rw [QSeries.T_pow_mul_coeff, QSeries.T_pow_mul_coeff] at hc
        have hlt1 : vf + vg - k < vg := by omega
        have hlt2 : ¬(vf + vg - k < vf) := by omega
        have hsub : vf + vg - k - vf = vg - k := by omega
        simp only [hlt1, hlt2, ↓reduceIte, hsub] at hc
        simp only [hvf, hvg, ↓reduceIte]
        exact hc
    · by_cases hvg : vg < k
      · have hc := congrArg (fun s : QSeries => s.coeff (vf + vg - k)) hmaster
        rw [QSeries.T_pow_mul_coeff, QSeries.T_pow_mul_coeff] at hc
        have hlt1 : ¬(vf + vg - k < vg) := by omega
        have hlt2 : vf + vg - k < vf := by omega
        have hsub : vf + vg - k - vg = vf - k := by omega
        simp only [hlt1, hlt2, ↓reduceIte, hsub] at hc
        simp only [hvf, hvg, ↓reduceIte]
        exact hc
      · have hc := congrArg (fun s : QSeries => s.coeff (vf + vg - k)) hmaster
        rw [QSeries.T_pow_mul_coeff, QSeries.T_pow_mul_coeff] at hc
        have hlt1 : ¬(vf + vg - k < vg) := by omega
        have hlt2 : ¬(vf + vg - k < vf) := by omega
        have hsub1 : vf + vg - k - vg = vf - k := by omega
        have hsub2 : vf + vg - k - vf = vg - k := by omega
        simp only [hlt1, hlt2, ↓reduceIte, hsub1, hsub2] at hc
        simp only [hvf, hvg, ↓reduceIte]
        exact hc

/-- Bridge between reduced `QRatFunc.mkRat n d` and unreduced `laurentCoeffPair`. -/
theorem laurentCoeff_mkRat (a : ℚ) (k : ℕ) {n d : QPoly} (hd : d ≠ 0) :
    laurentCoeff a k (QRatFunc.mkRat n d) = laurentCoeffPair a k n d :=
  laurentCoeffPair_congr a k (QRatFunc.mkRat n d).den_ne_zero hd
    (QRatFunc.mkRat_num_mul_den hd)

/-- Regularity vanishing: if `f.den.eval a ≠ 0`, all polar Laurent coefficients at `a` vanish. -/
theorem laurentCoeff_eq_zero_of_den_eval_ne_zero {a : ℚ} (k : ℕ) {f : QRatFunc}
    (hreg : f.den.eval a ≠ 0) : laurentCoeff a k f = 0 := by
  by_cases hk : k = 0
  · subst hk; simp [laurentCoeff, laurentCoeffPair]
  · have hk1 : 1 ≤ k := by omega
    have hu : (toSeries (QPoly.taylorShift a f.den)).coeff 0 ≠ 0 := by
      change (QPoly.taylorShift a f.den).coeff 0 ≠ 0
      rwa [QPoly.coeff_zero_taylorShift]
    have hfac : toSeries (QPoly.taylorShift a f.den) =
        QSeries.T ^ 0 * toSeries (QPoly.taylorShift a f.den) := (_root_.one_mul _).symm
    unfold laurentCoeff
    rw [laurentCoeffPair_eq_of_factor a hk1 f.num f.den_ne_zero hu hfac]
    simp [Nat.pos_of_ne_zero hk]

@[simp]
theorem laurentCoeff_ofPoly (a : ℚ) (k : ℕ) (p : QPoly) :
    laurentCoeff a k (QRatFunc.ofPoly p) = 0 :=
  laurentCoeff_eq_zero_of_den_eval_ne_zero k (by simp [QRatFunc.ofPoly])

@[simp]
theorem laurentCoeff_zero_func (a : ℚ) (k : ℕ) : laurentCoeff a k 0 = 0 :=
  laurentCoeff_ofPoly a k 0

@[simp]
theorem laurentCoeff_const (a c : ℚ) (k : ℕ) : laurentCoeff a k (QRatFunc.const c) = 0 :=
  laurentCoeff_ofPoly a k (QPoly.const c)

theorem laurentCoeff_add (a : ℚ) (k : ℕ) (f g : QRatFunc) :
    laurentCoeff a k (f + g) = laurentCoeff a k f + laurentCoeff a k g := by
  by_cases hk : k = 0
  · subst hk; simp [laurentCoeff, laurentCoeffPair]
  · have hk1 : 1 ≤ k := by omega
    have hfg_den : f.den * g.den ≠ 0 := QPoly.mul_ne_zero_ring f.den_ne_zero g.den_ne_zero
    change laurentCoeff a k (QRatFunc.mkRat (f.num * g.den + g.num * f.den) (f.den * g.den)) = _
    rw [laurentCoeff_mkRat a k hfg_den]
    let dTf := QPoly.taylorShift a f.den
    let dTg := QPoly.taylorShift a g.den
    have hdf_ne : dTf.coeffs ≠ [] :=
      mt (QPoly.coeffs_eq_nil_iff dTf).mp (taylorShift_ne_zero a f.den_ne_zero)
    have hdg_ne : dTg.coeffs ≠ [] :=
      mt (QPoly.coeffs_eq_nil_iff dTg).mp (taylorShift_ne_zero a g.den_ne_zero)
    obtain ⟨_, huf, hsf⟩ := ordZeroList_spec dTf.trimmed hdf_ne
    obtain ⟨_, hug, hsg⟩ := ordZeroList_spec dTg.trimmed hdg_ne
    set vf := (ordZeroList dTf.coeffs).1
    set uf : QSeries := ⟨listCoeff (ordZeroList dTf.coeffs).2⟩
    set vg := (ordZeroList dTg.coeffs).1
    set ug : QSeries := ⟨listCoeff (ordZeroList dTg.coeffs).2⟩
    have hsf' : toSeries (QPoly.taylorShift a f.den) = QSeries.T ^ vf * uf := hsf
    have hsg' : toSeries (QPoly.taylorShift a g.den) = QSeries.T ^ vg * ug := hsg
    have hu12 : (uf * ug).coeff 0 ≠ 0 := by
      change (QSeries.mul uf ug).coeff 0 ≠ 0
      unfold QSeries.mul
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero]
      exact _root_.mul_ne_zero huf hug
    have hfac12 :
        toSeries (QPoly.taylorShift a (f.den * g.den)) = QSeries.T ^ (vf + vg) * (uf * ug) := by
      rw [taylorShift_mul_ring, toSeries_mul, hsf', hsg', pow_add]
      ring
    unfold laurentCoeff
    rw [laurentCoeffPair_eq_of_factor a hk1 _ hfg_den hu12 hfac12,
        laurentCoeffPair_eq_of_factor a hk1 f.num f.den_ne_zero huf hsf',
        laurentCoeffPair_eq_of_factor a hk1 g.num g.den_ne_zero hug hsg']
    let Nf := toSeries (QPoly.taylorShift a f.num)
    let Ng := toSeries (QPoly.taylorShift a g.num)
    have hnum_ser :
        toSeries (QPoly.taylorShift a (f.num * g.den + g.num * f.den)) *
            QSeries.invSeries (uf * ug) =
          QSeries.T ^ vg * (Nf * QSeries.invSeries uf) +
            QSeries.T ^ vf * (Ng * QSeries.invSeries ug) := by
      rw [taylorShift_add_ring, taylorShift_mul_ring, taylorShift_mul_ring,
          toSeries_add, toSeries_mul, toSeries_mul, hsg', hsf',
          QSeries.invSeries_mul_distrib huf hug]
      calc
        (Nf * (QSeries.T ^ vg * ug) + Ng * (QSeries.T ^ vf * uf)) *
            (QSeries.invSeries uf * QSeries.invSeries ug)
          = QSeries.T ^ vg * (Nf * QSeries.invSeries uf) * (ug * QSeries.invSeries ug) +
              QSeries.T ^ vf * (Ng * QSeries.invSeries ug) * (uf * QSeries.invSeries uf) := by
              ring
        _ = QSeries.T ^ vg * (Nf * QSeries.invSeries uf) +
              QSeries.T ^ vf * (Ng * QSeries.invSeries ug) := by
              rw [QSeries.mul_invSeries_cancel hug, QSeries.mul_invSeries_cancel huf,
                  _root_.mul_one, _root_.mul_one]
    rw [hnum_ser]
    by_cases hsum : vf + vg < k
    · have hvf : vf < k := by omega
      have hvg : vg < k := by omega
      simp [hsum, hvf, hvg]
    · simp only [hsum, ↓reduceIte]
      change (QSeries.T ^ vg * (Nf * QSeries.invSeries uf)).coeff (vf + vg - k) +
          (QSeries.T ^ vf * (Ng * QSeries.invSeries ug)).coeff (vf + vg - k) = _
      rw [QSeries.T_pow_mul_coeff, QSeries.T_pow_mul_coeff]
      have h1 : (vf + vg - k < vg) ↔ (vf < k) := by omega
      have h2 : (vf + vg - k < vf) ↔ (vg < k) := by omega
      have hs1 : vf + vg - k - vg = vf - k := by omega
      have hs2 : vf + vg - k - vf = vg - k := by omega
      simp only [h1, h2, hs1, hs2]
      rfl

theorem laurentCoeff_smul (a c : ℚ) (k : ℕ) (f : QRatFunc) :
    laurentCoeff a k (QRatFunc.smul c f) = c * laurentCoeff a k f := by
  have hsmul_eq : QRatFunc.smul c f = QRatFunc.mkRat (QPoly.const c * f.num) f.den := by
      unfold QRatFunc.smul
      conv_lhs =>
        rw [show QRatFunc.const c = QRatFunc.mkRat (QPoly.const c) 1 from
              (QRatFunc.mkRat_one_right (QPoly.const c)).symm,
            ← QRatFunc.mkRat_num_den f,
            QRatFunc.mul_mkRat QPoly.one_ne_zero_ring f.den_ne_zero, _root_.one_mul]
  rw [hsmul_eq, laurentCoeff_mkRat a k f.den_ne_zero]
  unfold laurentCoeff laurentCoeffPair
  by_cases hk : k = 0
  · subst hk; simp
  · have hcond : ¬(k = 0 ∨ f.den = 0) := by simp [hk, f.den_ne_zero]
    simp only [hcond, ↓reduceIte]
    split
    · ring
    · rw [taylorShift_mul_ring, QPoly.taylorShift_const, toSeries_mul, toSeries_const,
          _root_.mul_assoc]
      change (QSeries.mul (QSeries.const c) _).coeff _ = c * _
      rw [QSeries.const_mul]
      rfl

theorem laurentCoeff_const_mul (a c : ℚ) (k : ℕ) (f : QRatFunc) :
    laurentCoeff a k (QRatFunc.const c * f) = c * laurentCoeff a k f :=
  laurentCoeff_smul a c k f

theorem laurentCoeff_neg (a : ℚ) (k : ℕ) (f : QRatFunc) :
    laurentCoeff a k (-f) = -laurentCoeff a k f := by
  have hneg : -f = QRatFunc.smul (-1) f := by
    change -f = QRatFunc.const (-1) * f
    have hc1 : QRatFunc.const (-1) = (-1 : QRatFunc) := by
      change QRatFunc.const (-1) = -QRatFunc.const 1
      apply QRatFunc.ext _ rfl
      exact QPoly.eq_of_eval_eq fun x => by simp
    rw [hc1]
    ring
  rw [hneg, laurentCoeff_smul]
  ring

theorem laurentCoeff_sub (a : ℚ) (k : ℕ) (f g : QRatFunc) :
    laurentCoeff a k (f - g) = laurentCoeff a k f - laurentCoeff a k g := by
  rw [sub_eq_add_neg, laurentCoeff_add, laurentCoeff_neg, _root_.sub_eq_add_neg]

/-- **General Shift Covariance of Laurent Coefficients**:
`[(B - (a - b))⁻ᵏ] f(b + B) = [(B - a)⁻ᵏ] f(B)`. -/
theorem laurentCoeff_shiftBy (a b : ℚ) (k : ℕ) (f : QRatFunc) :
    laurentCoeff (a - b) k (QRatFunc.shiftBy b f) = laurentCoeff a k f := by
  unfold QRatFunc.shiftBy
  have hsh_den : QPoly.taylorShift b f.den ≠ 0 := taylorShift_ne_zero b f.den_ne_zero
  rw [laurentCoeff_mkRat (a - b) k hsh_den]
  unfold laurentCoeff laurentCoeffPair
  have hab : b + (a - b) = a := by ring
  by_cases hk : k = 0
  · subst hk; simp
  · have hc1 : ¬(k = 0 ∨ QPoly.taylorShift b f.den = 0) := by simp [hk, hsh_den]
    have hc2 : ¬(k = 0 ∨ f.den = 0) := by simp [hk, f.den_ne_zero]
    simp only [hc1, hc2, ↓reduceIte, QPoly.taylorShift_taylorShift, hab]

/-- Unit-step specialization: `[(B - (a - 1))⁻ᵏ] f(B + 1) = [(B - a)⁻ᵏ] f(B)`. -/
theorem laurentCoeff_shift (a : ℚ) (k : ℕ) (f : QRatFunc) :
    laurentCoeff (a - 1) k f.shift = laurentCoeff a k f :=
  laurentCoeff_shiftBy a 1 k f

/-- Exact Laurent evaluation on elementary polar basis `1 / (B - r)^m` (`k, m ≥ 1`). -/
theorem laurentCoeff_linPow (a r : ℚ) {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (_hm : 1 ≤ m) :
    laurentCoeff a k (QRatFunc.linPow r m) =
      if a = r then (if k = m then 1 else 0) else 0 := by
  by_cases har : a = r
  · subst har
    simp only [↓reduceIte]
    have hlin_shift : QPoly.taylorShift a (QPoly.X - QPoly.const a) = QPoly.X :=
      QPoly.eq_of_eval_eq fun t => by simp
    have hpow_shift : ∀ d : ℕ,
        QPoly.taylorShift a ((QPoly.X - QPoly.const a) ^ d) = QPoly.X ^ d := by
      intro d
      induction d with
      | zero => exact QPoly.eq_of_eval_eq fun t => by simp
      | succ j ih =>
        change QPoly.taylorShift a (((QPoly.X - QPoly.const a) ^ j) *
          (QPoly.X - QPoly.const a)) = (QPoly.X ^ j) * QPoly.X
        rw [taylorShift_mul_ring, ih, hlin_shift]
    have hfac :
        toSeries (QPoly.taylorShift a (QRatFunc.linPow a m).den) = QSeries.T ^ m * 1 := by
      change toSeries (QPoly.taylorShift a ((QPoly.X - QPoly.const a) ^ m)) = _
      rw [hpow_shift m, toSeries_pow, toSeries_X, _root_.mul_one]
    have hu1 : (1 : QSeries).coeff 0 ≠ 0 := by
      change QSeries.one.coeff 0 ≠ 0
      simp [QSeries.one]
    have hinv1 : QSeries.invSeries 1 = 1 :=
      (QSeries.eq_invSeries_of_mul_eq_one hu1 (_root_.one_mul 1)).symm
    unfold laurentCoeff
    rw [laurentCoeffPair_eq_of_factor a hk (QRatFunc.linPow a m).num
      (QRatFunc.linPow a m).den_ne_zero hu1 hfac]
    change (if m < k then 0 else
      (toSeries (QPoly.taylorShift a 1) * QSeries.invSeries 1).coeff (m - k)) = _
    have ht1 : QPoly.taylorShift a 1 = 1 := QPoly.taylorShift_one a
    rw [ht1, toSeries_one, hinv1, _root_.one_mul]
    by_cases hmk : m < k
    · have hne : k ≠ m := by omega
      simp [hmk, hne]
    · simp only [hmk, ↓reduceIte]
      change QSeries.one.coeff (m - k) = _
      unfold QSeries.one
      dsimp only
      have hiff : (m - k = 0) ↔ (k = m) := by omega
      simp only [hiff]
  · simp only [har, ↓reduceIte]
    apply laurentCoeff_eq_zero_of_den_eval_ne_zero
    change ((QPoly.X - QPoly.const r) ^ m).eval a ≠ 0
    have hpow : ((QPoly.X - QPoly.const r) ^ m).eval a = (a - r) ^ m := by
      change (QPoly.pow (QPoly.X - QPoly.const r) m).eval a = (a - r) ^ m
      rw [QPoly.eval_pow, QPoly.eval_sub_ring, QPoly.eval_X, QPoly.eval_const]
    rw [hpow]
    have hne : a - r ≠ 0 := sub_ne_zero.mpr har
    exact pow_ne_zero m hne

/-! ### 3. Orbital Laurent Functional (`orbitalResidue`) & Discrete Stokes' Theorem -/

/-- Constructive sum of `g n` over integer interval `n ∈ [a, b)`. -/
def intRangeSum (g : ℤ → ℚ) (a b : ℤ) : ℚ :=
  (Finset.range (b - a).toNat).sum fun j => g (a + (j : ℤ))

theorem intRangeSum_self (g : ℤ → ℚ) (a : ℤ) : intRangeSum g a a = 0 := by
  simp [intRangeSum]

theorem intRangeSum_succ_right {a b : ℤ} (hab : a ≤ b) (g : ℤ → ℚ) :
    intRangeSum g a (b + 1) = intRangeSum g a b + g b := by
  have hlen : (b + 1 - a).toNat = (b - a).toNat + 1 := by omega
  unfold intRangeSum
  rw [hlen, Finset.sum_range_succ]
  have hidx : a + (((b - a).toNat : ℕ) : ℤ) = b := by omega
  rw [hidx]

theorem intRangeSum_add_adjacent {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) (g : ℤ → ℚ) :
    intRangeSum g a b + intRangeSum g b c = intRangeSum g a c := by
  have hd : c = b + ((c - b).toNat : ℤ) := by omega
  rw [hd]
  generalize (c - b).toNat = d
  induction d with
  | zero => simp [intRangeSum_self]
  | succ m ih =>
    have hbm : b ≤ b + (m : ℤ) := by omega
    have hstep : b + ((m + 1 : ℕ) : ℤ) = (b + (m : ℤ)) + 1 := by push_cast; ring
    rw [hstep, intRangeSum_succ_right hbm, intRangeSum_succ_right (le_trans hab hbm),
        ← _root_.add_assoc, ih]

theorem intRangeSum_sub_telescope {a b : ℤ} (hab : a ≤ b) (g : ℤ → ℚ) :
    intRangeSum (fun n => g (n + 1) - g n) a b = g b - g a := by
  have hd : b = a + ((b - a).toNat : ℤ) := by omega
  rw [hd]
  generalize (b - a).toNat = d
  induction d with
  | zero => simp [intRangeSum_self]
  | succ m ih =>
    have ham : a ≤ a + (m : ℤ) := by omega
    have hstep : a + ((m + 1 : ℕ) : ℤ) = (a + (m : ℤ)) + 1 := by push_cast; ring
    rw [hstep, intRangeSum_succ_right ham, ih]
    ring

theorem intRangeSum_eq_zero_of_zero {a b : ℤ} {g : ℤ → ℚ}
    (hg : ∀ n : ℤ, a ≤ n → n < b → g n = 0) : intRangeSum g a b = 0 := by
  unfold intRangeSum
  apply Finset.sum_eq_zero
  intro j hj
  have hj' : j < (b - a).toNat := Finset.mem_range.mp hj
  exact hg (a + (j : ℤ)) (by omega) (by omega)

private theorem abs_tri_local (a b : ℚ) : |a + b| ≤ |a| + |b| := by
  have ha : -|a| ≤ a ∧ a ≤ |a| := by
    rcases le_or_gt 0 a with h | h
    · rw [abs_of_nonneg h]; constructor <;> linarith
    · rw [abs_of_neg h]; constructor <;> linarith
  have hb : -|b| ≤ b ∧ b ≤ |b| := by
    rcases le_or_gt 0 b with h | h
    · rw [abs_of_nonneg h]; constructor <;> linarith
    · rw [abs_of_neg h]; constructor <;> linarith
  rw [abs_le]
  constructor <;> linarith

/-- Computable window bound `M` outside which `f.den(c + n) ≠ 0` for all `n ∈ ℤ` (`|n| ≥ M`). -/
def orbitalBound (c : ℚ) (f : QRatFunc) : ℕ :=
  QPoly.natUpper (f.den.rootBound + |c|)

theorem den_eval_ne_zero_outside_orbitalBound (c : ℚ) (f : QRatFunc) {n : ℤ}
    (hn : (orbitalBound c f : ℤ) ≤ n.natAbs) :
    f.den.eval (c + (n : ℚ)) ≠ 0 := by
  have hlt : f.den.rootBound + |c| < (orbitalBound c f : ℚ) := QPoly.lt_natUpper _
  have hn_abs : (orbitalBound c f : ℚ) ≤ |(n : ℚ)| := by
    have hz : ((orbitalBound c f : ℕ) : ℚ) ≤ (n.natAbs : ℚ) := Nat.cast_le.mpr (by omega)
    have habs_eq : |(n : ℚ)| = (n.natAbs : ℚ) := by
      rcases le_or_gt 0 n with hnn | hneg
      · have h1 : ((n.natAbs : ℤ) : ℚ) = (n : ℚ) := by
          exact_mod_cast Int.natAbs_of_nonneg hnn
        rw [Int.cast_natCast] at h1
        rw [abs_of_nonneg (by exact_mod_cast hnn), h1]
      · have h1 : ((n.natAbs : ℤ) : ℚ) = ((-n : ℤ) : ℚ) := by
          exact_mod_cast (by omega : (n.natAbs : ℤ) = -n)
        rw [Int.cast_natCast, Int.cast_neg] at h1
        rw [abs_of_neg (by exact_mod_cast hneg), h1]
    linarith
  have htri : |(n : ℚ)| ≤ |c| + |c + (n : ℚ)| := by
    have ht := abs_tri_local (-c) (c + (n : ℚ))
    have hadd : (-c) + (c + (n : ℚ)) = (n : ℚ) := by ring
    rwa [hadd, abs_neg] at ht
  apply QPoly.eval_ne_zero_of_rootBound_le f.den_ne_zero
  linarith

/-- **Computable Orbital Laurent Functional**:
`Orb_{c + ℤ, k}(f) = ∑_{n ∈ ℤ} [(B - (c + n))⁻ᵏ] f(B)`. -/
def orbitalResidue (c : ℚ) (k : ℕ) (f : QRatFunc) : ℚ :=
  let M : ℤ := orbitalBound c f
  intRangeSum (fun n => laurentCoeff (c + (n : ℚ)) k f) (-M) (M + 1)

theorem orbitalResidue_eq_window (c : ℚ) (k : ℕ) (f : QRatFunc) {N : ℕ}
    (hN : orbitalBound c f ≤ N) :
    orbitalResidue c k f =
      intRangeSum (fun n => laurentCoeff (c + (n : ℚ)) k f) (-(N : ℤ)) ((N : ℤ) + 1) := by
  unfold orbitalResidue
  set M : ℕ := orbitalBound c f
  have h1 : -(N : ℤ) ≤ -(M : ℤ) := by omega
  have h2 : -(M : ℤ) ≤ (M : ℤ) + 1 := by omega
  have h3 : (M : ℤ) + 1 ≤ (N : ℤ) + 1 := by omega
  let g : ℤ → ℚ := fun n => laurentCoeff (c + (n : ℚ)) k f
  have hleft : intRangeSum g (-(N : ℤ)) (-(M : ℤ)) = 0 :=
    intRangeSum_eq_zero_of_zero fun n _ hlt =>
      laurentCoeff_eq_zero_of_den_eval_ne_zero k
        (den_eval_ne_zero_outside_orbitalBound c f (by omega))
  have hright : intRangeSum g ((M : ℤ) + 1) ((N : ℤ) + 1) = 0 :=
    intRangeSum_eq_zero_of_zero fun n hge _ =>
      laurentCoeff_eq_zero_of_den_eval_ne_zero k
        (den_eval_ne_zero_outside_orbitalBound c f (by omega))
  have hadj1 := intRangeSum_add_adjacent h1 h2 g
  have hadj2 := intRangeSum_add_adjacent (le_trans h1 h2) h3 g
  linarith

@[simp]
theorem orbitalResidue_ofPoly (c : ℚ) (k : ℕ) (p : QPoly) :
    orbitalResidue c k (QRatFunc.ofPoly p) = 0 := by
  unfold orbitalResidue
  exact intRangeSum_eq_zero_of_zero fun _ _ _ => laurentCoeff_ofPoly _ k p

@[simp]
theorem orbitalResidue_zero (c : ℚ) (k : ℕ) : orbitalResidue c k 0 = 0 :=
  orbitalResidue_ofPoly c k 0

@[simp]
theorem orbitalResidue_const (c a : ℚ) (k : ℕ) : orbitalResidue c k (QRatFunc.const a) = 0 :=
  orbitalResidue_ofPoly c k (QPoly.const a)

theorem orbitalResidue_add (c : ℚ) (k : ℕ) (f g : QRatFunc) :
    orbitalResidue c k (f + g) = orbitalResidue c k f + orbitalResidue c k g := by
  let N := max (orbitalBound c (f + g)) (max (orbitalBound c f) (orbitalBound c g))
  rw [orbitalResidue_eq_window c k (f + g) (N := N) (le_max_left _ _),
        orbitalResidue_eq_window c k f (N := N) (le_trans (le_max_left _ _) (le_max_right _ _)),
        orbitalResidue_eq_window c k g (N := N) (le_trans (le_max_right _ _) (le_max_right _ _))]
  unfold intRangeSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro _ _
  exact laurentCoeff_add _ k f g

theorem orbitalResidue_neg (c : ℚ) (k : ℕ) (f : QRatFunc) :
    orbitalResidue c k (-f) = -orbitalResidue c k f := by
  let N := max (orbitalBound c (-f)) (orbitalBound c f)
  rw [orbitalResidue_eq_window c k (-f) (N := N) (le_max_left _ _),
        orbitalResidue_eq_window c k f (N := N) (le_max_right _ _)]
  unfold intRangeSum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro _ _
  exact laurentCoeff_neg _ k f

theorem orbitalResidue_sub (c : ℚ) (k : ℕ) (f g : QRatFunc) :
    orbitalResidue c k (f - g) = orbitalResidue c k f - orbitalResidue c k g := by
  rw [sub_eq_add_neg, orbitalResidue_add, orbitalResidue_neg, _root_.sub_eq_add_neg]

theorem orbitalResidue_smul (c a : ℚ) (k : ℕ) (f : QRatFunc) :
    orbitalResidue c k (QRatFunc.smul a f) = a * orbitalResidue c k f := by
  let N := max (orbitalBound c (QRatFunc.smul a f)) (orbitalBound c f)
  rw [orbitalResidue_eq_window c k (QRatFunc.smul a f) (N := N) (le_max_left _ _),
      orbitalResidue_eq_window c k f (N := N) (le_max_right _ _)]
  unfold intRangeSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  exact laurentCoeff_smul _ a k f

theorem orbitalResidue_const_mul (c a : ℚ) (k : ℕ) (f : QRatFunc) :
    orbitalResidue c k (QRatFunc.const a * f) = a * orbitalResidue c k f :=
  orbitalResidue_smul c a k f

/-- **Discrete Stokes' Theorem (`Orb(ΔR) = 0`)**:
Every exact forward difference `ΔR(B) = R(B + 1) - R(B)` has strictly zero orbital residue on
every coset `c + ℤ` and at every pole order `k`. -/
theorem orbitalResidue_delta_eq_zero (c : ℚ) (k : ℕ) (R : QRatFunc) :
    orbitalResidue c k R.delta = 0 := by
  let N : ℕ := max (orbitalBound c R.delta) (orbitalBound c R + 1)
  have hNR : orbitalBound c R + 1 ≤ N := le_max_right _ _
  rw [orbitalResidue_eq_window c k R.delta (N := N) (le_max_left _ _)]
  let g : ℤ → ℚ := fun n => laurentCoeff (c + (n : ℚ)) k R
  have hcongr :
      intRangeSum (fun n => laurentCoeff (c + (n : ℚ)) k R.delta) (-(N : ℤ)) ((N : ℤ) + 1) =
        intRangeSum (fun n => g (n + 1) - g n) (-(N : ℤ)) ((N : ℤ) + 1) := by
    unfold intRangeSum
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [QRatFunc.delta, g]
    rw [laurentCoeff_sub]
    have hsh : c + (((-(N : ℤ) + (j : ℤ)) + 1 : ℤ) : ℚ) - 1 =
        c + (((-(N : ℤ) + (j : ℤ)) : ℤ) : ℚ) := by push_cast; ring
    conv_lhs =>
      arg 1
      rw [← hsh, laurentCoeff_shift]
  rw [hcongr, intRangeSum_sub_telescope (by omega)]
  have hhi : g ((N : ℤ) + 1) = 0 :=
    laurentCoeff_eq_zero_of_den_eval_ne_zero k
      (den_eval_ne_zero_outside_orbitalBound c R (by omega))
  have hlo : g (-(N : ℤ)) = 0 :=
    laurentCoeff_eq_zero_of_den_eval_ne_zero k
      (den_eval_ne_zero_outside_orbitalBound c R (by omega))
  rw [hhi, hlo, sub_self]

/-- Exact orbital residue of `1 / (B - r)^m` (`k, m ≥ 1`) when `r ∈ c + ℤ`. -/
theorem orbitalResidue_linPow_of_mem_coset {c r : ℚ} {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    {z : ℤ} (hz : r = c + (z : ℚ)) :
    orbitalResidue c k (QRatFunc.linPow r m) = if k = m then 1 else 0 := by
  let f := QRatFunc.linPow r m
  let N : ℕ := max (orbitalBound c f) z.natAbs
  have hzN : z.natAbs ≤ N := le_max_right _ _
  rw [orbitalResidue_eq_window c k f (N := N) (le_max_left _ _)]
  have hz_lo : -(N : ℤ) ≤ z := by omega
  have hz_hi : z < (N : ℤ) + 1 := by omega
  let g : ℤ → ℚ := fun n => laurentCoeff (c + (n : ℚ)) k f
  rw [← intRangeSum_add_adjacent hz_lo (le_of_lt hz_hi) g,
      ← intRangeSum_add_adjacent (by omega : z ≤ z + 1) (by omega : z + 1 ≤ (N : ℤ) + 1) g]
  have hleft : intRangeSum g (-(N : ℤ)) z = 0 :=
    intRangeSum_eq_zero_of_zero fun n _ hlt => by
      dsimp [g, f]
      rw [laurentCoeff_linPow _ r hk hm]
      have hne : c + (n : ℚ) ≠ r := by
        rw [hz]; intro heq
        have hzi : n = z := Int.cast_injective (by linarith : (n : ℚ) = (z : ℚ))
        omega
      simp [hne]
  have hright : intRangeSum g (z + 1) ((N : ℤ) + 1) = 0 :=
    intRangeSum_eq_zero_of_zero fun n hge _ => by
      dsimp [g, f]
      rw [laurentCoeff_linPow _ r hk hm]
      have hne : c + (n : ℚ) ≠ r := by
        rw [hz]; intro heq
        have hzi : n = z := Int.cast_injective (by linarith : (n : ℚ) = (z : ℚ))
        omega
      simp [hne]
  have hmid : intRangeSum g z (z + 1) = if k = m then 1 else 0 := by
    rw [intRangeSum_succ_right (le_refl z), intRangeSum_self, _root_.zero_add]
    dsimp [g, f]
    rw [← hz, laurentCoeff_linPow r r hk hm]
    simp
  rw [hleft, hmid, hright]
  ring

/-- Exact orbital residue of `1 / (B - r)^m` (`k, m ≥ 1`) when `r ∉ c + ℤ`. -/
theorem orbitalResidue_linPow_of_not_mem_coset {c r : ℚ} {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hnot : ∀ z : ℤ, r ≠ c + (z : ℚ)) :
    orbitalResidue c k (QRatFunc.linPow r m) = 0 := by
  unfold orbitalResidue
  apply intRangeSum_eq_zero_of_zero
  intro n _ _
  rw [laurentCoeff_linPow _ r hk hm]
  have hne : c + (n : ℚ) ≠ r := (hnot n).symm
  simp [hne]

/-! ### 4. Finite Sums of `QRatFunc` Expressions (`ratFuncRangeSum`) -/

/-- Sum of `QRatFunc` expressions `f j` over `j ∈ [0, d)`. -/
def ratFuncRangeSum (f : ℕ → QRatFunc) : ℕ → QRatFunc
  | 0 => 0
  | d + 1 => ratFuncRangeSum f d + f d

theorem orbitalResidue_ratFuncRangeSum (c : ℚ) (k : ℕ) (f : ℕ → QRatFunc) (d : ℕ) :
    orbitalResidue c k (ratFuncRangeSum f d) =
      (Finset.range d).sum (fun j => orbitalResidue c k (f j)) := by
  induction d with
  | zero => simp [ratFuncRangeSum]
  | succ m ih =>
    unfold ratFuncRangeSum
    rw [orbitalResidue_add, ih, Finset.sum_range_succ]

theorem eval_ratFuncRangeSum {f : ℕ → QRatFunc} {x : ℚ} (d : ℕ)
    (hden : ∀ j < d, (f j).den.eval x ≠ 0) :
    (ratFuncRangeSum f d).den.eval x ≠ 0 ∧
      (ratFuncRangeSum f d).eval x = (Finset.range d).sum (fun j => (f j).eval x) := by
  induction d with
  | zero =>
    refine ⟨?_, by simp [ratFuncRangeSum]⟩
    change (1 : QPoly).eval x ≠ 0
    simp
  | succ m ih =>
    obtain ⟨hden_m, hev_m⟩ := ih fun j hj => hden j (by omega)
    obtain ⟨hden_add, hev_add⟩ :=
      QRatFunc.eval_add_of_den_ne hden_m (hden m (Nat.lt_succ_self m))
    unfold ratFuncRangeSum
    refine ⟨hden_add, ?_⟩
    rw [hev_add, hev_m, Finset.sum_range_succ]

end Expr

end ConstructiveContinuum
