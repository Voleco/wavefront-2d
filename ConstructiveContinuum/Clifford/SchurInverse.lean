/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Clifford.CayleyRotor
public import ConstructiveContinuum.Horizon.ExteriorFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choice-Free `O(n³)` Block LDU / Schur Complement Matrix Inversion (`SchurInverse`)

File path: `ConstructiveContinuum/Clifford/SchurInverse.lean`

This file constructs the arbitrary-dimension matrix algebra `CMat n` over the `i`-free planar
field `RatComplex` and implements an `O(n³)` array-memoized Block LDU / Schur complement solver
(`schurInv`)---100% computable via `#eval`, requiring zero pivoting, zero `Fintype`, zero `Real`,
and zero `Classical.choice`:
1. **`*-Ring` Matrix Algebra (`CMat n`)**: Exact `Ring (CMat n)` instance, conjugate transpose
   `matDag` (`(A * B)† = B† * A†`), sesquilinear inner product `vecDot`, and squared norm
   `vecNormSq`.
2. **Strict Accretivity Invariant (`IsStrictlyAccretive`)**: `∀ v, |v|² ≤ Re ⟨v, M v⟩`.
   * Holds unconditionally for `1 + A` whenever `A† = -A` (e.g. `A = τ J H` for Hermitian `H`);
   * Forces the leading pivot to satisfy `1 ≤ (M 0 0).re` (hence `M 0 0 ≠ 0`, zero pivoting!);
   * Descends intact to the `(n - 1) × (n - 1)` Schur complement `schurComp M` and to `matDag M`.
3. **Exact Two-Sided Invertibility & Adjoint Commutation**:
   `M * schurInv M = 1`, `schurInv M * M = 1`, and `matDag (schurInv M) = schurInv (matDag M)`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Clifford

open Valuation Valuation.RatComplex Horizon

/-! ### 1. Structural `finSum` Helpers, Vectors `CVec n`, and Matrices `CMat n` -/

theorem finSum_ofRat : {n : ℕ} → (f : Fin n → ℚ) →
    finSum (fun i => ofRat (f i)) = ofRat (finSum f)
  | 0, _ => rfl
  | _ + 1, f => by
    unfold finSum
    dsimp only
    rw [finSum_ofRat (fun j => f j.succ), ← ofRat_add]

theorem finSum_conj : {n : ℕ} → (f : Fin n → RatComplex) →
    (finSum f).conj = finSum (fun i => (f i).conj)
  | 0, _ => rfl
  | _ + 1, f => by
    unfold finSum
    dsimp only
    rw [conj_add, finSum_conj (fun j => f j.succ)]

theorem finSum_nonneg_rat : {n : ℕ} → {f : Fin n → ℚ} → (∀ i, 0 ≤ f i) → 0 ≤ finSum f
  | 0, _, _ => le_refl 0
  | _ + 1, f, hf => by
    unfold finSum
    exact add_nonneg (hf 0) (finSum_nonneg_rat fun j => hf j.succ)

/-- Constructive Kronecker delta collapse `∑_j (if j = i then f j else 0) = f i`. -/
theorem finSum_ite_eq {R : Type*} [AddCommMonoid R] :
    {n : ℕ} → (i : Fin n) → (f : Fin n → R) →
    finSum (fun j => if j = i then f j else 0) = f i
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, f => by
    unfold finSum
    dsimp only
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · simp only [↓reduceIte]
      have htail : finSum (fun j : Fin n => if j.succ = 0 then f j.succ else 0) = 0 := by
        apply finSum_eq_zero
        intro j
        split
        · next h =>
          exfalso
          have hv : j.val + 1 = 0 := congrArg Fin.val h
          omega
        · rfl
      rw [htail, add_zero]
    · have h0 : ¬((0 : Fin (n + 1)) = i'.succ) := by
        intro h
        have hv : 0 = i'.val + 1 := congrArg Fin.val h
        omega
      have hhead : (if (0 : Fin (n + 1)) = i'.succ then f 0 else 0) = 0 := by
        split
        · next h => exact absurd h h0
        · rfl
      rw [hhead, zero_add]
      have hcongr : (fun j : Fin n => if j.succ = i'.succ then f j.succ else 0) =
          (fun j : Fin n => if j = i' then f j.succ else 0) := by
        funext j
        by_cases hj : j = i'
        · subst hj; simp
        · have hs : j.succ ≠ i'.succ := fun heq => by
            have hv : j.val + 1 = i'.val + 1 := congrArg Fin.val heq
            exact hj (Fin.ext (by omega))
          simp [hj, hs]
      rw [hcongr, finSum_ite_eq i' (fun j => f j.succ)]

theorem finSum_ite_eq' {R : Type*} [AddCommMonoid R] {n : ℕ} (i : Fin n) (f : Fin n → R) :
    finSum (fun j => if i = j then f j else 0) = f i := by
  have hcongr : (fun j : Fin n => if i = j then f j else 0) =
      (fun j : Fin n => if j = i then f j else 0) := by
    funext j
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := fun heq => h heq.symm
      simp [h, h']
  rw [hcongr, finSum_ite_eq]

/-- `n`-dimensional column/row vector over `RatComplex`. -/
abbrev CVec (n : ℕ) : Type := Fin n → RatComplex

/-- Sesquilinear inner product `⟨u, v⟩ = ∑_{i=0}^{n-1} u_i† * v_i ∈ RatComplex`. -/
def vecDot {n : ℕ} (u v : CVec n) : RatComplex :=
  finSum fun i => (u i).conj * v i

/-- Squared Euclidean/Born norm `‖v‖² = ∑_{i=0}^{n-1} |v_i|² ∈ ℚ`. -/
def vecNormSq {n : ℕ} (v : CVec n) : ℚ :=
  finSum fun i => (v i).normSq

theorem vecNormSq_nonneg {n : ℕ} (v : CVec n) : 0 ≤ vecNormSq v :=
  finSum_nonneg_rat fun i => RatComplex.normSq_nonneg (v i)

theorem vecDot_self {n : ℕ} (v : CVec n) :
    vecDot v v = ofRat (vecNormSq v) := by
  unfold vecDot vecNormSq
  rw [← finSum_ofRat]
  apply finSum_congr
  intro i
  exact conj_mul_self (v i)

@[simp]
theorem vecDot_self_re {n : ℕ} (v : CVec n) :
    (vecDot v v).re = vecNormSq v := by
  rw [vecDot_self, ofRat_re]

theorem vecDot_conj {n : ℕ} (u v : CVec n) :
    (vecDot u v).conj = vecDot v u := by
  unfold vecDot
  rw [finSum_conj]
  apply finSum_congr
  intro i
  rw [conj_mul, conj_conj, mul_comm]

theorem vecDot_add_right {n : ℕ} (u v w : CVec n) :
    vecDot u (fun i => v i + w i) = vecDot u v + vecDot u w := by
  unfold vecDot
  rw [← finSum_add]
  apply finSum_congr
  intro i
  exact mul_add (u i).conj (v i) (w i)

theorem vecDot_neg_left {n : ℕ} (u v : CVec n) :
    vecDot (fun i => -u i) v = -vecDot u v := by
  unfold vecDot
  rw [← finSum_neg]
  apply finSum_congr
  intro i
  rw [conj_neg, neg_mul]

/-- Square `n × n` matrix over `RatComplex`, wrapped as a structure so `*` and `1` denote
true matrix multiplication and the identity matrix without Pi-instance conflicts. -/
structure CMat (n : ℕ) where
  /-- Matrix entry `(i, j) ↦ A_{i, j}`. -/
  toFun : Fin n → Fin n → RatComplex

namespace CMat

instance (n : ℕ) : CoeFun (CMat n) (fun _ => Fin n → Fin n → RatComplex) where
  coe := CMat.toFun

@[simp]
theorem toFun_eq_coe {n : ℕ} (A : CMat n) : A.toFun = A := rfl

@[simp]
theorem mk_apply {n : ℕ} (f : Fin n → Fin n → RatComplex) (i j : Fin n) :
    (CMat.mk f) i j = f i j := rfl

@[ext]
theorem ext {n : ℕ} {A B : CMat n} (h : ∀ i j : Fin n, A i j = B i j) : A = B := by
  cases A
  cases B
  simp only [mk.injEq]
  funext i j
  exact h i j

/-- Constructive universal quantifier decidability on `Fin n` (zero `Fintype`). -/
def decAllFin : {n : ℕ} → (P : Fin n → Prop) → [∀ i, Decidable (P i)] →
    Decidable (∀ i, P i)
  | 0, _, _ => isTrue fun i => Fin.elim0 i
  | n + 1, P, _ =>
    match decAllFin (fun j : Fin n => P j.succ) with
    | isTrue htail =>
      if h0 : P 0 then
        isTrue fun i => by
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
          · exact h0
          · exact htail j
      else
        isFalse fun hall => h0 (hall 0)
    | isFalse hnot =>
      isFalse fun hall => hnot (fun j => hall j.succ)

instance (n : ℕ) : DecidableEq (CMat n) := fun A B =>
  letI : ∀ i : Fin n, Decidable (∀ j : Fin n, A i j = B i j) :=
    fun i => decAllFin (fun j => A i j = B i j)
  match decAllFin (fun i : Fin n => ∀ j : Fin n, A i j = B i j) with
  | isTrue h => isTrue (ext h)
  | isFalse h => isFalse fun heq => h (fun i j => by rw [heq])

def finToList {α : Type*} : {n : ℕ} → (Fin n → α) → List α
  | 0, _ => []
  | _ + 1, f => f 0 :: finToList (fun j => f j.succ)

instance (n : ℕ) : Repr (CMat n) where
  reprPrec A k := reprPrec (finToList fun i => finToList fun j => A i j) k

instance (n : ℕ) : Zero (CMat n) := ⟨⟨fun _ _ => 0⟩⟩
instance (n : ℕ) : One (CMat n) := ⟨⟨fun i j => if i = j then 1 else 0⟩⟩
instance (n : ℕ) : Add (CMat n) := ⟨fun A B => ⟨fun i j => A i j + B i j⟩⟩
instance (n : ℕ) : Neg (CMat n) := ⟨fun A => ⟨fun i j => -A i j⟩⟩
instance (n : ℕ) : Sub (CMat n) := ⟨fun A B => ⟨fun i j => A i j - B i j⟩⟩
instance (n : ℕ) : Mul (CMat n) :=
  ⟨fun A B => ⟨fun i k => finSum fun j => A i j * B j k⟩⟩

@[simp] theorem zero_apply {n : ℕ} (i j : Fin n) : (0 : CMat n) i j = 0 := rfl
@[simp] theorem one_apply {n : ℕ} (i j : Fin n) :
    (1 : CMat n) i j = if i = j then 1 else 0 := rfl
@[simp] theorem add_apply {n : ℕ} (A B : CMat n) (i j : Fin n) :
    (A + B) i j = A i j + B i j := rfl
@[simp] theorem neg_apply {n : ℕ} (A : CMat n) (i j : Fin n) :
    (-A) i j = -A i j := rfl
@[simp] theorem sub_apply {n : ℕ} (A B : CMat n) (i j : Fin n) :
    (A - B) i j = A i j - B i j := rfl
@[simp] theorem mul_apply {n : ℕ} (A B : CMat n) (i k : Fin n) :
    (A * B) i k = finSum (fun j => A i j * B j k) := rfl

instance (n : ℕ) : Ring (CMat n) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  sub := (· - ·)
  mul := (· * ·)
  add_assoc a b c := ext fun i j => add_assoc (a i j) (b i j) (c i j)
  zero_add a := ext fun i j => zero_add (a i j)
  add_zero a := ext fun i j => add_zero (a i j)
  neg_add_cancel a := ext fun i j => neg_add_cancel (a i j)
  add_comm a b := ext fun i j => add_comm (a i j) (b i j)
  sub_eq_add_neg a b := ext fun i j => sub_eq_add_neg (a i j) (b i j)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := ext fun i l => by
    simp only [mul_apply]
    have h1 : (fun k : Fin n => finSum (fun j => a i j * b j k) * c k l) =
        (fun k : Fin n => finSum (fun j => a i j * (b j k * c k l))) := by
      funext k
      rw [← finSum_mul_right]
      apply finSum_congr
      intro j
      exact mul_assoc (a i j) (b j k) (c k l)
    rw [h1, finSum_comm]
    apply finSum_congr
    intro j
    exact finSum_mul_left (a i j) (fun k => b j k * c k l)
  one_mul a := ext fun i k => by
    simp only [mul_apply, one_apply]
    have h : (fun j : Fin n => (if i = j then (1 : RatComplex) else 0) * a j k) =
        (fun j : Fin n => if i = j then a j k else 0) := by
      funext j
      split <;> simp
    rw [h, finSum_ite_eq']
  mul_one a := ext fun i k => by
    simp only [mul_apply, one_apply]
    have h : (fun j : Fin n => a i j * (if j = k then (1 : RatComplex) else 0)) =
        (fun j : Fin n => if j = k then a i j else 0) := by
      funext j
      split <;> simp
    rw [h, finSum_ite_eq]
  left_distrib a b c := ext fun i k => by
    simp only [mul_apply, add_apply, ← finSum_add]
    apply finSum_congr
    intro j
    exact mul_add (a i j) (b j k) (c j k)
  right_distrib a b c := ext fun i k => by
    simp only [mul_apply, add_apply, ← finSum_add]
    apply finSum_congr
    intro j
    exact add_mul (a i j) (b i j) (c j k)
  zero_mul a := ext fun _ _ => by
    simp only [mul_apply, zero_apply, zero_mul]
    exact finSum_zero
  mul_zero a := ext fun _ _ => by
    simp only [mul_apply, zero_apply, mul_zero]
    exact finSum_zero

end CMat

/-! ### 2. Scalar Action, Conjugate Transpose `matDag`, and Matrix--Vector Action -/

/-- Scalar multiplication `z • A` on `CMat n` by `z : RatComplex`. -/
def matSmul {n : ℕ} (z : RatComplex) (A : CMat n) : CMat n :=
  CMat.mk fun i j => z * A i j

/-- Conjugate transpose (Hermitian adjoint) `(A†)_{i, j} = (A_{j, i})†`. -/
def matDag {n : ℕ} (A : CMat n) : CMat n :=
  CMat.mk fun i j => (A j i).conj

/-- Matrix--column-vector action `(A v)_i = ∑_j A_{i, j} v_j`. -/
def matVec {n : ℕ} (A : CMat n) (v : CVec n) : CVec n :=
  fun i => finSum fun j => A i j * v j

/-- Row-vector--matrix action `(uᵀ A)_j = ∑_i u_i A_{i, j}`. -/
def vecMat {n : ℕ} (u : CVec n) (A : CMat n) : CVec n :=
  fun j => finSum fun i => u i * A i j

/-- Predicate for Hermitian matrices (`H† = H`, physical observables/Hamiltonians). -/
def IsHermitian {n : ℕ} (H : CMat n) : Prop :=
  matDag H = H

/-- Predicate for skew-Hermitian matrices (`A† = -A`, unitary Lie algebra generators). -/
def IsSkewHermitian {n : ℕ} (A : CMat n) : Prop :=
  matDag A = -A

@[simp]
theorem matSmul_apply {n : ℕ} (z : RatComplex) (A : CMat n) (i j : Fin n) :
    matSmul z A i j = z * A i j := rfl

@[simp]
theorem matDag_apply {n : ℕ} (A : CMat n) (i j : Fin n) :
    matDag A i j = (A j i).conj := rfl

@[simp]
theorem matDag_dag {n : ℕ} (A : CMat n) : matDag (matDag A) = A :=
  CMat.ext fun i j => conj_conj (A i j)

@[simp]
theorem matDag_zero (n : ℕ) : matDag (0 : CMat n) = 0 :=
  CMat.ext fun _ _ => conj_zero

@[simp]
theorem matDag_one (n : ℕ) : matDag (1 : CMat n) = 1 :=
  CMat.ext fun i j => by
    simp only [matDag_apply, CMat.one_apply]
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := fun heq => h heq.symm
      simp [h, h']

theorem matDag_add {n : ℕ} (A B : CMat n) : matDag (A + B) = matDag A + matDag B :=
  CMat.ext fun i j => conj_add (A j i) (B j i)

theorem matDag_neg {n : ℕ} (A : CMat n) : matDag (-A) = -matDag A :=
  CMat.ext fun i j => conj_neg (A j i)

theorem matDag_sub {n : ℕ} (A B : CMat n) : matDag (A - B) = matDag A - matDag B :=
  CMat.ext fun i j => conj_sub (A j i) (B j i)

theorem matDag_smul {n : ℕ} (z : RatComplex) (A : CMat n) :
    matDag (matSmul z A) = matSmul z.conj (matDag A) :=
  CMat.ext fun i j => conj_mul z (A j i)

theorem matSmul_neg_left {n : ℕ} (z : RatComplex) (A : CMat n) :
    matSmul (-z) A = -matSmul z A :=
  CMat.ext fun i j => neg_mul z (A i j)

/-- Star-ring anti-homomorphism: `(A * B)† = B† * A†`. -/
theorem matDag_mul {n : ℕ} (A B : CMat n) : matDag (A * B) = matDag B * matDag A :=
  CMat.ext fun i k => by
    simp only [matDag_apply, CMat.mul_apply, finSum_conj]
    apply finSum_congr
    intro j
    rw [conj_mul, mul_comm]

/-- Multiplying any Hermitian Hamiltonian `H` by `τ * J` (`ofRat τ * sympUnit`) produces an
exact skew-Hermitian generator `A† = -A` without any formal `i`! -/
theorem isSkewHermitian_smul_sympUnit {n : ℕ} (τ : ℚ) {H : CMat n} (hH : IsHermitian H) :
    IsSkewHermitian (matSmul (ofRat τ * sympUnit) H) := by
  unfold IsSkewHermitian
  rw [matDag_smul, hH, conj_mul, conj_ofRat, conj_sympUnit, mul_neg, matSmul_neg_left]

@[simp]
theorem matVec_one {n : ℕ} (v : CVec n) : matVec 1 v = v := by
  funext i
  unfold matVec
  have h : (fun j : Fin n => (1 : CMat n) i j * v j) =
      (fun j : Fin n => if i = j then v j else 0) := by
    funext j
    rw [CMat.one_apply]
    split <;> simp
  rw [h, finSum_ite_eq']

@[simp]
theorem vecMat_one {n : ℕ} (u : CVec n) : vecMat u 1 = u := by
  funext k
  unfold vecMat
  have h : (fun j : Fin n => u j * (1 : CMat n) j k) =
      (fun j : Fin n => if j = k then u j else 0) := by
    funext j
    rw [CMat.one_apply]
    split <;> simp
  rw [h, finSum_ite_eq]

theorem matVec_add {n : ℕ} (A B : CMat n) (v : CVec n) :
    matVec (A + B) v = fun i => matVec A v i + matVec B v i := by
  funext i
  unfold matVec
  simp only [CMat.add_apply, add_mul, finSum_add]

theorem matVec_neg {n : ℕ} (A : CMat n) (v : CVec n) :
    matVec (-A) v = fun i => -matVec A v i := by
  funext i
  unfold matVec
  simp only [CMat.neg_apply, neg_mul, finSum_neg]

theorem matVec_mul {n : ℕ} (A B : CMat n) (v : CVec n) :
    matVec (A * B) v = matVec A (matVec B v) := by
  funext i
  unfold matVec
  simp only [CMat.mul_apply]
  have h1 : (fun j : Fin n => finSum (fun k => A i k * B k j) * v j) =
      (fun j : Fin n => finSum (fun k => A i k * (B k j * v j))) := by
    funext j
    rw [← finSum_mul_right]
    apply finSum_congr
    intro k
    exact mul_assoc (A i k) (B k j) (v j)
  rw [h1, finSum_comm]
  apply finSum_congr
  intro k
  exact finSum_mul_left (A i k) (fun j => B k j * v j)

theorem vecMat_mul {n : ℕ} (u : CVec n) (A B : CMat n) :
    vecMat u (A * B) = vecMat (vecMat u A) B := by
  funext k
  unfold vecMat
  simp only [CMat.mul_apply]
  have h1 : (fun i : Fin n => u i * finSum (fun j => A i j * B j k)) =
      (fun i : Fin n => finSum (fun j => (u i * A i j) * B j k)) := by
    funext i
    rw [← finSum_mul_left]
    apply finSum_congr
    intro j
    exact (mul_assoc (u i) (A i j) (B j k)).symm
  rw [h1, finSum_comm]
  apply finSum_congr
  intro j
  exact finSum_mul_right (fun i => u i * A i j) (B j k)

theorem bilinear_assoc {n : ℕ} (u : CVec n) (Q : CMat n) (v : CVec n) :
    finSum (fun i => u i * matVec Q v i) = finSum (fun j => vecMat u Q j * v j) := by
  unfold matVec vecMat
  have h1 : (fun i : Fin n => u i * finSum (fun j => Q i j * v j)) =
      (fun i : Fin n => finSum (fun j => (u i * Q i j) * v j)) := by
    funext i
    rw [← finSum_mul_left]
    apply finSum_congr
    intro j
    exact (mul_assoc (u i) (Q i j) (v j)).symm
  rw [h1, finSum_comm]
  apply finSum_congr
  intro j
  exact finSum_mul_right (fun i => u i * Q i j) (v j)

/-- Adjointness of `matDag` with respect to `vecDot`: `⟨u, A v⟩ = ⟨A† u, v⟩`. -/
theorem vecDot_matVec_right {n : ℕ} (A : CMat n) (u v : CVec n) :
    vecDot u (matVec A v) = vecDot (matVec (matDag A) u) v := by
  unfold vecDot matVec
  have hlhs : (fun i : Fin n => (u i).conj * finSum (fun j => A i j * v j)) =
      (fun i : Fin n => finSum (fun j => (u i).conj * A i j * v j)) := by
    funext i
    rw [← finSum_mul_left]
    apply finSum_congr
    intro j
    exact (mul_assoc (u i).conj (A i j) (v j)).symm
  have hrhs : (fun j : Fin n => (finSum (fun i => matDag A j i * u i)).conj * v j) =
      (fun j : Fin n => finSum (fun i => (u i).conj * A i j * v j)) := by
    funext j
    rw [finSum_conj, ← finSum_mul_right]
    apply finSum_congr
    intro i
    simp only [matDag_apply, conj_mul, conj_conj]
    ring
  rw [hlhs, hrhs, finSum_comm]

/-- Any matrix satisfying `U† * U = 1` preserves `vecNormSq` with zero numerical drift! -/
theorem vecNormSq_matVec_of_left_unitary {n : ℕ} {U : CMat n}
    (hU : matDag U * U = 1) (v : CVec n) :
    vecNormSq (matVec U v) = vecNormSq v := by
  have hdot : vecDot (matVec U v) (matVec U v) = vecDot v v := by
    rw [vecDot_matVec_right, ← matVec_mul, hU, matVec_one]
  have hre := congrArg RatComplex.re hdot
  rwa [vecDot_self_re, vecDot_self_re] at hre

/-! ### 3. Block LDU / Schur Complement Step and `O(n³)` Memoized Solver -/

/-- Prepend head `x₀` to tail `w : Fin n → α` to form a tuple on `Fin (n + 1)`. -/
def finCons {α : Type*} {n : ℕ} (x₀ : α) (w : Fin n → α) : Fin (n + 1) → α :=
  fun i => if h : i.val = 0 then x₀ else w ⟨i.val - 1, by have := i.isLt; omega⟩

@[simp]
theorem finCons_zero {α : Type*} {n : ℕ} (x₀ : α) (w : Fin n → α) :
    finCons x₀ w 0 = x₀ := rfl

@[simp]
theorem finCons_succ {α : Type*} {n : ℕ} (x₀ : α) (w : Fin n → α) (i : Fin n) :
    finCons x₀ w i.succ = w i := by
  unfold finCons
  split
  · next h0 =>
    exfalso
    change i.val + 1 = 0 at h0
    omega
  · rfl

/-- Assemble an `(n + 1) × (n + 1)` matrix from pivot `α`, top row `β`, left column `γ`,
and bottom-right `n × n` block `Q`. -/
def CMat.ofBlock {n : ℕ} (α : RatComplex) (β γ : CVec n) (Q : CMat n) : CMat (n + 1) :=
  CMat.mk (finCons (finCons α β) (fun i => finCons (γ i) (Q i)))

@[simp] theorem CMat.ofBlock_zero_zero {n : ℕ} (α : RatComplex) (β γ : CVec n) (Q : CMat n) :
    CMat.ofBlock α β γ Q 0 0 = α := rfl

@[simp] theorem CMat.ofBlock_zero_succ {n : ℕ} (α : RatComplex) (β γ : CVec n) (Q : CMat n)
    (j : Fin n) : CMat.ofBlock α β γ Q 0 j.succ = β j := by
  unfold CMat.ofBlock
  simp only [finCons_zero, finCons_succ]

@[simp] theorem CMat.ofBlock_succ_zero {n : ℕ} (α : RatComplex) (β γ : CVec n) (Q : CMat n)
    (i : Fin n) : CMat.ofBlock α β γ Q i.succ 0 = γ i := by
  unfold CMat.ofBlock
  simp only [finCons_succ, finCons_zero]

@[simp] theorem CMat.ofBlock_succ_succ {n : ℕ} (α : RatComplex) (β γ : CVec n) (Q : CMat n)
    (i j : Fin n) : CMat.ofBlock α β γ Q i.succ j.succ = Q i j := by
  unfold CMat.ofBlock
  simp only [finCons_succ]

/-- Block extensionality principle for `(n + 1) × (n + 1)` matrices. -/
theorem CMat.succ_ext {n : ℕ} {A B : CMat (n + 1)}
    (h00 : A 0 0 = B 0 0)
    (h0s : ∀ j : Fin n, A 0 j.succ = B 0 j.succ)
    (hs0 : ∀ i : Fin n, A i.succ 0 = B i.succ 0)
    (hss : ∀ i j : Fin n, A i.succ j.succ = B i.succ j.succ) :
    A = B := by
  apply CMat.ext
  intro i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · exact h00
  · exact h0s j'
  · exact hs0 i'
  · exact hss i' j'

private theorem one_zero_succ {n : ℕ} (j : Fin n) : (1 : CMat (n + 1)) 0 j.succ = 0 := by
  rw [CMat.one_apply]
  split
  · next h =>
    exfalso
    have hv : 0 = j.val + 1 := congrArg Fin.val h
    omega
  · rfl

private theorem one_succ_zero {n : ℕ} (i : Fin n) : (1 : CMat (n + 1)) i.succ 0 = 0 := by
  rw [CMat.one_apply]
  split
  · next h =>
    exfalso
    have hv : i.val + 1 = 0 := congrArg Fin.val h
    omega
  · rfl

private theorem one_succ_succ {n : ℕ} (i j : Fin n) :
    (1 : CMat (n + 1)) i.succ j.succ = (1 : CMat n) i j := by
  simp only [CMat.one_apply]
  by_cases h : i = j
  · subst h; simp
  · have hs : i.succ ≠ j.succ := fun heq => by
      have hv : i.val + 1 = j.val + 1 := congrArg Fin.val heq
      exact h (Fin.ext (by omega))
    simp [h, hs]

/-- Normalized upper-row LDU multiplier `u_j = (M 0 0)⁻¹ * M_{0, j+1}`. -/
def schurU {n : ℕ} (M : CMat (n + 1)) : CVec n :=
  fun j => (M 0 0)⁻¹ * M 0 j.succ

/-- Normalized left-column LDU multiplier `v_i = M_{i+1, 0} * (M 0 0)⁻¹`. -/
def schurV {n : ℕ} (M : CMat (n + 1)) : CVec n :=
  fun i => M i.succ 0 * (M 0 0)⁻¹

/-- **The `(n × n)` Schur Complement `S = D - c d⁻¹ r`** eliminating row `0` and column `0`. -/
def schurComp {n : ℕ} (M : CMat (n + 1)) : CMat n :=
  CMat.mk fun i j => M i.succ j.succ - M i.succ 0 * schurU M j

def schurGamma {n : ℕ} (M : CMat (n + 1)) (Q : CMat n) : CVec n :=
  fun i => -matVec Q (schurV M) i

def schurBeta {n : ℕ} (M : CMat (n + 1)) (Q : CMat n) : CVec n :=
  fun j => -vecMat (schurU M) Q j

def schurAlpha {n : ℕ} (M : CMat (n + 1)) (Q : CMat n) : RatComplex :=
  (M 0 0)⁻¹ - finSum (fun k => schurU M k * schurGamma M Q k)

/-- Assemble the `(n + 1) × (n + 1)` inverse from the `(n × n)` Schur inverse `Q`. -/
def schurInvStep {n : ℕ} (M : CMat (n + 1)) (Q : CMat n) : CMat (n + 1) :=
  CMat.ofBlock (schurAlpha M Q) (schurBeta M Q) (schurGamma M Q) Q

/-- Purely functional specification of recursive Schur block LDU inversion. -/
def schurInvSpec : {n : ℕ} → CMat n → CMat n
  | 0, _ => CMat.mk fun i => Fin.elim0 i
  | _ + 1, M => schurInvStep M (schurInvSpec (schurComp M))

/-- Eagerly evaluated contiguous array wrapper preventing closure recomputation in `#eval`. -/
structure BoxedVec (α : Type*) (n : ℕ) where
  /-- Contiguous backing array of length `n`. -/
  data : Array α
  /-- Proof that `data.size = n`. -/
  size_eq : data.size = n

def BoxedVec.ofFn {α : Type*} {n : ℕ} (f : Fin n → α) : BoxedVec α n where
  data := Array.ofFn f
  size_eq := by simp

def BoxedVec.get {α : Type*} {n : ℕ} (v : BoxedVec α n) (i : Fin n) : α :=
  v.data[i.val]'(by rw [v.size_eq]; exact i.isLt)

@[simp]
theorem BoxedVec.get_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) :
    (BoxedVec.ofFn f).get i = f i := by
  simp [BoxedVec.ofFn, BoxedVec.get]

@[simp]
theorem BoxedVec.get_ofFn_eq {α : Type*} {n : ℕ} (f : Fin n → α) :
    (BoxedVec.ofFn f).get = f := by
  funext i
  exact BoxedVec.get_ofFn f i

abbrev BoxedMat (n : ℕ) : Type := BoxedVec (BoxedVec RatComplex n) n

def boxMat {n : ℕ} (M : CMat n) : BoxedMat n :=
  BoxedVec.ofFn fun i => BoxedVec.ofFn fun j => M i j

def unboxMat {n : ℕ} (B : BoxedMat n) : CMat n :=
  CMat.mk fun i j => (B.get i).get j

@[simp]
theorem unboxMat_boxMat {n : ℕ} (M : CMat n) : unboxMat (boxMat M) = M := by
  apply CMat.ext
  intro i j
  simp [boxMat, unboxMat]

/-- Eager `O(n³)` array-backed recursive worker for `schurInv`. -/
def schurInvBox : {n : ℕ} → BoxedMat n → BoxedMat n
  | 0, _ => BoxedVec.ofFn fun i => Fin.elim0 i
  | n + 1, B =>
    let M := unboxMat B
    let dInv := (M 0 0)⁻¹
    let uBox := BoxedVec.ofFn fun j : Fin n => dInv * M 0 j.succ
    let vBox := BoxedVec.ofFn fun i : Fin n => M i.succ 0 * dInv
    let sBox := boxMat (CMat.mk fun i j : Fin n => M i.succ j.succ - M i.succ 0 * uBox.get j)
    let qBox := schurInvBox sBox
    let Q := unboxMat qBox
    let γBox := BoxedVec.ofFn fun i : Fin n => -matVec Q vBox.get i
    let βBox := BoxedVec.ofFn fun j : Fin n => -vecMat uBox.get Q j
    let α := dInv - finSum (fun k => uBox.get k * γBox.get k)
    boxMat (CMat.ofBlock α βBox.get γBox.get Q)

/-- **Fast `O(n³)` Constructive Schur Block-LDU Inverse `schurInv`** over `RatComplex`. -/
def schurInv {n : ℕ} (M : CMat n) : CMat n :=
  unboxMat (schurInvBox (boxMat M))

theorem unboxMat_schurInvBox : {n : ℕ} → (B : BoxedMat n) →
    unboxMat (schurInvBox B) = schurInvSpec (unboxMat B)
  | 0, _ => CMat.ext fun i => Fin.elim0 i
  | _ + 1, B => by
    unfold schurInvBox schurInvSpec
    dsimp only
    rw [unboxMat_boxMat]
    simp only [BoxedVec.get_ofFn_eq]
    rw [unboxMat_schurInvBox, unboxMat_boxMat]
    rfl

/-- `schurInv` agrees identically with `schurInvSpec` for every `M : CMat n`. -/
theorem schurInv_eq_spec {n : ℕ} (M : CMat n) : schurInv M = schurInvSpec M := by
  unfold schurInv
  rw [unboxMat_schurInvBox, unboxMat_boxMat]

/-! ### 4. Algebraic Block LDU Correctness Theorems -/

private theorem schurAlpha_eq_alt {n : ℕ} (M : CMat (n + 1)) (Q : CMat n) :
    schurAlpha M Q = (M 0 0)⁻¹ - finSum (fun k => schurBeta M Q k * schurV M k) := by
  unfold schurAlpha schurGamma schurBeta
  congr 1
  have h1 : finSum (fun k : Fin n => schurU M k * (-matVec Q (schurV M) k)) =
      -finSum (fun k : Fin n => schurU M k * matVec Q (schurV M) k) := by
    rw [← finSum_neg]
    apply finSum_congr
    intro k
    exact mul_neg (schurU M k) (matVec Q (schurV M) k)
  have h2 : finSum (fun k : Fin n => (-vecMat (schurU M) Q k) * schurV M k) =
      -finSum (fun k : Fin n => vecMat (schurU M) Q k * schurV M k) := by
    rw [← finSum_neg]
    apply finSum_congr
    intro k
    exact neg_mul (vecMat (schurU M) Q k) (schurV M k)
  rw [h1, h2, bilinear_assoc]

/-- Right inverse step: if `M 0 0 ≠ 0` and `schurComp M * Q = 1`,
then `M * schurInvStep M Q = 1`. -/
theorem mul_schurInvStep {n : ℕ} {M : CMat (n + 1)} {Q : CMat n}
    (hd : M 0 0 ≠ 0) (hSQ : schurComp M * Q = 1) :
    M * schurInvStep M Q = 1 := by
  have hdu : ∀ k : Fin n, M 0 0 * schurU M k = M 0 k.succ := fun k => by
    unfold schurU
    rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  have hD : ∀ i k : Fin n, M i.succ k.succ = schurComp M i k + M i.succ 0 * schurU M k :=
    fun i k => by
      simp only [schurComp, CMat.mk_apply]
      ring
  apply CMat.succ_ext
  · -- Block `(0, 0)`
    change M 0 0 * schurInvStep M Q 0 0 +
      finSum (fun k : Fin n => M 0 k.succ * schurInvStep M Q k.succ 0) = 1
    simp only [schurInvStep, CMat.ofBlock_zero_zero, CMat.ofBlock_succ_zero, schurAlpha]
    have hmul : M 0 0 * finSum (fun k : Fin n => schurU M k * schurGamma M Q k) =
        finSum (fun k : Fin n => M 0 k.succ * schurGamma M Q k) := by
      rw [← finSum_mul_left]
      apply finSum_congr
      intro k
      rw [← mul_assoc, hdu k]
    rw [mul_sub, mul_inv_cancel₀ hd, hmul]
    ring
  · -- Block `(0, j.succ)`
    intro j
    rw [one_zero_succ]
    change M 0 0 * schurInvStep M Q 0 j.succ +
      finSum (fun k : Fin n => M 0 k.succ * schurInvStep M Q k.succ j.succ) = 0
    simp only [schurInvStep, CMat.ofBlock_zero_succ, CMat.ofBlock_succ_succ,
      schurBeta, vecMat]
    have hmul : M 0 0 * (-finSum (fun k : Fin n => schurU M k * Q k j)) =
        -finSum (fun k : Fin n => M 0 k.succ * Q k j) := by
      rw [mul_neg, ← finSum_mul_left]
      congr 1
      apply finSum_congr
      intro k
      rw [← mul_assoc, hdu k]
    rw [hmul]
    ring
  · -- Block `(i.succ, 0)`
    intro i
    rw [one_succ_zero]
    change M i.succ 0 * schurInvStep M Q 0 0 +
      finSum (fun k : Fin n => M i.succ k.succ * schurInvStep M Q k.succ 0) = 0
    simp only [schurInvStep, CMat.ofBlock_zero_zero, CMat.ofBlock_succ_zero, schurAlpha]
    have hsplit : finSum (fun k : Fin n => M i.succ k.succ * schurGamma M Q k) =
        finSum (fun k : Fin n => schurComp M i k * schurGamma M Q k) +
          M i.succ 0 * finSum (fun k : Fin n => schurU M k * schurGamma M Q k) := by
      have h1 : (fun k : Fin n => M i.succ k.succ * schurGamma M Q k) =
          (fun k : Fin n => schurComp M i k * schurGamma M Q k +
            M i.succ 0 * (schurU M k * schurGamma M Q k)) := by
        funext k
        rw [hD i k]
        ring
      rw [h1, finSum_add, finSum_mul_left]
    have hSγ : finSum (fun k : Fin n => schurComp M i k * schurGamma M Q k) = -schurV M i := by
      unfold schurGamma
      have hneg : finSum (fun k : Fin n => schurComp M i k * (-matVec Q (schurV M) k)) =
          -matVec (schurComp M) (matVec Q (schurV M)) i := by
        unfold matVec
        rw [← finSum_neg]
        apply finSum_congr
        intro k
        exact mul_neg (schurComp M i k) (matVec Q (schurV M) k)
      rw [hneg, ← matVec_mul, hSQ, matVec_one]
    rw [hsplit, hSγ]
    unfold schurV
    ring
  · -- Block `(i.succ, j.succ)`
    intro i j
    rw [one_succ_succ, ← hSQ]
    change M i.succ 0 * schurInvStep M Q 0 j.succ +
      finSum (fun k : Fin n => M i.succ k.succ * schurInvStep M Q k.succ j.succ) =
      finSum (fun k : Fin n => schurComp M i k * Q k j)
    simp only [schurInvStep, CMat.ofBlock_zero_succ, CMat.ofBlock_succ_succ,
      schurBeta, vecMat]
    have hsplit : finSum (fun k : Fin n => M i.succ k.succ * Q k j) =
        finSum (fun k : Fin n => schurComp M i k * Q k j) +
          M i.succ 0 * finSum (fun k : Fin n => schurU M k * Q k j) := by
      have h1 : (fun k : Fin n => M i.succ k.succ * Q k j) =
          (fun k : Fin n => schurComp M i k * Q k j + M i.succ 0 * (schurU M k * Q k j)) := by
        funext k
        rw [hD i k]
        ring
      rw [h1, finSum_add, finSum_mul_left]
    rw [hsplit]
    ring

/-- Left inverse step: if `M 0 0 ≠ 0` and `Q * schurComp M = 1`, then `schurInvStep M Q * M = 1`. -/
theorem schurInvStep_mul {n : ℕ} {M : CMat (n + 1)} {Q : CMat n}
    (hd : M 0 0 ≠ 0) (hQS : Q * schurComp M = 1) :
    schurInvStep M Q * M = 1 := by
  have hvd : ∀ k : Fin n, schurV M k * M 0 0 = M k.succ 0 := fun k => by
    unfold schurV
    rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]
  have hD' : ∀ k j : Fin n, M k.succ j.succ = schurComp M k j + schurV M k * M 0 j.succ :=
    fun k j => by
      simp only [schurComp, schurU, schurV, CMat.mk_apply]
      ring
  apply CMat.succ_ext
  · -- Block `(0, 0)`
    change schurInvStep M Q 0 0 * M 0 0 +
      finSum (fun k : Fin n => schurInvStep M Q 0 k.succ * M k.succ 0) = 1
    simp only [schurInvStep, CMat.ofBlock_zero_zero, CMat.ofBlock_zero_succ, schurAlpha_eq_alt]
    have hmul : finSum (fun k : Fin n => schurBeta M Q k * schurV M k) * M 0 0 =
        finSum (fun k : Fin n => schurBeta M Q k * M k.succ 0) := by
      rw [← finSum_mul_right]
      apply finSum_congr
      intro k
      rw [mul_assoc, hvd k]
    rw [sub_mul, inv_mul_cancel₀ hd, hmul]
    ring
  · -- Block `(0, j.succ)`
    intro j
    rw [one_zero_succ]
    change schurInvStep M Q 0 0 * M 0 j.succ +
      finSum (fun k : Fin n => schurInvStep M Q 0 k.succ * M k.succ j.succ) = 0
    simp only [schurInvStep, CMat.ofBlock_zero_zero, CMat.ofBlock_zero_succ, schurAlpha_eq_alt]
    have hsplit : finSum (fun k : Fin n => schurBeta M Q k * M k.succ j.succ) =
        finSum (fun k : Fin n => schurBeta M Q k * schurComp M k j) +
          finSum (fun k : Fin n => schurBeta M Q k * schurV M k) * M 0 j.succ := by
      have h1 : (fun k : Fin n => schurBeta M Q k * M k.succ j.succ) =
          (fun k : Fin n => schurBeta M Q k * schurComp M k j +
            (schurBeta M Q k * schurV M k) * M 0 j.succ) := by
        funext k
        rw [hD' k j]
        ring
      rw [h1, finSum_add, finSum_mul_right]
    have hβS : finSum (fun k : Fin n => schurBeta M Q k * schurComp M k j) = -schurU M j := by
      unfold schurBeta
      have hneg : finSum (fun k : Fin n => (-vecMat (schurU M) Q k) * schurComp M k j) =
          -vecMat (vecMat (schurU M) Q) (schurComp M) j := by
        unfold vecMat
        rw [← finSum_neg]
        apply finSum_congr
        intro k
        exact neg_mul (vecMat (schurU M) Q k) (schurComp M k j)
      rw [hneg, ← vecMat_mul, hQS, vecMat_one]
    rw [hsplit, hβS]
    unfold schurU
    ring
  · -- Block `(i.succ, 0)`
    intro i
    rw [one_succ_zero]
    change schurInvStep M Q i.succ 0 * M 0 0 +
      finSum (fun k : Fin n => schurInvStep M Q i.succ k.succ * M k.succ 0) = 0
    simp only [schurInvStep, CMat.ofBlock_succ_zero, CMat.ofBlock_succ_succ,
      schurGamma, matVec]
    have hmul : (-finSum (fun k : Fin n => Q i k * schurV M k)) * M 0 0 =
        -finSum (fun k : Fin n => Q i k * M k.succ 0) := by
      rw [neg_mul, ← finSum_mul_right]
      congr 1
      apply finSum_congr
      intro k
      rw [mul_assoc, hvd k]
    rw [hmul]
    ring
  · -- Block `(i.succ, j.succ)`
    intro i j
    rw [one_succ_succ, ← hQS]
    change schurInvStep M Q i.succ 0 * M 0 j.succ +
      finSum (fun k : Fin n => schurInvStep M Q i.succ k.succ * M k.succ j.succ) =
      finSum (fun k : Fin n => Q i k * schurComp M k j)
    simp only [schurInvStep, CMat.ofBlock_succ_zero, CMat.ofBlock_succ_succ,
      schurGamma, matVec]
    have hsplit : finSum (fun k : Fin n => Q i k * M k.succ j.succ) =
        finSum (fun k : Fin n => Q i k * schurComp M k j) +
          finSum (fun k : Fin n => Q i k * schurV M k) * M 0 j.succ := by
      have h1 : (fun k : Fin n => Q i k * M k.succ j.succ) =
          (fun k : Fin n => Q i k * schurComp M k j + (Q i k * schurV M k) * M 0 j.succ) := by
        funext k
        rw [hD' k j]
        ring
      rw [h1, finSum_add, finSum_mul_right]
    rw [hsplit]
    ring

/-! ### 5. Strict Accretivity Invariant and Unconditional Invertibility -/

/-- **Strict Accretivity (`IsStrictlyAccretive M`)**:
`∀ v, ‖v‖² ≤ Re ⟨v, M v⟩`. Holds unconditionally for `1 + A` whenever `A` is skew-Hermitian
(or positive-semidefinite), guaranteeing all Schur pivots satisfy `Re(d) ≥ 1 > 0`! -/
def IsStrictlyAccretive {n : ℕ} (M : CMat n) : Prop :=
  ∀ v : CVec n, vecNormSq v ≤ (vecDot v (matVec M v)).re

/-- Skew-Hermitian quadratic forms are purely imaginary: `A† = -A → Re ⟨v, A v⟩ = 0`. -/
theorem re_vecDot_eq_zero_of_skew {n : ℕ} {A : CMat n} (hA : IsSkewHermitian A) (v : CVec n) :
    (vecDot v (matVec A v)).re = 0 := by
  have hskew : vecDot v (matVec A v) = -(vecDot v (matVec A v)).conj := by
    rw [vecDot_conj, vecDot_matVec_right, hA, matVec_neg, vecDot_neg_left]
  have hre : (vecDot v (matVec A v)).re = -((vecDot v (matVec A v)).conj).re :=
    congrArg RatComplex.re hskew
  rw [conj_re] at hre
  linarith [hre]

/-- If `∀ v, 0 ≤ Re ⟨v, B v⟩`, then `1 + B` is strictly accretive. -/
theorem isStrictlyAccretive_one_add_of_re_nonneg {n : ℕ} {B : CMat n}
    (hB : ∀ v : CVec n, 0 ≤ (vecDot v (matVec B v)).re) :
    IsStrictlyAccretive (1 + B) := by
  intro v
  rw [matVec_add, matVec_one, vecDot_add_right, add_re, vecDot_self_re]
  linarith [hB v]

/-- **Core Unitary Denominator Lemma**:
For **every** skew-Hermitian `A` (`A† = -A`), `1 + A` is strictly accretive
(`Re ⟨v, (1+A)v⟩ = ‖v‖²`). -/
theorem isStrictlyAccretive_one_add_of_skew {n : ℕ} {A : CMat n} (hA : IsSkewHermitian A) :
    IsStrictlyAccretive (1 + A) :=
  isStrictlyAccretive_one_add_of_re_nonneg fun v => by
    rw [re_vecDot_eq_zero_of_skew hA v]

/-- Strict accretivity is preserved under conjugate transposition `matDag`. -/
theorem isStrictlyAccretive_matDag {n : ℕ} {M : CMat n} (hM : IsStrictlyAccretive M) :
    IsStrictlyAccretive (matDag M) := by
  intro v
  have hconj : vecDot v (matVec (matDag M) v) = (vecDot v (matVec M v)).conj := by
    rw [vecDot_conj, vecDot_matVec_right, matDag_dag]
  rw [hconj, conj_re]
  exact hM v

/-- **Zero-Pivoting Guarantee**: If `M : CMat (n + 1)` is strictly accretive, its leading pivot
satisfies `1 ≤ (M 0 0).re`, hence `M 0 0 ≠ 0`! -/
theorem pivot_re_ge_one_of_accretive {n : ℕ} {M : CMat (n + 1)} (hM : IsStrictlyAccretive M) :
    1 ≤ (M 0 0).re := by
  let e₀ : CVec (n + 1) := finCons 1 (fun _ => 0)
  have hnorm : vecNormSq e₀ = 1 := by
    unfold vecNormSq finSum
    dsimp only [e₀]
    rw [finCons_zero, normSq_one]
    have htail : finSum (fun j : Fin n => (finCons (1 : RatComplex) (fun _ => 0) j.succ).normSq) =
        0 := by
      apply finSum_eq_zero
      intro j
      rw [finCons_succ, normSq_zero]
    rw [htail, add_zero]
  have hMv0 : matVec M e₀ 0 = M 0 0 := by
    unfold matVec finSum
    dsimp only [e₀]
    rw [finCons_zero, mul_one]
    have htail : finSum (fun j : Fin n => M 0 j.succ *
        finCons (1 : RatComplex) (fun _ => 0) j.succ) = 0 := by
      apply finSum_eq_zero
      intro j
      rw [finCons_succ, mul_zero]
    rw [htail, add_zero]
  have hdot : vecDot e₀ (matVec M e₀) = M 0 0 := by
    unfold vecDot finSum
    dsimp only [e₀]
    rw [finCons_zero, conj_one, one_mul, hMv0]
    have htail : finSum (fun j : Fin n =>
        (finCons (1 : RatComplex) (fun _ => 0) j.succ).conj * matVec M e₀ j.succ) = 0 := by
      apply finSum_eq_zero
      intro j
      rw [finCons_succ, conj_zero, zero_mul]
    rw [htail, add_zero]
  have hacc := hM e₀
  rwa [hnorm, hdot] at hacc

theorem pivot_ne_zero_of_accretive {n : ℕ} {M : CMat (n + 1)} (hM : IsStrictlyAccretive M) :
    M 0 0 ≠ 0 := by
  intro h0
  have hre := pivot_re_ge_one_of_accretive hM
  rw [h0, zero_re] at hre
  linarith [hre]

/-- **Schur Complement Inheritance Theorem**:
If `M : CMat (n + 1)` is strictly accretive, then `schurComp M : CMat n` is strictly accretive! -/
theorem isStrictlyAccretive_schurComp {n : ℕ} {M : CMat (n + 1)} (hM : IsStrictlyAccretive M) :
    IsStrictlyAccretive (schurComp M) := by
  have hd : M 0 0 ≠ 0 := pivot_ne_zero_of_accretive hM
  intro w
  let x : RatComplex := -((M 0 0)⁻¹ * finSum (fun j : Fin n => M 0 j.succ * w j))
  let v : CVec (n + 1) := finCons x w
  have hMv0 : matVec M v 0 = 0 := by
    unfold matVec
    conv_lhs => unfold finSum
    dsimp only [v]
    rw [finCons_zero]
    have htail : finSum (fun j : Fin n => M 0 j.succ * finCons x w j.succ) =
        finSum (fun j : Fin n => M 0 j.succ * w j) := by
      apply finSum_congr
      intro j
      rw [finCons_succ]
    rw [htail]
    dsimp only [x]
    rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, neg_add_cancel]
  have hMvs : ∀ i : Fin n, matVec M v i.succ = matVec (schurComp M) w i := fun i => by
    unfold matVec
    conv_lhs => unfold finSum
    dsimp only [v]
    rw [finCons_zero]
    have htail : finSum (fun j : Fin n => M i.succ j.succ * finCons x w j.succ) =
        finSum (fun j : Fin n => M i.succ j.succ * w j) := by
      apply finSum_congr
      intro j
      rw [finCons_succ]
    have hx_expand : M i.succ 0 * x =
        finSum (fun j : Fin n => -(M i.succ 0 * ((M 0 0)⁻¹ * M 0 j.succ)) * w j) := by
      dsimp only [x]
      rw [mul_neg, ← mul_assoc, ← finSum_mul_left, ← finSum_neg]
      apply finSum_congr
      intro j
      ring
    rw [htail, hx_expand, ← finSum_add]
    apply finSum_congr
    intro j
    simp only [schurComp, schurU, CMat.mk_apply]
    ring
  have hdot : vecDot v (matVec M v) = vecDot w (matVec (schurComp M) w) := by
    unfold vecDot
    conv_lhs => unfold finSum
    dsimp only [v]
    rw [finCons_zero, hMv0, mul_zero, zero_add]
    apply finSum_congr
    intro i
    rw [finCons_succ, hMvs i]
  have hnorm_le : vecNormSq w ≤ vecNormSq v := by
    conv_rhs => unfold vecNormSq finSum
    dsimp only [v]
    rw [finCons_zero]
    have htail : finSum (fun j : Fin n => (finCons x w j.succ).normSq) = vecNormSq w := by
      unfold vecNormSq
      apply finSum_congr
      intro j
      rw [finCons_succ]
    rw [htail]
    linarith [RatComplex.normSq_nonneg x]
  have hacc := hM v
  rw [hdot] at hacc
  exact le_trans hnorm_le hacc

theorem schurInvSpec_cancel_of_accretive :
    {n : ℕ} → {M : CMat n} → IsStrictlyAccretive M →
    M * schurInvSpec M = 1 ∧ schurInvSpec M * M = 1
  | 0, M, _ => ⟨CMat.ext fun i => Fin.elim0 i, CMat.ext fun i => Fin.elim0 i⟩
  | _ + 1, M, hM => by
    have hd : M 0 0 ≠ 0 := pivot_ne_zero_of_accretive hM
    obtain ⟨hSQ, hQS⟩ := schurInvSpec_cancel_of_accretive (isStrictlyAccretive_schurComp hM)
    exact ⟨mul_schurInvStep hd hSQ, schurInvStep_mul hd hQS⟩

/-- **Main Theorem 1 (Exact Right Inverse)**:
For any strictly accretive matrix `M : CMat n`, `M * schurInv M = 1` with zero numerical error! -/
theorem mul_schurInv {n : ℕ} {M : CMat n} (hM : IsStrictlyAccretive M) :
    M * schurInv M = 1 := by
  rw [schurInv_eq_spec]
  exact (schurInvSpec_cancel_of_accretive hM).1

/-- **Main Theorem 2 (Exact Left Inverse)**:
For any strictly accretive matrix `M : CMat n`, `schurInv M * M = 1` with zero numerical error! -/
theorem schurInv_mul {n : ℕ} {M : CMat n} (hM : IsStrictlyAccretive M) :
    schurInv M * M = 1 := by
  rw [schurInv_eq_spec]
  exact (schurInvSpec_cancel_of_accretive hM).2

/-- Uniqueness of two-sided inverses in `CMat n`. -/
theorem cmat_inv_unique {n : ℕ} {M L R : CMat n} (hL : L * M = 1) (hR : M * R = 1) :
    L = R := by
  calc
    L = L * 1 := (mul_one L).symm
    _ = L * (M * R) := by rw [hR]
    _ = (L * M) * R := (mul_assoc L M R).symm
    _ = 1 * R := by rw [hL]
    _ = R := one_mul R

/-- **Main Theorem 3 (Adjoint Commutation)**:
For any strictly accretive `M`, `(M⁻¹)† = (M†)⁻¹`,
i.e., `matDag (schurInv M) = schurInv (matDag M)`. -/
theorem matDag_schurInv {n : ℕ} {M : CMat n} (hM : IsStrictlyAccretive M) :
    matDag (schurInv M) = schurInv (matDag M) := by
  have hleft : matDag (schurInv M) * matDag M = 1 := by
    rw [← matDag_mul, mul_schurInv hM, matDag_one]
  have hright : matDag M * schurInv (matDag M) = 1 :=
    mul_schurInv (isStrictlyAccretive_matDag hM)
  exact cmat_inv_unique hleft hright

/-- Turnkey skew-Hermitian inverse theorem for `ExactUnitary.lean`:
whenever `A† = -A`, `(1 + A) * schurInv (1 + A) = 1` and `schurInv (1 + A) * (1 + A) = 1`. -/
theorem schurInv_one_add_skew {n : ℕ} {A : CMat n} (hA : IsSkewHermitian A) :
    (1 + A) * schurInv (1 + A) = 1 ∧ schurInv (1 + A) * (1 + A) = 1 :=
  let hacc := isStrictlyAccretive_one_add_of_skew hA
  ⟨mul_schurInv hacc, schurInv_mul hacc⟩

end Clifford

end ConstructiveContinuum
