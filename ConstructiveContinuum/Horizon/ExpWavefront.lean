/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Core.PrimeVec
public import ConstructiveContinuum.Horizon.ExteriorFlux
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modular-Diagonal Exterior Flux Criterion and Constructive Hermite Wavefront (`ExpWavefront`)

File path: `ConstructiveContinuum/Horizon/ExpWavefront.lean`

This module operates strictly inside the computable (`ℤ`/`ℕ`, `Real`-free, `noncomputable`-free,
`Classical.choice`-free) horizon layer to provide two foundational components:

1. **Universal Modular-Triangular / Diagonal Flux Criterion**
   (`exteriorFlux_ne_zero_of_mod_upperTri`, `exteriorFlux_ne_zero_of_mod_diag`):
   For any `(M + 1) × (M + 1)` horizon frame `W`, if `p` is prime, `p ∣ W i j` below the diagonal
   (`j < i`, in particular whenever `i ≠ j`), and `¬ (p ∣ W i i)` on the diagonal, then
   `exteriorFlux M W ≠ 0` (`Ω_M(W) ≢ 0 (mod p)`).
2. **Division-Free Hasse-Derivative Hermite Wavefront (`expWavefront`)**:
   Using purely constructive integer polynomials `ZPoly := List ℤ` and Hasse derivatives
   `hasseDeriv` (`𝒟^{(m)} P`), we construct the Hermite polynomial
   `P_{M, n, k}(X) = (X - k)^{n - 1} ∏_{r ≠ k} (X - r)^n` and evaluate
   `hermiteEntry M n k j = ∑_{t ≥ 0} ascFactorial n t * (𝒟^{(n - 1 + t)} P_{M, n, k})(j) ∈ ℤ`.
   Time-multiplexing the `M + 1` frame slots into `expWavefront M : ℕ → HorizonVec M`, we prove
   **`expWavefront_hasPersistentFlux`** for every operator degree `M ≥ 1`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Horizon

/-! ### 1. Structural Finite Products & Choice-Free Prime Helpers -/

/-- Constructive product over `Fin n` by structural recursion (`Fintype`-free). -/
def finProd {R : Type*} [CommMonoid R] : {n : ℕ} → (Fin n → R) → R
  | 0, _ => 1
  | _ + 1, f => f 0 * finProd (fun j => f j.succ)

theorem finProd_congr {R : Type*} [CommMonoid R] {n : ℕ} {f g : Fin n → R}
    (h : ∀ i, f i = g i) : finProd f = finProd g :=
  congrArg finProd (funext h)

theorem finProd_int_cast {R : Type*} [CommRing R] :
    {n : ℕ} → (f : Fin n → ℤ) →
    ((finProd f : ℤ) : R) = finProd (fun i => (f i : R))
  | 0, _ => by simp [finProd]
  | _ + 1, f => by
    unfold finProd
    rw [Int.cast_mul, finProd_int_cast (fun j => f j.succ)]

theorem finSum_dvd_int {n : ℕ} (d : ℤ) (f : Fin n → ℤ) (hf : ∀ i, d ∣ f i) :
    d ∣ finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    unfold finSum
    exact dvd_add (hf 0) (ih (fun j => f j.succ) (fun j => hf j.succ))

/-- Prime Euclid Lemma on `ℤ` proved directly via `Int.natAbs` and `Nat.Prime.dvd_mul`. -/
theorem prime_int_dvd_mul {p : ℕ} (hp : Nat.Prime p) {a b : ℤ}
    (h : (p : ℤ) ∣ a * b) : (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b := by
  have hna_iff : ∀ z : ℤ, (p : ℤ) ∣ z ↔ p ∣ z.natAbs := fun z => by
    constructor
    · rintro ⟨q, rfl⟩
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_right p q.natAbs
    · rintro ⟨m, hm⟩
      rcases Int.natAbs_eq z with hz | hz
      · refine ⟨(m : ℤ), ?_⟩
        rw [hz, hm]
        push_cast
        rfl
      · refine ⟨-(m : ℤ), ?_⟩
        rw [hz, hm]
        push_cast
        ring
  rw [hna_iff, Int.natAbs_mul] at h
  rcases hp.dvd_mul.mp h with ha | hb
  · exact Or.inl ((hna_iff a).mpr ha)
  · exact Or.inr ((hna_iff b).mpr hb)

theorem not_prime_int_dvd_one {p : ℕ} (hp : Nat.Prime p) : ¬ ((p : ℤ) ∣ 1) := by
  rintro ⟨q, hq⟩
  have habs : 1 = p * q.natAbs := by
    have h1 := congrArg Int.natAbs hq
    rwa [Int.natAbs_one, Int.natAbs_mul, Int.natAbs_natCast] at h1
  have hp_le : p ≤ 1 := Nat.le_of_dvd Nat.one_pos ⟨q.natAbs, habs⟩
  have hp2 := hp.two_le
  omega

theorem not_prime_int_dvd_pow {p : ℕ} (hp : Nat.Prime p) {a : ℤ} (e : ℕ)
    (ha : ¬ ((p : ℤ) ∣ a)) : ¬ ((p : ℤ) ∣ a ^ e) := by
  induction e with
  | zero =>
    rw [pow_zero]
    exact not_prime_int_dvd_one hp
  | succ d ih =>
    rw [pow_succ]
    intro hdvd
    rcases prime_int_dvd_mul hp hdvd with hd | ha'
    · exact ih hd
    · exact ha ha'

theorem not_prime_int_dvd_finProd {p : ℕ} (hp : Nat.Prime p) :
    {n : ℕ} → (f : Fin n → ℤ) → (∀ i, ¬ ((p : ℤ) ∣ f i)) → ¬ ((p : ℤ) ∣ finProd f)
  | 0, _, _ => by
    unfold finProd
    exact not_prime_int_dvd_one hp
  | _ + 1, f, hf => by
    unfold finProd
    intro hdvd
    rcases prime_int_dvd_mul hp hdvd with h0 | htail
    · exact hf 0 h0
    · exact not_prime_int_dvd_finProd hp (fun j => f j.succ) (fun j => hf j.succ) htail

/-- Choice-free Euclid construction of an arbitrarily large prime `p > N` via `(N! + 1).minFac`. -/
theorem exists_prime_gt_constructive (N : ℕ) : ∃ p : ℕ, N < p ∧ Nat.Prime p := by
  have hfact_pos : ∀ k : ℕ, 0 < k.factorial := fun k => by
    induction k with
    | zero => decide
    | succ m ih =>
      rw [Nat.factorial_succ]
      exact Nat.mul_pos (by omega) ih
  have hdvd_fact : ∀ {m k : ℕ}, 0 < m → m ≤ k → m ∣ k.factorial := by
    intro m k hm hmk
    induction k with
    | zero => omega
    | succ d ih =>
      rw [Nat.factorial_succ]
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · exact dvd_mul_right (d + 1) d.factorial
      · exact dvd_mul_of_dvd_right (ih (by omega)) (d + 1)
  let M_val : ℕ := N.factorial + 1
  have hM_ne1 : M_val ≠ 1 := by
    dsimp only [M_val]
    have hf := hfact_pos N
    omega
  let p : ℕ := M_val.minFac
  have hp : Nat.Prime p := Nat.minFac_prime hM_ne1
  refine ⟨p, ?_, hp⟩
  by_contra hle_not
  have hp_le : p ≤ N := by omega
  obtain ⟨a, ha⟩ := hdvd_fact hp.pos hp_le
  obtain ⟨b, hb⟩ := Nat.minFac_dvd M_val
  change N.factorial + 1 = p * b at hb
  have hp2 : 2 ≤ p := hp.two_le
  by_cases hba : b ≤ a
  · have hmul := Nat.mul_le_mul_left p hba
    omega
  · have hab : a + 1 ≤ b := by omega
    have hmul := Nat.mul_le_mul_left p hab
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

/-! ### 2. Universal Modular-Triangular & Modular-Diagonal Exterior Flux Criteria -/

/-- Product of diagonal entries `∏_{i=0}^{n-1} A_{i, i}`. -/
def diagProd {R : Type*} [CommRing R] {n : ℕ} (A : Fin n → Fin n → R) : R :=
  finProd fun i => A i i

theorem skipIdx_zero_eq_succ {n : ℕ} (i : Fin n) :
    skipIdx (0 : Fin (n + 1)) i = i.succ := by
  apply Fin.ext
  rw [val_skipIdx]
  change (if i.val < 0 then i.val else i.val + 1) = i.val + 1
  split
  · next h => omega
  · rfl

/-- **Modular Upper-Triangular Determinant Congruence**:
If `d : ℤ` divides every strictly lower-triangular entry `A i j` (`j < i`), then
`d ∣ (ringDet A - diagProd A)`. -/
theorem dvd_ringDet_sub_diagProd :
    {n : ℕ} → (d : ℤ) → (A : Fin n → Fin n → ℤ) →
    (∀ i j : Fin n, j.val < i.val → d ∣ A i j) →
    d ∣ (ringDet A - diagProd A)
  | 0, d, _, _ => by
    simp [ringDet, diagProd, finProd]
  | n + 1, d, A, hlow => by
    have hmin_diag : diagProd (col0Minor A 0) = finProd (fun i : Fin n => A i.succ i.succ) := by
      unfold diagProd col0Minor
      apply finProd_congr
      intro i
      rw [skipIdx_zero_eq_succ]
    have hdiag_split : diagProd A = A 0 0 * diagProd (col0Minor A 0) := by
      rw [hmin_diag]
      rfl
    have hdet_split :
        ringDet A - diagProd A =
          A 0 0 * (ringDet (col0Minor A 0) - diagProd (col0Minor A 0)) +
          finSum (fun s : Fin n =>
            ((-1 : ℤ) ^ (s.succ).val) * A s.succ 0 * ringDet (col0Minor A s.succ)) := by
      conv_lhs => lhs; rw [ringDet]; unfold finSum
      rw [hdiag_split]
      change ((-1 : ℤ) ^ (0 : ℕ)) * A 0 0 * ringDet (col0Minor A 0) +
          finSum (fun s : Fin n =>
            ((-1 : ℤ) ^ (s.succ).val) * A s.succ 0 * ringDet (col0Minor A s.succ)) -
          A 0 0 * diagProd (col0Minor A 0) = _
      ring
    rw [hdet_split]
    apply dvd_add
    · apply dvd_mul_of_dvd_right
      apply dvd_ringDet_sub_diagProd d (col0Minor A 0)
      intro i j hji
      unfold col0Minor
      rw [skipIdx_zero_eq_succ]
      exact hlow i.succ j.succ (by change j.val + 1 < i.val + 1; omega)
    · apply finSum_dvd_int
      intro s
      have hd0 : d ∣ A s.succ 0 := hlow s.succ 0 (by change 0 < s.val + 1; omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd0 _) _

/-- **Universal Modular-Triangular Exterior Flux Criterion**:
If `p` is prime, `(p : ℤ) ∣ W i j` for all `j < i`, and `¬ ((p : ℤ) ∣ W i i)` for all `i`,
then `exteriorFlux M W ≠ 0`. -/
theorem exteriorFlux_ne_zero_of_mod_upperTri {M p : ℕ} (hp : Nat.Prime p)
    (W : Fin (M + 1) → HorizonVec M)
    (hlow : ∀ i j : Fin (M + 1), j.val < i.val → (p : ℤ) ∣ W i j)
    (hdiag : ∀ i : Fin (M + 1), ¬ ((p : ℤ) ∣ W i i)) :
    exteriorFlux M W ≠ 0 := by
  intro hzero
  have hdvd_diff : (p : ℤ) ∣ ringDet W - diagProd W :=
    dvd_ringDet_sub_diagProd (p : ℤ) W hlow
  unfold exteriorFlux at hzero
  rw [hzero, zero_sub] at hdvd_diff
  have hdvd_diag : (p : ℤ) ∣ diagProd W := dvd_neg.mp hdvd_diff
  exact not_prime_int_dvd_finProd hp (fun i => W i i) hdiag hdvd_diag

/-- **Universal Modular-Diagonal Exterior Flux Criterion**:
If `p` is prime, `(p : ℤ) ∣ W i j` whenever `i ≠ j`, and `¬ ((p : ℤ) ∣ W i i)` on the diagonal,
then `exteriorFlux M W ≠ 0`. -/
theorem exteriorFlux_ne_zero_of_mod_diag {M p : ℕ} (hp : Nat.Prime p)
    (W : Fin (M + 1) → HorizonVec M)
    (hoff : ∀ i j : Fin (M + 1), i ≠ j → (p : ℤ) ∣ W i j)
    (hdiag : ∀ i : Fin (M + 1), ¬ ((p : ℤ) ∣ W i i)) :
    exteriorFlux M W ≠ 0 := by
  apply exteriorFlux_ne_zero_of_mod_upperTri hp W _ hdiag
  intro i j hlt
  apply hoff i j
  intro heq
  rw [heq] at hlt
  omega

/-! ### 3. Constructive Integer Polynomials (`ZPoly`) and Hasse Derivatives (`hasseDeriv`) -/

/-- Purely constructive integer polynomial `∑ c_m X^m` represented as a coefficient list. -/
abbrev ZPoly : Type := List ℤ

/-- Polymorphic Horner evaluation of `p : ZPoly` over any commutative ring `R`. -/
def evalZPoly {R : Type*} [CommRing R] : ZPoly → R → R
  | [], _ => 0
  | a :: q, x => (a : R) + x * evalZPoly q x

/-- Coefficient-wise addition on `ZPoly`. -/
def addZPoly : ZPoly → ZPoly → ZPoly
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: addZPoly p q

/-- Scalar multiplication `s * P(X)` on `ZPoly`. -/
def scaleZPoly (s : ℤ) : ZPoly → ZPoly
  | [] => []
  | a :: q => (s * a) :: scaleZPoly s q

/-- Multiply `q(X)` by the monic linear factor `(X - r)`. -/
def mulLinearSub (r : ℤ) (q : ZPoly) : ZPoly :=
  addZPoly (scaleZPoly (-r) q) (0 :: q)

/-- Multiply `q(X)` by `(X - r)^e`. -/
def iterLinearSub (r : ℤ) : ℕ → ZPoly → ZPoly
  | 0, q => q
  | e + 1, q => mulLinearSub r (iterLinearSub r e q)

/-- **Constructive Hasse Derivative `𝒟^{(m)} P ∈ ℤ[X]`** (`P(X + t) = ∑_m (𝒟^{(m)} P)(X) t^m`):
Completely division-free in `ℤ`, satisfying `m! * 𝒟^{(m)} P = P^{(m)}`. -/
def hasseDeriv : ℕ → ZPoly → ZPoly
  | 0, p => p
  | _ + 1, [] => []
  | m + 1, _ :: q => addZPoly (0 :: hasseDeriv (m + 1) q) (hasseDeriv m q)

@[simp] theorem hasseDeriv_zero (p : ZPoly) : hasseDeriv 0 p = p := by
  cases p <;> rfl

@[simp] theorem evalZPoly_nil {R : Type*} [CommRing R] (x : R) :
    evalZPoly [] x = 0 := rfl

@[simp] theorem evalZPoly_cons {R : Type*} [CommRing R] (a : ℤ) (q : ZPoly) (x : R) :
    evalZPoly (a :: q) x = (a : R) + x * evalZPoly q x := rfl

@[simp] theorem addZPoly_nil_left (q : ZPoly) : addZPoly [] q = q := rfl
@[simp] theorem addZPoly_nil_right (p : ZPoly) : addZPoly p [] = p := by cases p <;> rfl
@[simp] theorem addZPoly_cons_cons (a b : ℤ) (p q : ZPoly) :
    addZPoly (a :: p) (b :: q) = (a + b) :: addZPoly p q := rfl

theorem evalZPoly_int_cast {R : Type*} [CommRing R] (p : ZPoly) (z : ℤ) :
    ((evalZPoly p z : ℤ) : R) = evalZPoly p (z : R) := by
  induction p with
  | nil => simp
  | cons a q ih =>
    simp only [evalZPoly_cons, Int.cast_add, Int.cast_mul, Int.cast_id, ih]

theorem addZPoly_comm (p q : ZPoly) : addZPoly p q = addZPoly q p := by
  induction p generalizing q with
  | nil => simp
  | cons a p' ih =>
    cases q with
    | nil => simp
    | cons b q' => simp [add_comm, ih q']

theorem addZPoly_assoc (p q s : ZPoly) :
    addZPoly (addZPoly p q) s = addZPoly p (addZPoly q s) := by
  induction p generalizing q s with
  | nil => simp
  | cons a p' ih =>
    cases q <;> cases s <;> simp [add_assoc, ih]

theorem scaleZPoly_add (c : ℤ) (p q : ZPoly) :
    scaleZPoly c (addZPoly p q) = addZPoly (scaleZPoly c p) (scaleZPoly c q) := by
  induction p generalizing q with
  | nil => simp [scaleZPoly]
  | cons a p' ih =>
    cases q <;> simp [scaleZPoly, mul_add, ih]

theorem scaleZPoly_scale (c₁ c₂ : ℤ) (p : ZPoly) :
    scaleZPoly c₁ (scaleZPoly c₂ p) = scaleZPoly (c₁ * c₂) p := by
  induction p with
  | nil => rfl
  | cons a p' ih => simp [scaleZPoly, mul_assoc, ih]

theorem scaleZPoly_cons_zero (c : ℤ) (p : ZPoly) :
    scaleZPoly c (0 :: p) = 0 :: scaleZPoly c p := by
  simp [scaleZPoly]

/-- Exact list-level commutativity of linear factors `(X - r₁)(X - r₂)q = (X - r₂)(X - r₁)q`. -/
theorem mulLinearSub_comm (r₁ r₂ : ℤ) (q : ZPoly) :
    mulLinearSub r₁ (mulLinearSub r₂ q) = mulLinearSub r₂ (mulLinearSub r₁ q) := by
  unfold mulLinearSub
  rw [scaleZPoly_add, scaleZPoly_scale, scaleZPoly_cons_zero,
      scaleZPoly_add, scaleZPoly_scale, scaleZPoly_cons_zero]
  have hmul : (-r₁) * (-r₂) = (-r₂) * (-r₁) := mul_comm _ _
  have h0_lhs : (0 :: addZPoly (scaleZPoly (-r₂) q) (0 :: q)) =
      addZPoly (0 :: scaleZPoly (-r₂) q) (0 :: 0 :: q) := by simp
  have h0_rhs : (0 :: addZPoly (scaleZPoly (-r₁) q) (0 :: q)) =
      addZPoly (0 :: scaleZPoly (-r₁) q) (0 :: 0 :: q) := by simp
  rw [hmul, h0_lhs, h0_rhs, addZPoly_assoc, addZPoly_assoc]
  congr 1
  rw [← addZPoly_assoc, ← addZPoly_assoc,
      addZPoly_comm (0 :: scaleZPoly (-r₁) q) (0 :: scaleZPoly (-r₂) q)]

theorem iterLinearSub_mulLinearSub_comm (r₁ r₂ : ℤ) (e : ℕ) (q : ZPoly) :
    iterLinearSub r₁ e (mulLinearSub r₂ q) = mulLinearSub r₂ (iterLinearSub r₁ e q) := by
  induction e with
  | zero => rfl
  | succ d ih =>
    unfold iterLinearSub
    rw [ih, mulLinearSub_comm]

theorem iterLinearSub_comm (r₁ r₂ : ℤ) (e₁ e₂ : ℕ) (q : ZPoly) :
    iterLinearSub r₁ e₁ (iterLinearSub r₂ e₂ q) =
      iterLinearSub r₂ e₂ (iterLinearSub r₁ e₁ q) := by
  induction e₂ with
  | zero => rfl
  | succ d ih =>
    change iterLinearSub r₁ e₁ (mulLinearSub r₂ (iterLinearSub r₂ d q)) =
      mulLinearSub r₂ (iterLinearSub r₂ d (iterLinearSub r₁ e₁ q))
    rw [iterLinearSub_mulLinearSub_comm, ih]

theorem evalZPoly_add {R : Type*} [CommRing R] (p q : ZPoly) (x : R) :
    evalZPoly (addZPoly p q) x = evalZPoly p x + evalZPoly q x := by
  induction p generalizing q with
  | nil => simp
  | cons a p' ih =>
    cases q with
    | nil => simp
    | cons b q' =>
      simp only [addZPoly_cons_cons, evalZPoly_cons, Int.cast_add, ih q']
      ring

theorem evalZPoly_scale {R : Type*} [CommRing R] (s : ℤ) (p : ZPoly) (x : R) :
    evalZPoly (scaleZPoly s p) x = (s : R) * evalZPoly p x := by
  induction p with
  | nil => simp [scaleZPoly]
  | cons a p' ih =>
    simp only [scaleZPoly, evalZPoly_cons, Int.cast_mul, ih]
    ring

theorem evalZPoly_mulLinearSub {R : Type*} [CommRing R] (r : ℤ) (q : ZPoly) (x : R) :
    evalZPoly (mulLinearSub r q) x = (x - (r : R)) * evalZPoly q x := by
  unfold mulLinearSub
  rw [evalZPoly_add, evalZPoly_scale]
  simp only [evalZPoly_cons, Int.cast_neg, Int.cast_zero]
  ring

theorem evalZPoly_iterLinearSub {R : Type*} [CommRing R] (r : ℤ) (e : ℕ) (q : ZPoly) (x : R) :
    evalZPoly (iterLinearSub r e q) x = ((x - (r : R)) ^ e) * evalZPoly q x := by
  induction e with
  | zero => simp [iterLinearSub]
  | succ d ih =>
    unfold iterLinearSub
    rw [evalZPoly_mulLinearSub, ih, pow_succ]
    ring

theorem length_addZPoly_le (p q : ZPoly) :
    (addZPoly p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp
  | cons a p' ih =>
    cases q with
    | nil => simp
    | cons b q' =>
      simp only [addZPoly_cons_cons, List.length_cons]
      have h := ih q'
      omega

theorem length_scaleZPoly (s : ℤ) (p : ZPoly) : (scaleZPoly s p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a p' ih => simp [scaleZPoly, ih]

theorem length_mulLinearSub_le (r : ℤ) (q : ZPoly) :
    (mulLinearSub r q).length ≤ q.length + 1 := by
  unfold mulLinearSub
  have h := length_addZPoly_le (scaleZPoly (-r) q) (0 :: q)
  rw [length_scaleZPoly] at h
  simp only [List.length_cons] at h
  omega

theorem length_iterLinearSub_le (r : ℤ) (e : ℕ) (q : ZPoly) :
    (iterLinearSub r e q).length ≤ q.length + e := by
  induction e with
  | zero => simp [iterLinearSub]
  | succ d ih =>
    unfold iterLinearSub
    have h := length_mulLinearSub_le r (iterLinearSub r d q)
    omega

/-- Hasse derivatives of order `m ≥ p.length` evaluate identically to `0`. -/
theorem evalZPoly_hasseDeriv_eq_zero_of_length_le {R : Type*} [CommRing R]
    (p : ZPoly) {m : ℕ} (hm : p.length ≤ m) (x : R) :
    evalZPoly (hasseDeriv m p) x = 0 := by
  induction p generalizing m with
  | nil =>
    cases m <;> simp [hasseDeriv]
  | cons a q ih =>
    cases m with
    | zero => simp at hm
    | succ d =>
      simp only [List.length_cons] at hm
      unfold hasseDeriv
      rw [evalZPoly_add, evalZPoly_cons, Int.cast_zero, zero_add,
          ih (by omega : q.length ≤ d + 1), ih (by omega : q.length ≤ d), mul_zero, add_zero]

theorem evalZPoly_hasseDeriv_add {R : Type*} [CommRing R] (m : ℕ) (p q : ZPoly) (x : R) :
    evalZPoly (hasseDeriv m (addZPoly p q)) x =
      evalZPoly (hasseDeriv m p) x + evalZPoly (hasseDeriv m q) x := by
  induction p generalizing q m with
  | nil =>
    cases m <;> simp [hasseDeriv]
  | cons a p' ih =>
    cases q with
    | nil =>
      cases m <;> simp [hasseDeriv]
    | cons b q' =>
      cases m with
      | zero => exact evalZPoly_add (a :: p') (b :: q') x
      | succ d =>
        simp only [addZPoly_cons_cons, hasseDeriv, evalZPoly_add, evalZPoly_cons,
          Int.cast_zero, zero_add, ih (d + 1) q', ih d q']
        ring

theorem evalZPoly_hasseDeriv_scale {R : Type*} [CommRing R] (m : ℕ) (s : ℤ) (p : ZPoly) (x : R) :
    evalZPoly (hasseDeriv m (scaleZPoly s p)) x =
      (s : R) * evalZPoly (hasseDeriv m p) x := by
  induction p generalizing m with
  | nil =>
    cases m <;> simp [scaleZPoly, hasseDeriv]
  | cons a p' ih =>
    cases m with
    | zero => exact evalZPoly_scale s (a :: p') x
    | succ d =>
      simp only [scaleZPoly, hasseDeriv, evalZPoly_add, evalZPoly_cons,
        Int.cast_zero, zero_add, ih (d + 1), ih d]
      ring

/-- Product rule for `hasseDeriv (m + 1)` on `(X - r) * q(X)`. -/
theorem evalZPoly_hasseDeriv_succ_mulLinearSub {R : Type*} [CommRing R]
    (m : ℕ) (r : ℤ) (q : ZPoly) (x : R) :
    evalZPoly (hasseDeriv (m + 1) (mulLinearSub r q)) x =
      (x - (r : R)) * evalZPoly (hasseDeriv (m + 1) q) x +
        evalZPoly (hasseDeriv m q) x := by
  unfold mulLinearSub
  rw [evalZPoly_hasseDeriv_add, evalZPoly_hasseDeriv_scale]
  conv_lhs => rhs; unfold hasseDeriv
  rw [evalZPoly_add, evalZPoly_cons]
  simp only [Int.cast_neg, Int.cast_zero]
  ring

/-- **Root-Multiplicity Vanishing & Exact Extraction Theorem**:
For `(X - r)^e * q(X)` evaluated at `x = r`, all Hasse derivatives of order `m < e` vanish,
while the `e`-th Hasse derivative equals `q(r)`! -/
theorem evalZPoly_hasseDeriv_iterLinearSub_self {R : Type*} [CommRing R]
    (r : ℤ) (e : ℕ) (q : ZPoly) :
    (∀ m < e, evalZPoly (hasseDeriv m (iterLinearSub r e q)) (r : R) = 0) ∧
      evalZPoly (hasseDeriv e (iterLinearSub r e q)) (r : R) = evalZPoly q (r : R) := by
  induction e with
  | zero =>
    refine ⟨fun m hm => absurd hm (by omega), ?_⟩
    rw [hasseDeriv_zero]
    rfl
  | succ d ih =>
    unfold iterLinearSub
    refine ⟨?_, ?_⟩
    · intro m hm
      cases m with
      | zero =>
        rw [hasseDeriv_zero, evalZPoly_mulLinearSub, sub_self, zero_mul]
      | succ m' =>
        rw [evalZPoly_hasseDeriv_succ_mulLinearSub, sub_self, zero_mul, zero_add]
        exact ih.1 m' (by omega)
    · rw [evalZPoly_hasseDeriv_succ_mulLinearSub, sub_self, zero_mul, zero_add]
      exact ih.2

/-- **Differential Bridge Identity (`𝒟^{(1)} (𝒟^{(m)} P) = (m + 1) 𝒟^{(m + 1)} P`)**:
The ordinary formal derivative
`hasseDeriv 1` maps `hasseDeriv m p` to `(m + 1) * hasseDeriv (m+1) p`.
Exported for telescoping `d/dx (e^{-x} G(x)) = -e^{-x} g(x)` in `Bridge/ExpTranscendental`. -/
theorem evalZPoly_hasseDeriv_one_hasseDeriv {R : Type*} [CommRing R]
    (m : ℕ) (p : ZPoly) (x : R) :
    evalZPoly (hasseDeriv 1 (hasseDeriv m p)) x =
      (((m + 1 : ℕ) : R)) * evalZPoly (hasseDeriv (m + 1) p) x := by
  induction p generalizing m with
  | nil =>
    cases m <;> simp [hasseDeriv]
  | cons a q ih =>
    cases m with
    | zero =>
      rw [hasseDeriv_zero]
      push_cast
      ring
    | succ d =>
      conv_lhs =>
        arg 1; arg 2
        unfold hasseDeriv
      rw [evalZPoly_hasseDeriv_add]
      conv_lhs =>
        lhs; arg 1
        unfold hasseDeriv
      rw [evalZPoly_add, evalZPoly_cons, Int.cast_zero, zero_add,
          hasseDeriv_zero, ih (d + 1), ih d]
      conv_rhs =>
        rhs; arg 1
        unfold hasseDeriv
      rw [evalZPoly_add, evalZPoly_cons, Int.cast_zero, zero_add]
      push_cast
      ring

/-! ### 4. Product of Linear Powers, Hermite Polynomials, and `expWavefront` -/

/-- Product `∏_{i=0}^{m-1} (X - roots_i)^{exps_i}` built recursively from `[1]`. -/
def prodLinearPowers : {m : ℕ} → (Fin m → ℤ) → (Fin m → ℕ) → ZPoly
  | 0, _, _ => [1]
  | _ + 1, roots, exps =>
    iterLinearSub (roots 0) (exps 0)
      (prodLinearPowers (fun i => roots i.succ) (fun i => exps i.succ))

theorem evalZPoly_prodLinearPowers {R : Type*} [CommRing R] :
    {m : ℕ} → (roots : Fin m → ℤ) → (exps : Fin m → ℕ) → (x : R) →
    evalZPoly (prodLinearPowers roots exps) x =
      finProd (fun i => (x - (roots i : R)) ^ (exps i))
  | 0, _, _, _ => by simp [prodLinearPowers, finProd]
  | _ + 1, roots, exps, x => by
    unfold prodLinearPowers finProd
    rw [evalZPoly_iterLinearSub,
        evalZPoly_prodLinearPowers (fun i => roots i.succ) (fun i => exps i.succ) x]

theorem length_prodLinearPowers_le :
    {m : ℕ} → (roots : Fin m → ℤ) → (exps : Fin m → ℕ) →
    (prodLinearPowers roots exps).length ≤ 1 + finSum exps
  | 0, _, _ => by simp [prodLinearPowers, finSum]
  | _ + 1, roots, exps => by
    unfold prodLinearPowers finSum
    have h1 := length_iterLinearSub_le (roots 0) (exps 0)
      (prodLinearPowers (fun i => roots i.succ) (fun i => exps i.succ))
    have h2 := length_prodLinearPowers_le (fun i => roots i.succ) (fun i => exps i.succ)
    omega

/-- Commutative factor extraction: any factor `j : Fin (m + 1)` can be pulled to the outside
of `prodLinearPowers` as an exact `ZPoly` list equality! -/
theorem prodLinearPowers_pull_out :
    {m : ℕ} → (roots : Fin (m + 1) → ℤ) → (exps : Fin (m + 1) → ℕ) →
    (j : Fin (m + 1)) →
    prodLinearPowers roots exps =
      iterLinearSub (roots j) (exps j)
        (prodLinearPowers (fun i : Fin m => roots (skipIdx j i))
                          (fun i : Fin m => exps (skipIdx j i)))
  | 0, roots, exps, j => by
    have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
    subst hj
    rfl
  | d + 1, roots, exps, j => by
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · unfold prodLinearPowers
      congr 1
    · conv_lhs => unfold prodLinearPowers
      rw [prodLinearPowers_pull_out
        (fun i : Fin (d + 1) => roots i.succ)
        (fun i : Fin (d + 1) => exps i.succ) j',
        iterLinearSub_comm]
      congr 1
      conv_rhs => unfold prodLinearPowers
      have h0 : skipIdx j'.succ (0 : Fin (d + 1)) = 0 := by
        apply Fin.ext
        rw [val_skipIdx]
        change (if 0 < j'.val + 1 then 0 else 1) = 0
        split
        · rfl
        · next hn => omega
      have hsucc : ∀ i : Fin d, skipIdx j'.succ i.succ = (skipIdx j' i).succ := fun i => by
        apply Fin.ext
        rw [val_skipIdx]
        change (if i.val + 1 < j'.val + 1 then i.val + 1 else i.val + 2) =
          (skipIdx j' i).val + 1
        rw [val_skipIdx]
        split <;> split <;> omega
      dsimp only
      rw [h0]
      congr 1
      have hr : (fun i : Fin d => roots (skipIdx j' i).succ) =
          (fun i : Fin d => roots (skipIdx j'.succ i.succ)) := by
        funext i; rw [hsucc]
      have he : (fun i : Fin d => exps (skipIdx j' i).succ) =
          (fun i : Fin d => exps (skipIdx j'.succ i.succ)) := by
        funext i; rw [hsucc]
      rw [hr, he]

/-- Hermite root-exponent profile: `n - 1` at slot `r = k`, and `n` at all `r ≠ k`. -/
def hermiteExp (n : ℕ) {M : ℕ} (k r : Fin (M + 1)) : ℕ :=
  if r = k then n - 1 else n

/-- Constructive Hermite polynomial `P_{M, n, k}(X) = (X - k)^{n-1} ∏_{r ≠ k} (X - r)^n`. -/
def hermitePoly (M n : ℕ) (k : Fin (M + 1)) : ZPoly :=
  prodLinearPowers (fun r : Fin (M + 1) => (r.val : ℤ)) (hermiteExp n k)

/-- Ascending factorial
`ascFactorial n t = n * (n + 1) * ... * (n + t - 1) = (n - 1 + t)! / (n - 1)!`. -/
def ascFactorial (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => ascFactorial n d * (n + d)

theorem factorial_mul_ascFactorial {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    (n - 1).factorial * ascFactorial n t = (n - 1 + t).factorial := by
  induction t with
  | zero => simp [ascFactorial]
  | succ d ih =>
    have hidx : n - 1 + (d + 1) = (n - 1 + d) + 1 := by omega
    have hfac : n + d = (n - 1 + d) + 1 := by omega
    rw [ascFactorial, ← Nat.mul_assoc, ih, hidx, Nat.factorial_succ, hfac, Nat.mul_comm]

theorem dvd_ascFactorial_succ (n d : ℕ) : n ∣ ascFactorial n (d + 1) := by
  induction d with
  | zero =>
    simp [ascFactorial]
  | succ d' ih =>
    unfold ascFactorial
    exact dvd_mul_of_dvd_left ih _

/-- Length bound `(hermitePoly M n k).length ≤ 1 + (M + 1) * n`. -/
theorem length_hermitePoly_le (M n : ℕ) (k : Fin (M + 1)) :
    (hermitePoly M n k).length ≤ 1 + (M + 1) * n := by
  have hsum_le : ∀ {m : ℕ} (f : Fin m → ℕ), (∀ i, f i ≤ n) → finSum f ≤ m * n := by
    intro m f hf
    induction m with
    | zero => simp [finSum]
    | succ d ih =>
      unfold finSum
      have h0 := hf 0
      have ht := ih (fun j => f j.succ) (fun j => hf j.succ)
      rw [Nat.succ_mul]
      omega
  unfold hermitePoly
  refine le_trans (length_prodLinearPowers_le _ _) (Nat.add_le_add_left ?_ 1)
  apply hsum_le
  intro r
  unfold hermiteExp
  split <;> omega

/-- At every grid node `j ∈ {0, ..., M}`, all Hasse derivatives of `hermitePoly M n k`
of order `m < n - 1` vanish identically. -/
theorem hermitePoly_hasseDeriv_lt_eq_zero {R : Type*} [CommRing R]
    (M n : ℕ) (k j : Fin (M + 1)) {m : ℕ} (hm : m < n - 1) :
    evalZPoly (hasseDeriv m (hermitePoly M n k)) (j.val : R) = 0 := by
  unfold hermitePoly
  rw [prodLinearPowers_pull_out (fun r : Fin (M + 1) => (r.val : ℤ)) (hermiteExp n k) j]
  have hexp_ge : n - 1 ≤ hermiteExp n k j := by
    unfold hermiteExp; split <;> omega
  have hcast : (j.val : R) = (((j.val : ℤ) : R)) := by push_cast; rfl
  rw [hcast]
  exact (evalZPoly_hasseDeriv_iterLinearSub_self (j.val : ℤ) (hermiteExp n k j) _).1
    m (lt_of_lt_of_le hm hexp_ge)

/-- Off-diagonal vanishing at order `m = n - 1`: when `k ≠ j` (`n ≥ 1`),
`(𝒟^{(n - 1)} P_{M, n, k})(j) = 0`. -/
theorem hermitePoly_hasseDeriv_offDiag {M n : ℕ} (hn : 1 ≤ n)
    {k j : Fin (M + 1)} (hne : k ≠ j) :
    evalZPoly (hasseDeriv (n - 1) (hermitePoly M n k)) (j.val : ℤ) = 0 := by
  unfold hermitePoly
  rw [prodLinearPowers_pull_out (fun r : Fin (M + 1) => (r.val : ℤ)) (hermiteExp n k) j]
  have hexp : hermiteExp n k j = n := by
    unfold hermiteExp
    split
    · next hjk => exact absurd hjk.symm hne
    · rfl
  rw [hexp]
  exact (evalZPoly_hasseDeriv_iterLinearSub_self (j.val : ℤ) n _).1 (n - 1) (by omega)

/-- Diagonal exact evaluation at order `m = n - 1`:
`(𝒟^{(n - 1)} P_{M, n, k})(k) = ∏_{i : Fin M} (k - skipIdx k i)^n`. -/
theorem hermitePoly_hasseDeriv_diag (M n : ℕ) (k : Fin (M + 1)) :
    evalZPoly (hasseDeriv (n - 1) (hermitePoly M n k)) (k.val : ℤ) =
      finProd (fun i : Fin M => ((k.val : ℤ) - ((skipIdx k i).val : ℤ)) ^ n) := by
  unfold hermitePoly
  rw [prodLinearPowers_pull_out (fun r : Fin (M + 1) => (r.val : ℤ)) (hermiteExp n k) k]
  have hexp_k : hermiteExp n k k = n - 1 := by
    unfold hermiteExp; simp
  have hself := (evalZPoly_hasseDeriv_iterLinearSub_self (R := ℤ) (k.val : ℤ) (n - 1)
    (prodLinearPowers (fun i : Fin M => ((skipIdx k i).val : ℤ))
      (fun i : Fin M => hermiteExp n k (skipIdx k i)))).2
  simp only [Int.cast_id] at hself
  rw [hexp_k, hself, evalZPoly_prodLinearPowers]
  apply finProd_congr
  intro i
  have hskip_ne : skipIdx k i ≠ k := by
    intro heq
    have hv := congrArg Fin.val heq
    rw [val_skipIdx] at hv
    split at hv <;> omega
  have hexp_i : hermiteExp n k (skipIdx k i) = n := by
    unfold hermiteExp
    split
    · next h => exact absurd h hskip_ne
    · rfl
  rw [hexp_i, Int.cast_id]

/-- **Integer Hermite Frame Matrix Entry `hermiteEntry M n k j ∈ ℤ`**:
Sums `ascFactorial n t * (𝒟^{(n - 1 + t)} P_{M, n, k})(j)` over `t ∈ [0, M * n + 3)`
(covering the entire polynomial degree `(M + 1) * n`). -/
def hermiteEntry (M n : ℕ) (k j : Fin (M + 1)) : ℤ :=
  (Finset.range (M * n + 3)).sum fun t =>
    (ascFactorial n t : ℤ) *
      evalZPoly (hasseDeriv (n - 1 + t) (hermitePoly M n k)) (j.val : ℤ)

/-- Computational sanity check (`M = 1, p = 2`):
Row `0` is `(3, 8)` (`8/3 < e`), Row `1` is `(4, 11)` (`11/4 > e`), and `Ω_1 = 33 - 32 = 1`! -/
theorem hermiteEntry_M1_p2_flux_eq_one :
    exteriorFlux 1 (hermiteEntry 1 2) = 1 := by
  decide

/-! ### 5. Prime-Horizon Non-Vanishing & Persistent Exterior Flux of `expWavefront` -/

private theorem sum_range_head_int (g : ℕ → ℤ) (m : ℕ) :
    (Finset.range (m + 1)).sum g = g 0 + (Finset.range m).sum (fun d => g (d + 1)) := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ac_rfl

/-- Modulo `n`, `hermiteEntry M n k j` reduces identically to its `t = 0` leading term
`(𝒟^{(n - 1)} P_{M, n, k})(j)`. -/
theorem dvd_hermiteEntry_sub_lead (M n : ℕ) (k j : Fin (M + 1)) :
    (n : ℤ) ∣
      (hermiteEntry M n k j -
        evalZPoly (hasseDeriv (n - 1) (hermitePoly M n k)) (j.val : ℤ)) := by
  unfold hermiteEntry
  have hrng : M * n + 3 = (M * n + 2) + 1 := by omega
  rw [hrng, sum_range_head_int]
  have h0 : (ascFactorial n 0 : ℤ) *
      evalZPoly (hasseDeriv (n - 1 + 0) (hermitePoly M n k)) (j.val : ℤ) =
      evalZPoly (hasseDeriv (n - 1) (hermitePoly M n k)) (j.val : ℤ) := by
    simp [ascFactorial]
  rw [h0, add_sub_cancel_left]
  apply Finset.dvd_sum
  intro d _
  have hdvd_nat : n ∣ ascFactorial n (d + 1) := dvd_ascFactorial_succ n d
  have hdvd_int : (n : ℤ) ∣ (ascFactorial n (d + 1) : ℤ) := by exact_mod_cast hdvd_nat
  exact dvd_mul_of_dvd_left hdvd_int _

/-- **Prime-Horizon Non-Degeneracy Theorem**:
For every degree `M` and every prime `p > M`, `exteriorFlux M (hermiteEntry M p) ≠ 0`! -/
theorem hermiteEntry_prime_flux_ne_zero {M p : ℕ} (hp : Nat.Prime p) (hMp : M < p) :
    exteriorFlux M (hermiteEntry M p) ≠ 0 := by
  apply exteriorFlux_ne_zero_of_mod_diag hp (hermiteEntry M p)
  · -- Off-diagonal (`k ≠ j`): `(p : ℤ) ∣ hermiteEntry M p k j`
    intro k j hne
    have hdvd := dvd_hermiteEntry_sub_lead M p k j
    rw [hermitePoly_hasseDeriv_offDiag (Nat.le_of_lt hp.one_lt) hne, sub_zero] at hdvd
    exact hdvd
  · -- Diagonal (`k = j`): `¬ ((p : ℤ) ∣ hermiteEntry M p k k)`
    intro k hdvd_entry
    have hdvd_diff := dvd_hermiteEntry_sub_lead M p k k
    have hdvd_lead : (p : ℤ) ∣
        evalZPoly (hasseDeriv (p - 1) (hermitePoly M p k)) (k.val : ℤ) := by
      have hsub := dvd_sub hdvd_entry hdvd_diff
      rwa [sub_sub_cancel] at hsub
    rw [hermitePoly_hasseDeriv_diag] at hdvd_lead
    apply not_prime_int_dvd_finProd hp
      (fun i : Fin M => ((k.val : ℤ) - ((skipIdx k i).val : ℤ)) ^ p) _ hdvd_lead
    intro i
    apply not_prime_int_dvd_pow hp p
    rintro ⟨q, hq⟩
    have habs := congrArg Int.natAbs hq
    rw [Int.natAbs_mul, Int.natAbs_natCast] at habs
    let diffNat : ℕ := ((k.val : ℤ) - ((skipIdx k i).val : ℤ)).natAbs
    have hdiff_pos : 0 < diffNat := by
      dsimp only [diffNat]
      have hv : (skipIdx k i).val ≠ k.val := by
        rw [val_skipIdx]; split <;> omega
      omega
    have hdiff_le_M : diffNat ≤ M := by
      dsimp only [diffNat]
      have hk_lt : k.val < M + 1 := k.isLt
      have hs_lt : (skipIdx k i).val < M + 1 := (skipIdx k i).isLt
      omega
    have hp_le_diff : p ≤ diffNat := Nat.le_of_dvd hdiff_pos ⟨q.natAbs, habs⟩
    omega

/-- Scale index `n = B / (M + 1) + 1 ≥ 1`
multiplexing `M + 1` frame vectors into a single stream. -/
def expScale (M B : ℕ) : ℕ :=
  B / (M + 1) + 1

/-- Slot index `k = B % (M + 1) ∈ Fin (M + 1)`. -/
def expSlot (M B : ℕ) : Fin (M + 1) :=
  ⟨B % (M + 1), Nat.mod_lt B (Nat.succ_pos M)⟩

/-- **The Constructive Hermite--Euler Wavefront `expWavefront M : ℕ → HorizonVec M`**:
Time-multiplexes the `(M + 1)`-frame `hermiteEntry M n` across budget steps `B : ℕ`. -/
def expWavefront (M : ℕ) (B : ℕ) : HorizonVec M :=
  hermiteEntry M (expScale M B) (expSlot M B)

private theorem div_mod_pack {d q r : ℕ} (hr : r < d) :
    (q * d + r) / d = q ∧ (q * d + r) % d = r := by
  have hd : 0 < d := by omega
  induction q with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add]
    exact ⟨Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr⟩
  | succ k ih =>
    have hrew : (k + 1) * d + r = (k * d + r) + d := by
      rw [Nat.succ_mul, Nat.add_right_comm]
    rw [hrew, Nat.add_div_right _ hd, Nat.add_mod_right, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

/-- **Persistent Exterior Flux of `expWavefront M`** (for every operator degree `M ≥ 0`):
Across prime-horizon blocks `B_i = (p - 1)(M + 1) + i` (`p > M`), the exterior flux `Ω_M`
never collapses! -/
theorem expWavefront_hasPersistentFlux (M : ℕ) :
    HasPersistentFlux M (expWavefront M) := by
  intro B_min
  obtain ⟨p, hp_gt, hp_prime⟩ := exists_prime_gt_constructive (max M (B_min + 1))
  have hMp : M < p := lt_of_le_of_lt (le_max_left M (B_min + 1)) hp_gt
  have hBp : B_min + 1 < p := lt_of_le_of_lt (le_max_right M (B_min + 1)) hp_gt
  let B_seq : Fin (M + 1) → ℕ := fun i => (p - 1) * (M + 1) + i.val
  refine ⟨B_seq, ?_, ?_⟩
  · refine ⟨?_, fun i j hij => ?_⟩
    · dsimp only [B_seq]
      have hp1 : B_min ≤ p - 1 := by omega
      calc
        B_min = B_min * 1 := (Nat.mul_one B_min).symm
        _ ≤ (p - 1) * (M + 1) := Nat.mul_le_mul hp1 (by omega)
        _ ≤ (p - 1) * (M + 1) + (0 : Fin (M + 1)).val := Nat.le_add_right _ _
    · dsimp only [B_seq]
      omega
  · have hsample : sampleHorizons (expWavefront M) B_seq = hermiteEntry M p := by
      funext i
      unfold sampleHorizons expWavefront
      have hdm := div_mod_pack i.isLt (q := p - 1)
      have hsc : expScale M (B_seq i) = p := by
        unfold expScale
        dsimp only [B_seq]
        rw [hdm.1]
        have hp2 := hp_prime.two_le
        omega
      have hsl : expSlot M (B_seq i) = i := by
        apply Fin.ext
        unfold expSlot
        dsimp only [B_seq]
        exact hdm.2
      rw [hsc, hsl]
    rw [hsample]
    exact hermiteEntry_prime_flux_ne_zero hp_prime hMp

end Horizon

end ConstructiveContinuum
