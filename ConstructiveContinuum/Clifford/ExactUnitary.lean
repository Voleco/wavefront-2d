/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Clifford.SchurInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `i`-Free Operator Cayley Unitary Dynamics and Discrete Noether Conservation (`ExactUnitary`)

File path: `ConstructiveContinuum/Clifford/ExactUnitary.lean`

This file completes the `Clifford/` layer by constructing the arbitrary-dimension `i`-free
unitary evolution engine `U(τ) = (1 - τ J H)(1 + τ J H)⁻¹` over `RatComplex` via `schurInv`:
1. **Unitary Matrix Group (`IsUnitary`)**: Closure under `*`, `1`, `matDag`, and powers, with
   exact sesquilinear inner-product and squared-norm preservation.
2. **Skew-Hermitian Operator Cayley Transform (`cayleyFromSkew`)**: Proves unconditionally for
   any `A† = -A` that `cayleyFromSkew A` is two-sided unitary with `U(A)† = U(-A)`.
3. **`i`-Free Quantum Evolution (`cayleyUnitary τ H`) & Discrete Noether's Theorem**:
   For any Hermitian `H† = H` and step `τ : ℚ`:
   * Observables have purely real rational expectation values (`im_vecDot_eq_zero_of_hermitian`);
   * Every symmetry `[Q, H] = 0` (including energy `Q = H`) commutes **identically** with
     `cayleyUnitary τ H` at finite step `τ`;
   * Eager `Array`-memoized multi-step evolution `evolveUnitary` conserves total probability
     `vecNormSq` and every Noether expectation `expectRat Q` with **zero numerical drift**!
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Clifford

open Valuation Valuation.RatComplex Horizon

/-! ### 1. Helper Ring Identities, `IsUnitary`, and Rational Expectation Values -/

private theorem mul_four_mid {R : Type*} [Semigroup R] (a b c d : R) :
    (a * b) * (c * d) = a * (b * c) * d := by
  rw [mul_assoc a b (c * d), ← mul_assoc b c d, ← mul_assoc a (b * c) d]

/-- If `X` commutes with `M`, then `X` commutes with any two-sided inverse `L` of `M`. -/
theorem comm_of_inv_comm {n : ℕ} {M L X : CMat n}
    (hLM : L * M = 1) (hML : M * L = 1) (hXM : X * M = M * X) :
    L * X = X * L := by
  calc
    L * X = (L * X) * 1 := (mul_one _).symm
    _ = (L * X) * (M * L) := by rw [hML]
    _ = L * (X * M) * L := mul_four_mid L X M L
    _ = L * (M * X) * L := by rw [hXM]
    _ = (L * M) * (X * L) := (mul_four_mid L M X L).symm
    _ = 1 * (X * L) := by rw [hLM]
    _ = X * L := one_mul _

@[simp]
theorem matSmul_zero_left {n : ℕ} (A : CMat n) : matSmul 0 A = 0 :=
  CMat.ext fun i j => zero_mul (A i j)

@[simp]
theorem matSmul_one_left {n : ℕ} (A : CMat n) : matSmul 1 A = A :=
  CMat.ext fun i j => one_mul (A i j)

theorem matSmul_mul_left {n : ℕ} (z : RatComplex) (A B : CMat n) :
    matSmul z A * B = matSmul z (A * B) :=
  CMat.ext fun i k => by
    simp only [CMat.mul_apply, matSmul_apply, ← finSum_mul_left]
    apply finSum_congr
    intro j
    exact mul_assoc z (A i j) (B j k)

theorem mul_matSmul_right {n : ℕ} (z : RatComplex) (A B : CMat n) :
    A * matSmul z B = matSmul z (A * B) :=
  CMat.ext fun i k => by
    simp only [CMat.mul_apply, matSmul_apply, ← finSum_mul_left]
    apply finSum_congr
    intro j
    ring

/-- **Two-Sided Unitary Predicate (`IsUnitary U`)**: `U† * U = 1 ∧ U * U† = 1`. -/
def IsUnitary {n : ℕ} (U : CMat n) : Prop :=
  matDag U * U = 1 ∧ U * matDag U = 1

theorem isUnitary_one (n : ℕ) : IsUnitary (1 : CMat n) := by
  unfold IsUnitary
  rw [matDag_one, mul_one]
  exact ⟨rfl, rfl⟩

theorem IsUnitary.matDag {n : ℕ} {U : CMat n} (hU : IsUnitary U) :
    IsUnitary (Clifford.matDag U) := by
  unfold IsUnitary at hU ⊢
  rw [matDag_dag]
  exact ⟨hU.2, hU.1⟩

theorem IsUnitary.mul {n : ℕ} {U V : CMat n} (hU : IsUnitary U) (hV : IsUnitary V) :
    IsUnitary (U * V) := by
  rcases hU with ⟨hU1, hU2⟩
  rcases hV with ⟨hV1, hV2⟩
  constructor
  · rw [matDag_mul, mul_four_mid, hU1, mul_one, hV1]
  · rw [matDag_mul, mul_four_mid, hV2, mul_one, hU2]

theorem IsUnitary.pow {n : ℕ} {U : CMat n} (hU : IsUnitary U) (k : ℕ) :
    IsUnitary (U ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact isUnitary_one n
  | succ m ih =>
    rw [pow_succ]
    exact ih.mul hU

/-- Unitary operators preserve the full sesquilinear inner product `⟨U u, U v⟩ = ⟨u, v⟩`. -/
theorem IsUnitary.vecDot_matVec {n : ℕ} {U : CMat n} (hU : IsUnitary U) (u v : CVec n) :
    vecDot (matVec U u) (matVec U v) = vecDot u v := by
  rw [vecDot_matVec_right, ← matVec_mul, hU.1, matVec_one]

/-- Unitary operators preserve the squared rational probability norm `‖U v‖² = ‖v‖²`. -/
theorem IsUnitary.vecNormSq_matVec {n : ℕ} {U : CMat n} (hU : IsUnitary U) (v : CVec n) :
    vecNormSq (matVec U v) = vecNormSq v :=
  vecNormSq_matVec_of_left_unitary hU.1 v

/-- Rational expectation value `Re ⟨ψ, Q ψ⟩ ∈ ℚ` of an operator `Q` in state `ψ`. -/
def expectRat {n : ℕ} (Q : CMat n) (ψ : CVec n) : ℚ :=
  (vecDot ψ (matVec Q ψ)).re

/-- **Reality of Hermitian Expectation Values**:
If `Q† = Q`, the symplectic/imaginary part of `⟨ψ, Q ψ⟩` vanishes identically! -/
theorem im_vecDot_eq_zero_of_hermitian {n : ℕ} {Q : CMat n} (hQ : IsHermitian Q) (ψ : CVec n) :
    (vecDot ψ (matVec Q ψ)).im = 0 ∧
    vecDot ψ (matVec Q ψ) = ofRat (expectRat Q ψ) := by
  have hself : (vecDot ψ (matVec Q ψ)).conj = vecDot ψ (matVec Q ψ) := by
    rw [vecDot_conj, vecDot_matVec_right, hQ]
  have him : -(vecDot ψ (matVec Q ψ)).im = (vecDot ψ (matVec Q ψ)).im :=
    congrArg RatComplex.im hself
  have him0 : (vecDot ψ (matVec Q ψ)).im = 0 := by linarith [him]
  refine ⟨him0, ?_⟩
  ext
  · rfl
  · exact him0

/-! ### 2. Operator Cayley Transform for General Skew-Hermitian Generators -/

theorem isSkewHermitian_zero (n : ℕ) : IsSkewHermitian (0 : CMat n) := by
  unfold IsSkewHermitian
  rw [matDag_zero, neg_zero]

theorem isSkewHermitian_neg {n : ℕ} {A : CMat n} (hA : IsSkewHermitian A) :
    IsSkewHermitian (-A) := by
  unfold IsSkewHermitian at hA ⊢
  rw [matDag_neg, hA]

/-- `(1 - A)` and `(1 + A)` commute identically in any matrix ring `CMat n`. -/
theorem one_sub_mul_one_add {n : ℕ} (A : CMat n) :
    (1 - A) * (1 + A) = (1 + A) * (1 - A) := by
  have hlhs : (1 - A) * (1 + A) = 1 - A + (A - A * A) := by
    rw [mul_add, mul_one, sub_mul, one_mul]
  have hrhs : (1 + A) * (1 - A) = 1 + A - (A + A * A) := by
    rw [mul_sub, mul_one, add_mul, one_mul]
  rw [hlhs, hrhs]
  apply CMat.ext
  intro i j
  simp only [CMat.add_apply, CMat.sub_apply]
  ring

/-- **Skew-Hermitian Operator Cayley Transform `cayleyFromSkew A`**:
`U(A) = (1 - A) * schurInv (1 + A)`. -/
def cayleyFromSkew {n : ℕ} (A : CMat n) : CMat n :=
  (1 - A) * schurInv (1 + A)

@[simp]
theorem cayleyFromSkew_zero (n : ℕ) : cayleyFromSkew (0 : CMat n) = 1 := by
  unfold cayleyFromSkew
  rw [sub_zero, add_zero, one_mul]
  have h1 := (schurInv_one_add_skew (isSkewHermitian_zero n)).1
  rwa [add_zero, one_mul] at h1

/-- Factors `(1 - A)` and `schurInv (1 + A)` commute whenever `A† = -A`. -/
theorem cayleyFromSkew_eq_inv_mul {n : ℕ} {A : CMat n} (hA : IsSkewHermitian A) :
    cayleyFromSkew A = schurInv (1 + A) * (1 - A) := by
  obtain ⟨hR, hL⟩ := schurInv_one_add_skew hA
  unfold cayleyFromSkew
  exact (comm_of_inv_comm hL hR (one_sub_mul_one_add A)).symm

/-- **Adjoint = Sign Reversal**: For skew-Hermitian `A`, `U(A)† = U(-A)`. -/
theorem matDag_cayleyFromSkew {n : ℕ} {A : CMat n} (hA : IsSkewHermitian A) :
    matDag (cayleyFromSkew A) = cayleyFromSkew (-A) := by
  have hacc : IsStrictlyAccretive (1 + A) := isStrictlyAccretive_one_add_of_skew hA
  have hd_pos : matDag (1 + A) = 1 - A := by
    rw [matDag_add, matDag_one, hA, ← sub_eq_add_neg]
  have hd_neg : matDag (1 - A) = 1 + A := by
    rw [matDag_sub, matDag_one, hA, sub_neg_eq_add]
  have hcomm := cayleyFromSkew_eq_inv_mul (isSkewHermitian_neg hA)
  rw [← sub_eq_add_neg, sub_neg_eq_add] at hcomm
  conv_lhs => unfold cayleyFromSkew
  rw [matDag_mul, matDag_schurInv hacc, hd_pos, hd_neg]
  exact hcomm.symm

/-- **Exact Inversion by Sign Reversal**: `cayleyFromSkew (-A) * cayleyFromSkew A = 1`. -/
theorem cayleyFromSkew_neg_mul {n : ℕ} {A : CMat n} (hA : IsSkewHermitian A) :
    cayleyFromSkew (-A) * cayleyFromSkew A = 1 := by
  have hnegA : IsSkewHermitian (-A) := isSkewHermitian_neg hA
  have hcomm_neg := cayleyFromSkew_eq_inv_mul hnegA
  rw [← sub_eq_add_neg, sub_neg_eq_add] at hcomm_neg
  have hcomm_pos := cayleyFromSkew_eq_inv_mul hA
  have hcancel1 := (schurInv_one_add_skew hA).1
  have hcancel2 := (schurInv_one_add_skew hnegA).2
  rw [← sub_eq_add_neg] at hcancel2
  calc
    cayleyFromSkew (-A) * cayleyFromSkew A
      = (schurInv (1 - A) * (1 + A)) * (schurInv (1 + A) * (1 - A)) := by
          rw [hcomm_neg, hcomm_pos]
    _ = schurInv (1 - A) * ((1 + A) * schurInv (1 + A)) * (1 - A) :=
          mul_four_mid _ _ _ _
    _ = schurInv (1 - A) * 1 * (1 - A) := by rw [hcancel1]
    _ = schurInv (1 - A) * (1 - A) := by rw [mul_one]
    _ = 1 := hcancel2

theorem cayleyFromSkew_mul_neg {n : ℕ} {A : CMat n} (hA : IsSkewHermitian A) :
    cayleyFromSkew A * cayleyFromSkew (-A) = 1 := by
  have h := cayleyFromSkew_neg_mul (isSkewHermitian_neg hA)
  rwa [neg_neg] at h

/-- **Master Skew-Hermitian Cayley Unitarity Theorem**:
Whenever `A† = -A`, `cayleyFromSkew A` is strictly two-sided unitary (`IsUnitary`). -/
theorem isUnitary_cayleyFromSkew {n : ℕ} {A : CMat n} (hA : IsSkewHermitian A) :
    IsUnitary (cayleyFromSkew A) := by
  unfold IsUnitary
  rw [matDag_cayleyFromSkew hA]
  exact ⟨cayleyFromSkew_neg_mul hA, cayleyFromSkew_mul_neg hA⟩

/-- Symmetry preservation: any `Q` commuting with `A` commutes with `cayleyFromSkew A`. -/
theorem cayleyFromSkew_comm_of_comm {n : ℕ} {A Q : CMat n}
    (hA : IsSkewHermitian A) (hQA : Q * A = A * Q) :
    cayleyFromSkew A * Q = Q * cayleyFromSkew A := by
  obtain ⟨hR, hL⟩ := schurInv_one_add_skew hA
  have hQ_plus : Q * (1 + A) = (1 + A) * Q := by
    rw [mul_add, mul_one, add_mul, one_mul, hQA]
  have hQ_minus : (1 - A) * Q = Q * (1 - A) := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hQA]
  have hQ_inv : schurInv (1 + A) * Q = Q * schurInv (1 + A) :=
    comm_of_inv_comm hL hR hQ_plus
  unfold cayleyFromSkew
  calc
    (1 - A) * schurInv (1 + A) * Q
      = (1 - A) * (schurInv (1 + A) * Q) := mul_assoc _ _ _
    _ = (1 - A) * (Q * schurInv (1 + A)) := by rw [hQ_inv]
    _ = ((1 - A) * Q) * schurInv (1 + A) := (mul_assoc _ _ _).symm
    _ = (Q * (1 - A)) * schurInv (1 + A) := by rw [hQ_minus]
    _ = Q * ((1 - A) * schurInv (1 + A)) := mul_assoc _ _ _

/-! ### 3. `i`-Free Quantum Evolution `cayleyUnitary` and Discrete Noether's Theorem -/

/-- `i`-free skew-Hermitian generator `τ J H = matSmul (ofRat τ * sympUnit) H`. -/
def skewGen {n : ℕ} (τ : ℚ) (H : CMat n) : CMat n :=
  matSmul (ofRat τ * sympUnit) H

/-- **The Exact `i`-Free Cayley Unitary Evolution Operator**:
`U(τ, H) = (1 - τ J H)(1 + τ J H)⁻¹ ∈ CMat n`. -/
def cayleyUnitary {n : ℕ} (τ : ℚ) (H : CMat n) : CMat n :=
  cayleyFromSkew (skewGen τ H)

/-- Second-order Crank--Nicolson midpoint propagator `U_{CN}(Δt, H) = cayleyUnitary (Δt / 2) H`
matching `exp(-J H Δt)` up to `O(Δt³)` while preserving exact unitarity at finite `Δt : ℚ`. -/
def crankNicolsonUnitary {n : ℕ} (Δt : ℚ) (H : CMat n) : CMat n :=
  cayleyUnitary (Δt / 2) H

@[simp]
theorem skewGen_zero {n : ℕ} (H : CMat n) : skewGen 0 H = 0 := by
  unfold skewGen
  rw [ofRat_zero, zero_mul, matSmul_zero_left]

theorem skewGen_neg {n : ℕ} (τ : ℚ) (H : CMat n) :
    skewGen (-τ) H = -skewGen τ H := by
  unfold skewGen
  rw [ofRat_neg, neg_mul, matSmul_neg_left]

/-- `skewGen τ H` is skew-Hermitian whenever `H` is Hermitian. -/
theorem isSkewHermitian_skewGen {n : ℕ} (τ : ℚ) {H : CMat n} (hH : IsHermitian H) :
    IsSkewHermitian (skewGen τ H) :=
  isSkewHermitian_smul_sympUnit τ hH

@[simp]
theorem cayleyUnitary_zero {n : ℕ} (H : CMat n) : cayleyUnitary 0 H = 1 := by
  unfold cayleyUnitary
  rw [skewGen_zero, cayleyFromSkew_zero]

/-- **Exact Unitarity of `cayleyUnitary τ H`**:
For **every** Hermitian Hamiltonian `H† = H` and **every** rational step `τ : ℚ` (arbitrarily
large or small!), `cayleyUnitary τ H` is strictly unitary without poles or truncation error! -/
theorem isUnitary_cayleyUnitary {n : ℕ} (τ : ℚ) {H : CMat n} (hH : IsHermitian H) :
    IsUnitary (cayleyUnitary τ H) :=
  isUnitary_cayleyFromSkew (isSkewHermitian_skewGen τ hH)

/-- **Microscopic Time-Reversal Symmetry**: `(cayleyUnitary τ H)† = cayleyUnitary (-τ) H`. -/
theorem matDag_cayleyUnitary {n : ℕ} (τ : ℚ) {H : CMat n} (hH : IsHermitian H) :
    matDag (cayleyUnitary τ H) = cayleyUnitary (-τ) H := by
  unfold cayleyUnitary
  rw [matDag_cayleyFromSkew (isSkewHermitian_skewGen τ hH), skewGen_neg]

@[simp]
theorem cayleyUnitary_neg_mul {n : ℕ} (τ : ℚ) {H : CMat n} (hH : IsHermitian H) :
    cayleyUnitary (-τ) H * cayleyUnitary τ H = 1 := by
  unfold cayleyUnitary
  rw [skewGen_neg]
  exact cayleyFromSkew_neg_mul (isSkewHermitian_skewGen τ hH)

@[simp]
theorem cayleyUnitary_mul_neg {n : ℕ} (τ : ℚ) {H : CMat n} (hH : IsHermitian H) :
    cayleyUnitary τ H * cayleyUnitary (-τ) H = 1 := by
  unfold cayleyUnitary
  rw [skewGen_neg]
  exact cayleyFromSkew_mul_neg (isSkewHermitian_skewGen τ hH)

/-- **Exact Discrete Noether's Theorem (Operator Form)**:
Every symmetry `Q` commuting with `H` (`Q * H = H * Q`) commutes **identically** with
`cayleyUnitary τ H` at every finite rational step `τ : ℚ`! -/
theorem cayleyUnitary_comm_of_comm {n : ℕ} (τ : ℚ) {H Q : CMat n}
    (hH : IsHermitian H) (hQH : Q * H = H * Q) :
    cayleyUnitary τ H * Q = Q * cayleyUnitary τ H := by
  apply cayleyFromSkew_comm_of_comm (isSkewHermitian_skewGen τ hH)
  change Q * matSmul (ofRat τ * sympUnit) H = matSmul (ofRat τ * sympUnit) H * Q
  rw [mul_matSmul_right, matSmul_mul_left, hQH]

/-- In particular, `cayleyUnitary τ H` commutes identically with the Hamiltonian `H` itself. -/
theorem cayleyUnitary_comm_self {n : ℕ} (τ : ℚ) {H : CMat n} (hH : IsHermitian H) :
    cayleyUnitary τ H * H = H * cayleyUnitary τ H :=
  cayleyUnitary_comm_of_comm τ hH rfl

/-- **Exact 1D Consistency with `CayleyRotor.lean`**:
On `CMat 1` with unit Hamiltonian `H = 1`, `cayleyUnitary τ 1 0 0 = rotorComplex (-τ)`. -/
theorem cayleyUnitary_dim1_one (τ : ℚ) :
    cayleyUnitary τ (1 : CMat 1) 0 0 = rotorComplex (-τ) := by
  have h1_mul : ∀ X Y : CMat 1, (X * Y) 0 0 = X 0 0 * Y 0 0 := fun X Y => by
    rw [CMat.mul_apply, finSum_one]
  have hH : IsHermitian (1 : CMat 1) := matDag_one 1
  have hskew : IsSkewHermitian (skewGen τ (1 : CMat 1)) :=
    isSkewHermitian_skewGen τ hH
  have hacc : IsStrictlyAccretive (1 + skewGen τ (1 : CMat 1)) :=
    isStrictlyAccretive_one_add_of_skew hskew
  have hpiv : (1 + skewGen τ (1 : CMat 1)) 0 0 ≠ 0 :=
    pivot_ne_zero_of_accretive hacc
  have hinv_mat := (schurInv_one_add_skew hskew).1
  have hinv_00 : (1 + skewGen τ (1 : CMat 1)) 0 0 *
      schurInv (1 + skewGen τ (1 : CMat 1)) 0 0 = 1 := by
    have h := congrArg (fun M : CMat 1 => M 0 0) hinv_mat
    rw [h1_mul] at h
    simpa using h
  have hschur_eq : schurInv (1 + skewGen τ (1 : CMat 1)) 0 0 =
      ((1 + skewGen τ (1 : CMat 1)) 0 0)⁻¹ := by
    calc
      schurInv (1 + skewGen τ (1 : CMat 1)) 0 0
        = ((1 + skewGen τ (1 : CMat 1)) 0 0)⁻¹ *
            ((1 + skewGen τ (1 : CMat 1)) 0 0 *
              schurInv (1 + skewGen τ (1 : CMat 1)) 0 0) := by
            rw [← mul_assoc, inv_mul_cancel₀ hpiv, one_mul]
      _ = ((1 + skewGen τ (1 : CMat 1)) 0 0)⁻¹ * 1 := by rw [hinv_00]
      _ = ((1 + skewGen τ (1 : CMat 1)) 0 0)⁻¹ := mul_one _
  have hgen_00 : skewGen τ (1 : CMat 1) 0 0 = ofRat τ * sympUnit := by
    unfold skewGen
    simp [CMat.one_apply]
  unfold cayleyUnitary cayleyFromSkew
  rw [h1_mul, hschur_eq]
  simp only [CMat.sub_apply, CMat.add_apply, CMat.one_apply, ↓reduceIte, hgen_00]
  exact rotorComplex_eq_cayley_neg τ

/-! ### 4. Eager `O(k · n²)` Multi-Step Quantum Propagator and Zero-Drift Laws -/

/-- Pure functional specification of `k`-step state evolution `ψ ↦ U^k ψ`. -/
def evolveSteps {n : ℕ} (U : CMat n) : ℕ → CVec n → CVec n
  | 0, ψ => ψ
  | k + 1, ψ => evolveSteps U k (matVec U ψ)

/-- Eager tail-recursive `Array`-backed worker executing `k` steps in `O(k · n²)` time
with zero closure accumulation under strict call-by-value evaluation. -/
def evolveBoxSteps {n : ℕ} (uBox : BoxedMat n) :
    ℕ → BoxedVec RatComplex n → BoxedVec RatComplex n
  | 0, ψBox => ψBox
  | k + 1, ψBox => evolveBoxSteps uBox k (BoxedVec.ofFn (matVec (unboxMat uBox) ψBox.get))

/-- High-speed `k`-step Cayley unitary evolution: computes `cayleyUnitary τ H` **once** in
`O(n³)`, boxes it strictly as a `BoxedMat`, and steps `ψ` `k` times in `O(k · n²)`. -/
def evolveUnitary {n : ℕ} (τ : ℚ) (H : CMat n) (k : ℕ) (ψ : CVec n) : CVec n :=
  (evolveBoxSteps (boxMat (cayleyUnitary τ H)) k (BoxedVec.ofFn ψ)).get

@[simp]
theorem evolveSteps_zero {n : ℕ} (U : CMat n) (ψ : CVec n) :
    evolveSteps U 0 ψ = ψ := rfl

@[simp]
theorem evolveSteps_succ {n : ℕ} (U : CMat n) (k : ℕ) (ψ : CVec n) :
    evolveSteps U (k + 1) ψ = evolveSteps U k (matVec U ψ) := rfl

theorem get_evolveBoxSteps {n : ℕ} (uBox : BoxedMat n) :
    (k : ℕ) → (ψBox : BoxedVec RatComplex n) →
    (evolveBoxSteps uBox k ψBox).get = evolveSteps (unboxMat uBox) k ψBox.get
  | 0, _ => rfl
  | k + 1, ψBox => by
    change (evolveBoxSteps uBox k (BoxedVec.ofFn (matVec (unboxMat uBox) ψBox.get))).get =
      evolveSteps (unboxMat uBox) k (matVec (unboxMat uBox) ψBox.get)
    rw [get_evolveBoxSteps uBox k, BoxedVec.get_ofFn_eq]

theorem evolveUnitary_eq {n : ℕ} (τ : ℚ) (H : CMat n) (k : ℕ) (ψ : CVec n) :
    evolveUnitary τ H k ψ = evolveSteps (cayleyUnitary τ H) k ψ := by
  unfold evolveUnitary
  rw [get_evolveBoxSteps, unboxMat_boxMat, BoxedVec.get_ofFn_eq]

/-- Single-step expectation conservation for any operator `Q` commuting with unitary `U`. -/
theorem vecDot_matVec_conserved_of_comm {n : ℕ} {U Q : CMat n}
    (hU : IsUnitary U) (hUQ : U * Q = Q * U) (ψ : CVec n) :
    vecDot (matVec U ψ) (matVec Q (matVec U ψ)) = vecDot ψ (matVec Q ψ) := by
  rw [← matVec_mul, ← hUQ, matVec_mul, hU.vecDot_matVec]

/-- `k`-step norm preservation for any unitary operator `U`. -/
theorem vecNormSq_evolveSteps {n : ℕ} {U : CMat n} (hU : IsUnitary U)
    (k : ℕ) (ψ : CVec n) :
    vecNormSq (evolveSteps U k ψ) = vecNormSq ψ := by
  induction k generalizing ψ with
  | zero => rfl
  | succ m ih =>
    rw [evolveSteps_succ, ih (matVec U ψ), hU.vecNormSq_matVec]

/-- `k`-step Noether expectation preservation for any `Q` commuting with unitary `U`. -/
theorem vecDot_evolveSteps_conserved {n : ℕ} {U Q : CMat n}
    (hU : IsUnitary U) (hUQ : U * Q = Q * U) (k : ℕ) (ψ : CVec n) :
    vecDot (evolveSteps U k ψ) (matVec Q (evolveSteps U k ψ)) =
      vecDot ψ (matVec Q ψ) := by
  induction k generalizing ψ with
  | zero => rfl
  | succ m ih =>
    rw [evolveSteps_succ, ih (matVec U ψ), vecDot_matVec_conserved_of_comm hU hUQ]

/-- **Main Theorem 1 (Arbitrary-Step Zero-Drift Probability Conservation)**:
For any Hermitian `H`, rational step `τ : ℚ`, initial state `ψ : CVec n`, and step count `k : ℕ`,
`vecNormSq (evolveUnitary τ H k ψ) = vecNormSq ψ` holds with **zero numerical error**! -/
theorem vecNormSq_evolveUnitary {n : ℕ} (τ : ℚ) {H : CMat n} (hH : IsHermitian H)
    (k : ℕ) (ψ : CVec n) :
    vecNormSq (evolveUnitary τ H k ψ) = vecNormSq ψ := by
  rw [evolveUnitary_eq]
  exact vecNormSq_evolveSteps (isUnitary_cayleyUnitary τ hH) k ψ

/-- **Main Theorem 2 (Exact Discrete Noether Conservation Across Arbitrary Steps)**:
For any Hermitian `H`, symmetry observable `Q` satisfying `Q * H = H * Q`, step `τ : ℚ`, and
step count `k : ℕ`, the rational expectation `expectRat Q` is **strictly invariant**! -/
theorem expectRat_evolveUnitary_conserved {n : ℕ} (τ : ℚ) {H Q : CMat n}
    (hH : IsHermitian H) (hQH : Q * H = H * Q) (k : ℕ) (ψ : CVec n) :
    expectRat Q (evolveUnitary τ H k ψ) = expectRat Q ψ := by
  unfold expectRat
  rw [evolveUnitary_eq,
      vecDot_evolveSteps_conserved
        (isUnitary_cayleyUnitary τ hH) (cayleyUnitary_comm_of_comm τ hH hQH) k ψ]

/-- **Main Theorem 3 (Exact Energy Conservation Across Arbitrary Steps)**:
In particular, taking `Q = H`, the rational energy expectation `expectRat H` is conserved
identically across all `k : ℕ` discrete time steps! -/
theorem energy_evolveUnitary_conserved {n : ℕ} (τ : ℚ) {H : CMat n} (hH : IsHermitian H)
    (k : ℕ) (ψ : CVec n) :
    expectRat H (evolveUnitary τ H k ψ) = expectRat H ψ :=
  expectRat_evolveUnitary_conserved τ hH rfl k ψ

end Clifford

end ConstructiveContinuum
