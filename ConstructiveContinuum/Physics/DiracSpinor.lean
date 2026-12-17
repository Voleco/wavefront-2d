/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Torus.MobiusSpin
public import ConstructiveContinuum.Physics.BornBudget
public import ConstructiveContinuum.Physics.CliffordOscillator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `i`-Free Relativistic Dirac Spinors, Zitterbewegung, and `4π` Interferometry (`DiracSpinor`)

File path: `ConstructiveContinuum/Physics/DiracSpinor.lean`

This file reconstructs the 3D relativistic Dirac equation and fermionic spin interferometry
strictly over `ℚ`---without `√(p² + m²)`, `√2`, `i`, `Real`, or `Classical.choice`:
1. **`2 × 2` Block Calculus on `CMat 4` (`bispinor`, `blockMat4`)**:
   Reduces `4 × 4` Dirac algebra to `2 × 2` Pauli/Zeeman blocks (`blockMat4_mul`).
2. **`i`-Free 3D Dirac Operator, Einstein Dispersion, & Relativistic Noether Laws**:
   * Exact matrix identity `(diracHam p m)² = (|p|² + m²) • I₄` without square roots;
   * Exact helicity conservation `[diracSpin p, diracHam p m] = 0` across arbitrary steps;
   * Exact chiral conservation `[diracGamma5, diracHam p 0] = 0` in the massless Weyl limit.
3. **Square-Root-Free Cayley--Dirac Propagator & Exact Zitterbewegung**:
   Even when `E = √(|p|² + m²)` is irrational, `cayleyUnitary τ (diracHam p m)` evaluates to the
   exact rational operator `((1 - τ² E²)/(1 + τ² E²)) I₄ - (2τ / (1 + τ² E²)) J H_Dirac`,
   yielding exact particle--antiparticle Zitterbewegung creation probabilities.
4. **Rational `50:50` Mach--Zehnder `2π / 4π` Spin Interferometer (`mzInterferometer`)**:
   Using the `√2`-free rational splitter `⟨1/2, ±1/2⟩`, one `2π` Larmor rotation restores the 3D
   Bloch vector yet causes **100% destructive cancellation** in the bright port, while two `4π`
   rotations restore the exact state, matching `Torus.MobiusSpin`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Physics

open Torus Valuation Valuation.RatComplex Horizon Clifford

/-! ### 1. `4D` Bispinors and `2 × 2` Block Matrix Calculus on `CMat 4` -/

/-- Zero 2-spinor `(0, 0) ∈ CVec 2`. -/
def zeroVec2 : CVec 2 := fun _ => 0

/-- Scalar multiplication `z • u` on `CVec 2` by `z : RatComplex`. -/
def smulVec2 (z : RatComplex) (u : CVec 2) : CVec 2 :=
  fun i => z * u i

@[simp]
theorem zeroVec2_apply (i : Fin 2) : zeroVec2 i = 0 := rfl

@[simp]
theorem smulVec2_apply (z : RatComplex) (u : CVec 2) (i : Fin 2) :
    smulVec2 z u i = z * u i := rfl

@[simp]
theorem vecNormSq_zeroVec2 : vecNormSq zeroVec2 = 0 := by
  rw [vecNormSq_two]
  simp

theorem vecNormSq_smulVec2 (z : RatComplex) (u : CVec 2) :
    vecNormSq (smulVec2 z u) = z.normSq * vecNormSq u := by
  rw [vecNormSq_two, vecNormSq_two]
  simp only [smulVec2_apply, normSq_mul]
  ring

/-- Exhaustive 4-way case analysis on `Fin 4`. -/
@[elab_as_elim]
theorem fin4_cases {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (i : Fin 4) : P i := by
  rcases i with ⟨_ | _ | _ | _ | n, hi⟩
  · have heq : (⟨0, hi⟩ : Fin 4) = 0 := Fin.ext rfl; rwa [heq]
  · have heq : (⟨1, hi⟩ : Fin 4) = 1 := Fin.ext rfl; rwa [heq]
  · have heq : (⟨2, hi⟩ : Fin 4) = 2 := Fin.ext rfl; rwa [heq]
  · have heq : (⟨3, hi⟩ : Fin 4) = 3 := Fin.ext rfl; rwa [heq]
  · omega

theorem finSum_four {R : Type*} [AddCommMonoid R] (f : Fin 4 → R) :
    finSum f = f 0 + f 1 + f 2 + f 3 := by
  change f 0 + (f 1 + (f 2 + (f 3 + 0))) = f 0 + f 1 + f 2 + f 3
  rw [add_zero]
  ac_rfl

theorem cmat4_mul_apply (M N : CMat 4) (i k : Fin 4) :
    (M * N) i k = M i 0 * N 0 k + M i 1 * N 1 k + M i 2 * N 2 k + M i 3 * N 3 k := by
  rw [CMat.mul_apply, finSum_four]

/-- Assemble a 4-component Dirac bispinor `(u, v) ∈ CVec 4` from upper (particle/arm-0)
2-spinor `u` and lower (antiparticle/arm-1) 2-spinor `v`. -/
def bispinor (u v : CVec 2) : CVec 4 :=
  fun i =>
    if i.val = 0 then u 0
    else if i.val = 1 then u 1
    else if i.val = 2 then v 0
    else v 1

@[simp] theorem bispinor_0 (u v : CVec 2) : bispinor u v 0 = u 0 := rfl
@[simp] theorem bispinor_1 (u v : CVec 2) : bispinor u v 1 = u 1 := rfl
@[simp] theorem bispinor_2 (u v : CVec 2) : bispinor u v 2 = v 0 := rfl
@[simp] theorem bispinor_3 (u v : CVec 2) : bispinor u v 3 = v 1 := rfl

theorem cvec4_ext {ψ φ : CVec 4}
    (h0 : ψ 0 = φ 0) (h1 : ψ 1 = φ 1) (h2 : ψ 2 = φ 2) (h3 : ψ 3 = φ 3) : ψ = φ := by
  funext i
  exact fin4_cases h0 h1 h2 h3 i

/-- Squared norm of a Dirac bispinor splits into upper + lower 2-spinor norms:
`‖(u, v)‖² = ‖u‖² + ‖v‖²`. -/
theorem vecNormSq_bispinor (u v : CVec 2) :
    vecNormSq (bispinor u v) = vecNormSq u + vecNormSq v := by
  unfold vecNormSq
  rw [finSum_four, finSum_two, finSum_two]
  simp only [bispinor_0, bispinor_1, bispinor_2, bispinor_3]
  ring

/-- Helper row selector for `blockMat4`. -/
def blockRow2 (L R : CMat 2) (r : Fin 2) (j : Fin 4) : RatComplex :=
  if j.val = 0 then L r 0
  else if j.val = 1 then L r 1
  else if j.val = 2 then R r 0
  else R r 1

/-- Assemble a `4 × 4` matrix `[[A, B], [C, D]] ∈ CMat 4` from four `2 × 2` blocks. -/
def blockMat4 (A B C D : CMat 2) : CMat 4 :=
  CMat.mk fun i j =>
    if i.val = 0 then blockRow2 A B 0 j
    else if i.val = 1 then blockRow2 A B 1 j
    else if i.val = 2 then blockRow2 C D 0 j
    else blockRow2 C D 1 j

theorem blockMat4_zero : blockMat4 0 0 0 0 = (0 : CMat 4) := by
  apply CMat.ext
  intro i
  refine fin4_cases ?_ ?_ ?_ ?_ i <;>
  · intro j
    refine fin4_cases ?_ ?_ ?_ ?_ j <;> rfl

theorem blockMat4_one : blockMat4 1 0 0 1 = (1 : CMat 4) := by
  apply CMat.ext
  intro i
  refine fin4_cases ?_ ?_ ?_ ?_ i <;>
  · intro j
    refine fin4_cases ?_ ?_ ?_ ?_ j <;> rfl

theorem blockMat4_add (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : CMat 2) :
    blockMat4 A₁ B₁ C₁ D₁ + blockMat4 A₂ B₂ C₂ D₂ =
      blockMat4 (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  apply CMat.ext
  intro i
  refine fin4_cases ?_ ?_ ?_ ?_ i <;>
  · intro j
    refine fin4_cases ?_ ?_ ?_ ?_ j <;> rfl

theorem blockMat4_sub (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : CMat 2) :
    blockMat4 A₁ B₁ C₁ D₁ - blockMat4 A₂ B₂ C₂ D₂ =
      blockMat4 (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  apply CMat.ext
  intro i
  refine fin4_cases ?_ ?_ ?_ ?_ i <;>
  · intro j
    refine fin4_cases ?_ ?_ ?_ ?_ j <;> rfl

theorem blockMat4_smul (z : RatComplex) (A B C D : CMat 2) :
    matSmul z (blockMat4 A B C D) =
      blockMat4 (matSmul z A) (matSmul z B) (matSmul z C) (matSmul z D) := by
  apply CMat.ext
  intro i
  refine fin4_cases ?_ ?_ ?_ ?_ i <;>
  · intro j
    refine fin4_cases ?_ ?_ ?_ ?_ j <;> rfl

/-- Conjugate transpose of a `2 × 2` block matrix swaps off-diagonal blocks and conjugates all. -/
theorem matDag_blockMat4 (A B C D : CMat 2) :
    matDag (blockMat4 A B C D) =
      blockMat4 (matDag A) (matDag C) (matDag B) (matDag D) := by
  apply CMat.ext
  intro i
  refine fin4_cases ?_ ?_ ?_ ?_ i <;>
  · intro j
    refine fin4_cases ?_ ?_ ?_ ?_ j <;> rfl

/-- **Exact `2 × 2` Block Matrix Multiplication on `CMat 4`**. -/
theorem blockMat4_mul (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : CMat 2) :
    blockMat4 A₁ B₁ C₁ D₁ * blockMat4 A₂ B₂ C₂ D₂ =
      blockMat4 (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
                (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  apply CMat.ext
  intro i
  refine fin4_cases ?_ ?_ ?_ ?_ i <;>
  · intro k
    refine fin4_cases ?_ ?_ ?_ ?_ k <;>
    · rw [cmat4_mul_apply]
      unfold blockMat4 blockRow2
      dsimp
      rw [finSum_two, finSum_two]
      ring

/-- Action of `blockMat4 A B C D` on `bispinor u v`. -/
theorem matVec_blockMat4 (A B C D : CMat 2) (u v : CVec 2) :
    matVec (blockMat4 A B C D) (bispinor u v) =
      bispinor (fun i => matVec A u i + matVec B v i)
               (fun i => matVec C u i + matVec D v i) := by
  apply cvec4_ext <;>
  · unfold matVec
    rw [finSum_four]
    unfold blockMat4 blockRow2 bispinor
    dsimp
    rw [finSum_two, finSum_two]
    ring

/-! ### 2. `i`-Free 3D Dirac Operator, Einstein Dispersion, & Relativistic Noether Laws -/

/-- General scalar associative & distributive helpers on `CMat n`. -/
theorem matSmul_smul {n : ℕ} (z₁ z₂ : RatComplex) (M : CMat n) :
    matSmul z₁ (matSmul z₂ M) = matSmul (z₁ * z₂) M :=
  CMat.ext fun i j => (mul_assoc z₁ z₂ (M i j)).symm

theorem matSmul_add_left {n : ℕ} (z₁ z₂ : RatComplex) (M : CMat n) :
    matSmul (z₁ + z₂) M = matSmul z₁ M + matSmul z₂ M :=
  CMat.ext fun i j => add_mul z₁ z₂ (M i j)

/-- Dirac rest-mass parity matrix `β = diag(I₂, -I₂) ∈ CMat 4`. -/
def diracBeta : CMat 4 :=
  blockMat4 1 0 0 (-1)

/-- `i`-free Dirac velocity operator `α · p = [[0, σ · p], [σ · p, 0]] ∈ CMat 4`. -/
def diracAlpha (p : RatVec3) : CMat 4 :=
  blockMat4 0 (zeemanHam p) (zeemanHam p) 0

/-- **`i`-Free 3D Relativistic Dirac Hamiltonian `H_Dirac(p, m) = α · p + m β ∈ CMat 4`**
for arbitrary rational 3-momentum `p = (p_x, p_y, p_z) ∈ ℚ³` and rest mass `m ∈ ℚ`. -/
def diracHam (p : RatVec3) (m : ℚ) : CMat 4 :=
  blockMat4 (matSmul (ofRat m) 1) (zeemanHam p) (zeemanHam p) (matSmul (ofRat (-m)) 1)

/-- 4-component relativistic spin projection `Σ · p = diag(σ · p, σ · p) ∈ CMat 4`. -/
def diracSpin (p : RatVec3) : CMat 4 :=
  blockMat4 (zeemanHam p) 0 0 (zeemanHam p)

/-- Dirac chirality operator `γ⁵ = [[0, I₂], [I₂, 0]] ∈ CMat 4`. -/
def diracGamma5 : CMat 4 :=
  blockMat4 0 1 1 0

/-- Relativistic squared energy `E(p, m)² = p_x² + p_y² + p_z² + m² ∈ ℚ` (no square roots!). -/
def diracEnergySq (p : RatVec3) (m : ℚ) : ℚ :=
  normSq3 p + m ^ 2

theorem diracEnergySq_nonneg (p : RatVec3) (m : ℚ) : 0 ≤ diracEnergySq p m := by
  unfold diracEnergySq normSq3
  positivity

theorem diracHam_decomp (p : RatVec3) (m : ℚ) :
    diracHam p m = diracAlpha p + matSmul (ofRat m) diracBeta := by
  unfold diracHam diracAlpha diracBeta
  rw [blockMat4_smul, blockMat4_add]
  congr 1
  · rw [zero_add]
  · simp only [matSmul_zero, add_zero]
  · simp only [matSmul_zero, add_zero]
  · rw [zero_add]
    apply CMat.ext
    intro i j
    by_cases hij : i = j
    · subst hij; ext <;> simp [matSmul_apply, ofRat]
    · ext <;> simp [matSmul_apply, ofRat, hij]
where
  matSmul_zero (z : RatComplex) : matSmul z (0 : CMat 2) = 0 :=
    CMat.ext fun _ _ => mul_zero z

/-- `diracHam p m` is strictly Hermitian (`H_Dirac† = H_Dirac`) for all `p ∈ ℚ³`, `m ∈ ℚ`. -/
theorem isHermitian_diracHam (p : RatVec3) (m : ℚ) : IsHermitian (diracHam p m) := by
  unfold IsHermitian diracHam
  rw [matDag_blockMat4, isHermitian_zeemanHam p]
  congr 1
  · rw [matDag_smul, conj_ofRat, matDag_one]
  · rw [matDag_smul, conj_ofRat, matDag_one]

theorem isHermitian_diracSpin (p : RatVec3) : IsHermitian (diracSpin p) := by
  unfold IsHermitian diracSpin
  rw [matDag_blockMat4, isHermitian_zeemanHam p, matDag_zero]

/-- Clifford anticommutation between Dirac velocity `α · p` and mass parity `β`:
`β² = I₄` and `(α · p) β + β (α · p) = 0`. -/
theorem diracAlpha_anticomm_beta (p : RatVec3) :
    diracBeta * diracBeta = 1 ∧
    diracAlpha p * diracBeta + diracBeta * diracAlpha p = 0 := by
  constructor
  · unfold diracBeta
    rw [blockMat4_mul]
    simp only [mul_one, mul_zero, add_zero, zero_add, mul_neg, neg_neg]
    exact blockMat4_one
  · unfold diracAlpha diracBeta
    rw [blockMat4_mul, blockMat4_mul, blockMat4_add]
    simp only [zero_mul, mul_zero, add_zero, zero_add, neg_mul, mul_neg, mul_one, one_mul,
      add_neg_cancel, neg_add_cancel]
    exact blockMat4_zero

/-- **Einstein Relativistic Energy--Momentum Dispersion Identity**:
`H_Dirac(p, m)² = (|p|² + m²) • I₄` holds as an exact `4 × 4` rational matrix identity
without extracting any irrational square root `√(|p|² + m²)`! -/
theorem diracHam_sq (p : RatVec3) (m : ℚ) :
    diracHam p m * diracHam p m =
      matSmul (ofRat (diracEnergySq p m)) (1 : CMat 4) := by
  unfold diracHam diracEnergySq
  rw [blockMat4_mul, zeemanHam_sq p]
  have hm_sq : matSmul (ofRat m) (1 : CMat 2) * matSmul (ofRat m) 1 =
      matSmul (ofRat (m ^ 2)) 1 := by
    rw [matSmul_mul_left, mul_matSmul_right, mul_one, matSmul_smul, ← ofRat_mul, sq]
  have hnm_sq : matSmul (ofRat (-m)) (1 : CMat 2) * matSmul (ofRat (-m)) 1 =
      matSmul (ofRat (m ^ 2)) 1 := by
    rw [matSmul_mul_left, mul_matSmul_right, mul_one, matSmul_smul, ← ofRat_mul]
    congr 2; ring
  have hoff : matSmul (ofRat m) (1 : CMat 2) * zeemanHam p +
      zeemanHam p * matSmul (ofRat (-m)) 1 = 0 := by
    rw [matSmul_mul_left, mul_matSmul_right, one_mul, mul_one,
        ofRat_neg, matSmul_neg_left, add_neg_cancel]
  have hoff' : zeemanHam p * matSmul (ofRat m) 1 +
      matSmul (ofRat (-m)) (1 : CMat 2) * zeemanHam p = 0 := by
    rw [mul_matSmul_right, matSmul_mul_left, mul_one, one_mul,
        ofRat_neg, matSmul_neg_left, add_neg_cancel]
  have hdiag : matSmul (ofRat (m ^ 2)) (1 : CMat 2) + matSmul (ofRat (normSq3 p)) 1 =
      matSmul (ofRat (normSq3 p + m ^ 2)) 1 := by
    rw [← matSmul_add_left, ← ofRat_add, add_comm (m ^ 2)]
  have hdiag' : matSmul (ofRat (normSq3 p)) (1 : CMat 2) + matSmul (ofRat (m ^ 2)) 1 =
      matSmul (ofRat (normSq3 p + m ^ 2)) 1 := by
    rw [← matSmul_add_left, ← ofRat_add]
  rw [hm_sq, hnm_sq, hoff, hoff', hdiag, hdiag', ← blockMat4_one, blockMat4_smul]
  have hz0 : matSmul (ofRat (normSq3 p + m ^ 2)) (0 : CMat 2) = 0 :=
    CMat.ext fun _ _ => mul_zero _
  rw [hz0]

/-- **Exact Helicity Commutation (`[Σ · p, H_Dirac(p, m)] = 0`)**:
For every momentum `p ∈ ℚ³` and mass `m ∈ ℚ`, spin projection along momentum commutes
identically with the Dirac Hamiltonian! -/
theorem diracSpin_comm_diracHam (p : RatVec3) (m : ℚ) :
    diracSpin p * diracHam p m = diracHam p m * diracSpin p := by
  unfold diracSpin diracHam
  rw [blockMat4_mul, blockMat4_mul]
  simp only [zero_mul, mul_zero, add_zero, zero_add,
    mul_matSmul_right, matSmul_mul_left, mul_one, one_mul]

/-- **Exact Massless Chiral Commutation (`[γ⁵, H_Dirac(p, 0)] = 0`)**:
In the massless Weyl limit `m = 0`, chirality `γ⁵` commutes identically with `H_Dirac`! -/
theorem diracGamma5_comm_massless (p : RatVec3) :
    diracGamma5 * diracHam p 0 = diracHam p 0 * diracGamma5 := by
  have hm0 : matSmul (ofRat 0) (1 : CMat 2) = 0 := by
    rw [ofRat_zero, matSmul_zero_left]
  have hnm0 : matSmul (ofRat (-0)) (1 : CMat 2) = 0 := by
    rw [neg_zero, ofRat_zero, matSmul_zero_left]
  unfold diracGamma5 diracHam
  rw [hm0, hnm0, blockMat4_mul, blockMat4_mul]
  simp only [zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add]

/-- **Relativistic Helicity Noether Theorem**:
Evolving any Dirac bispinor `ψ : CVec 4` under `diracHam p m` for `k : ℕ` discrete steps
conserves total probability `vecNormSq`, relativistic energy, and helicity `expectRat (diracSpin p)`
with **zero numerical drift**! -/
theorem dirac_helicity_and_norm_conserved (τ : ℚ) (p : RatVec3) (m : ℚ) (k : ℕ) (ψ : CVec 4) :
    let ψ_k := evolveUnitary τ (diracHam p m) k ψ
    vecNormSq ψ_k = vecNormSq ψ ∧
    expectRat (diracHam p m) ψ_k = expectRat (diracHam p m) ψ ∧
    expectRat (diracSpin p) ψ_k = expectRat (diracSpin p) ψ := by
  intro ψ_k
  have hH := isHermitian_diracHam p m
  exact ⟨vecNormSq_evolveUnitary τ hH k ψ,
         energy_evolveUnitary_conserved τ hH k ψ,
         expectRat_evolveUnitary_conserved τ hH (diracSpin_comm_diracHam p m) k ψ⟩

/-! ### 3. Square-Root-Free Cayley--Dirac Propagator & Exact Zitterbewegung -/

/-- **General Operator Cayley--Euler Formula for Involution Hamiltonians (`H² = E² I`)**:
Whenever `H† = H` and `H * H = E2 • 1` with `0 ≤ E2`, `cayleyUnitary τ H` reduces strictly
to a linear polynomial in `H` with pure rational coefficients:
`U(τ, H) = ((1 - τ² E²)/(1 + τ² E²)) • 1 - ((2τ / (1 + τ² E²)) * J) • H`! -/
theorem cayleyUnitary_of_involution_sq {n : ℕ} (τ : ℚ) {H : CMat n} {E2 : ℚ}
    (hH : IsHermitian H) (hE2 : 0 ≤ E2) (hsq : H * H = matSmul (ofRat E2) 1) :
    let d := 1 + τ ^ 2 * E2
    cayleyUnitary τ H =
      matSmul (ofRat ((1 - τ ^ 2 * E2) / d)) 1 -
        matSmul (ofRat (2 * τ / d) * sympUnit) H := by
  intro d
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hd0 : d ≠ 0 := ne_of_gt hd_pos
  let A := skewGen τ H
  have hskew : IsSkewHermitian A := isSkewHermitian_skewGen τ hH
  have hA_sq : A * A = matSmul (ofRat (-(τ ^ 2 * E2))) 1 := by
    dsimp only [A, skewGen]
    rw [matSmul_mul_left, mul_matSmul_right, hsq, matSmul_smul, matSmul_smul]
    congr 1
    ext <;> (simp only [ofRat, sympUnit, mul_re, mul_im]; ring)
  have hprod : (1 - A) * (1 + A) = matSmul (ofRat d) 1 := by
    have hexp : (1 - A) * (1 + A) = 1 - A * A := by
      rw [sub_mul, one_mul, mul_add, mul_one]
      apply CMat.ext; intro i j; simp only [CMat.sub_apply, CMat.add_apply]; ring
    rw [hexp, hA_sq]
    apply CMat.ext
    intro i j
    simp only [CMat.sub_apply, matSmul_apply]
    by_cases hij : i = j
    · subst hij
      rw [CMat.one_apply]
      simp only [↓reduceIte]
      ext <;> (dsimp only [d, ofRat]; simp)
    · rw [CMat.one_apply]
      simp only [hij, ↓reduceIte]
      ext <;> simp
  have hL : matSmul (ofRat (1 / d)) (1 - A) * (1 + A) = 1 := by
    rw [matSmul_mul_left, hprod, matSmul_smul, ← ofRat_mul,
        one_div_mul_cancel hd0, ofRat_one, matSmul_one_left]
  have hR : (1 + A) * schurInv (1 + A) = 1 := (schurInv_one_add_skew hskew).1
  have hinv : schurInv (1 + A) = matSmul (ofRat (1 / d)) (1 - A) :=
    (cmat_inv_unique hL hR).symm
  have hsq_sub : (1 - A) * (1 - A) = (1 + A * A) - (A + A) := by
    rw [sub_mul, one_mul, mul_sub, mul_one]
    apply CMat.ext; intro i j; simp only [CMat.sub_apply, CMat.add_apply]; ring
  change (1 - A) * schurInv (1 + A) = _
  rw [hinv, mul_matSmul_right, hsq_sub, hA_sq]
  apply CMat.ext
  intro i j
  simp only [matSmul_apply, CMat.sub_apply, CMat.add_apply]
  by_cases hij : i = j
  · subst hij
    rw [CMat.one_apply]
    simp only [↓reduceIte]
    ext <;>
      (dsimp only [A, skewGen, matSmul_apply, ofRat, sympUnit]
       simp only [one_re, one_im, add_re, add_im, sub_re, sub_im, mul_re, mul_im]
       field_simp [hd0]
       ring)
  · rw [CMat.one_apply]
    simp only [hij, ↓reduceIte]
    ext <;>
      (dsimp only [A, skewGen, matSmul_apply, ofRat, sympUnit]
       simp only [zero_re, zero_im, add_re, add_im, sub_re, sub_im, mul_re, mul_im]
       field_simp [hd0]
       ring)

/-- **Closed-Form Rational 3D Dirac Propagator (`cayleyUnitary_diracHam_euler`)**:
Eliminates `schurInv` completely in favor of a pure rational polynomial in `(τ, p, m)`! -/
theorem cayleyUnitary_diracHam_euler (τ : ℚ) (p : RatVec3) (m : ℚ) :
    let E2 := diracEnergySq p m
    let d := 1 + τ ^ 2 * E2
    cayleyUnitary τ (diracHam p m) =
      matSmul (ofRat ((1 - τ ^ 2 * E2) / d)) 1 -
        matSmul (ofRat (2 * τ / d) * sympUnit) (diracHam p m) :=
  cayleyUnitary_of_involution_sq τ (isHermitian_diracHam p m)
    (diracEnergySq_nonneg p m) (diracHam_sq p m)

theorem vecNormSq_zeemanHam (p : RatVec3) (u : CVec 2) :
    vecNormSq (matVec (zeemanHam p) u) = normSq3 p * vecNormSq u := by
  rw [vecNormSq_two, vecNormSq_two, (matVec_two _ _).1, (matVec_two _ _).2]
  unfold RatComplex.normSq zeemanHam normSq3
  simp only [mat2_00, mat2_01, mat2_10, mat2_11, add_re, add_im, mul_re, mul_im]
  ring

/-- **Exact Rational Zitterbewegung (Particle--Antiparticle Mixing Theorem)**:
Starting from a pure upper-component state `bispinor u zeroVec2` (zero initial antiparticle
amplitude), one Cayley--Dirac step produces `bispinor u₁ v₁` where:
1. The lower (antiparticle) probability equals the exact rational fraction
   `vecNormSq v₁ = (4 τ² |p|² / (1 + τ² E²)²) * vecNormSq u` (strictly `> 0` whenever
   `τ ≠ 0`, `|p|² > 0`, and `‖u‖² > 0`);
2. Total upper + lower probability `vecNormSq u₁ + vecNormSq v₁ = vecNormSq u` is conserved! -/
theorem dirac_zitterbewegung_exact (τ : ℚ) (p : RatVec3) (m : ℚ) (u : CVec 2) :
    let E2 := diracEnergySq p m
    let d := 1 + τ ^ 2 * E2
    let cRe := (1 - τ ^ 2 * E2) / d
    let cIm := 2 * τ / d
    let u₁ : CVec 2 := smulVec2 ⟨cRe, -(cIm * m)⟩ u
    let v₁ : CVec 2 := smulVec2 (-(ofRat cIm * sympUnit)) (matVec (zeemanHam p) u)
    matVec (cayleyUnitary τ (diracHam p m)) (bispinor u zeroVec2) = bispinor u₁ v₁ ∧
    vecNormSq v₁ = ((4 * τ ^ 2 * normSq3 p) / (d ^ 2)) * vecNormSq u ∧
    vecNormSq u₁ + vecNormSq v₁ = vecNormSq u := by
  intro E2 d cRe cIm u₁ v₁
  have hd_pos : 0 < d := by dsimp only [d, E2]; have := diracEnergySq_nonneg p m; positivity
  have hd0 : d ≠ 0 := ne_of_gt hd_pos
  have hevol : matVec (cayleyUnitary τ (diracHam p m)) (bispinor u zeroVec2) =
      bispinor u₁ v₁ := by
    rw [cayleyUnitary_diracHam_euler]
    have hblock :
        matSmul (ofRat cRe) (1 : CMat 4) -
            matSmul (ofRat cIm * sympUnit) (diracHam p m) =
          blockMat4 (matSmul ⟨cRe, -(cIm * m)⟩ 1)
                    (matSmul (-(ofRat cIm * sympUnit)) (zeemanHam p))
                    (matSmul (-(ofRat cIm * sympUnit)) (zeemanHam p))
                    (matSmul ⟨cRe, cIm * m⟩ 1) := by
      rw [← blockMat4_one]
      unfold diracHam
      rw [blockMat4_smul, blockMat4_smul, blockMat4_sub]
      congr 1
      · apply CMat.ext; intro i j
        simp only [CMat.sub_apply, matSmul_apply, CMat.one_apply]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; ext <;> (simp [ofRat, sympUnit])
        · simp only [hij, ↓reduceIte]; ext <;> simp
      · apply CMat.ext; intro i j
        simp only [CMat.sub_apply, matSmul_apply, CMat.zero_apply, mul_zero, zero_sub, neg_mul]
      · apply CMat.ext; intro i j
        simp only [CMat.sub_apply, matSmul_apply, CMat.zero_apply, mul_zero, zero_sub, neg_mul]
      · apply CMat.ext; intro i j
        simp only [CMat.sub_apply, matSmul_apply, CMat.one_apply]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; ext <;> (simp [ofRat, sympUnit])
        · simp only [hij, ↓reduceIte]; ext <;> simp
    change matVec (matSmul (ofRat cRe) (1 : CMat 4) -
      matSmul (ofRat cIm * sympUnit) (diracHam p m)) (bispinor u zeroVec2) = bispinor u₁ v₁
    rw [hblock, matVec_blockMat4]
    apply cvec4_ext <;>
    · simp only [bispinor_0, bispinor_1, bispinor_2, bispinor_3, u₁, v₁, smulVec2_apply]
      unfold matVec
      rw [finSum_two, finSum_two]
      try rw [finSum_two]
      simp only [zeroVec2_apply, mul_zero, add_zero, matSmul_apply,
        CMat.one_apply, (show ¬((0 : Fin 2) = 1) by decide),
        (show ¬((1 : Fin 2) = 0) by decide), ↓reduceIte, mul_one]
      ring
  have hv₁_norm : vecNormSq v₁ = ((4 * τ ^ 2 * normSq3 p) / (d ^ 2)) * vecNormSq u := by
    dsimp only [v₁]
    rw [vecNormSq_smulVec2, vecNormSq_zeemanHam, normSq_neg, normSq_mul, normSq_sympUnit, mul_one]
    have hcIm : (ofRat cIm).normSq = (4 * τ ^ 2) / (d ^ 2) := by
      unfold RatComplex.normSq ofRat
      dsimp only [cIm]
      field_simp [hd0]
      ring
    rw [hcIm]
    ring
  refine ⟨hevol, hv₁_norm, ?_⟩
  rw [← vecNormSq_bispinor u₁ v₁, ← hevol,
      (isUnitary_cayleyUnitary τ (isHermitian_diracHam p m)).vecNormSq_matVec,
      vecNormSq_bispinor, vecNormSq_zeroVec2, add_zero]

/-! ### 4. Rational `50:50` Mach--Zehnder `2π / 4π` Spin Interferometer & `MobiusSpin` -/

/-- `√2`-free Gaussian-rational `50:50` splitter amplitude `α = ⟨1/2, 1/2⟩` (`|α|² = 1/2`). -/
def bsPlus : RatComplex := ⟨1 / 2, 1 / 2⟩

/-- Conjugate `50:50` splitter amplitude `β = ⟨1/2, -1/2⟩ = α†` (`|β|² = 1/2`). -/
def bsMinus : RatComplex := ⟨1 / 2, -(1 / 2)⟩

/-- **Exact Rational `50:50` Mach--Zehnder Beam Splitter `mzSplitter ∈ CMat 4`**:
Splits `bispinor ψ 0` into two equal-probability spinor arms without `1 / √2`! -/
def mzSplitter : CMat 4 :=
  blockMat4 (matSmul bsPlus 1) (matSmul bsMinus 1) (matSmul bsMinus 1) (matSmul bsPlus 1)

/-- Diagonal spectrum of the magnetic phase-shift arm (`0` on Arm 0, `±1` Pauli `σ_z` on Arm 1). -/
def mzPhaseSpec (i : Fin 4) : ℚ :=
  if i.val = 2 then 1 else if i.val = 3 then -1 else 0

/-- Magnetic Larmor Hamiltonian `mzPhaseHam = diag(0, σ_z) ∈ CMat 4` acting solely on Arm 1. -/
def mzPhaseHam : CMat 4 :=
  diagReal mzPhaseSpec

theorem diagReal_offDiag {n : ℕ} (d : Fin n → ℚ) {i j : Fin n} (h : i ≠ j) :
    diagReal d i j = 0 := by
  rw [diagReal_apply]
  simp only [h, ↓reduceIte]

theorem mzPhaseHam_eq_block : mzPhaseHam = blockMat4 0 0 0 pauliZ := by
  unfold mzPhaseHam
  apply CMat.ext
  intro i
  refine fin4_cases ?_ ?_ ?_ ?_ i <;>
  · intro j
    refine fin4_cases ?_ ?_ ?_ ?_ j <;>
    first
    | (rw [diagReal_diag]
       ext <;> norm_num [mzPhaseSpec, blockMat4, blockRow2, pauliZ, mat2, ofRat])
    | (rw [diagReal_offDiag _ (by decide)]; rfl)

/-- `mzSplitter` is strictly two-sided unitary (`IsUnitary mzSplitter`) over `ℚ`! -/
theorem isUnitary_mzSplitter : IsUnitary mzSplitter := by
  have hconj_p : bsPlus.conj = bsMinus := by ext <;> simp [bsPlus, bsMinus, conj]
  have hconj_m : bsMinus.conj = bsPlus := by ext <;> (simp [bsPlus, bsMinus, conj])
  have hp_m : bsPlus * bsMinus = ⟨1 / 2, 0⟩ := by ext <;> norm_num [bsPlus, bsMinus]
  have hm_p : bsMinus * bsPlus = ⟨1 / 2, 0⟩ := by ext <;> norm_num [bsPlus, bsMinus]
  have hp_p : bsPlus * bsPlus = ⟨0, 1 / 2⟩ := by ext <;> norm_num [bsPlus]
  have hm_m : bsMinus * bsMinus = ⟨0, -(1 / 2)⟩ := by ext <;> norm_num [bsMinus]
  have hdag : matDag mzSplitter =
      blockMat4 (matSmul bsMinus 1) (matSmul bsPlus 1) (matSmul bsPlus 1) (matSmul bsMinus 1) := by
    unfold mzSplitter
    rw [matDag_blockMat4, matDag_smul, matDag_smul, matDag_one, hconj_p, hconj_m]
  have hdiag1 : matSmul bsMinus (1 : CMat 2) * matSmul bsPlus 1 +
      matSmul bsPlus 1 * matSmul bsMinus 1 = 1 := by
    rw [matSmul_mul_left, mul_matSmul_right, mul_one, matSmul_smul,
        matSmul_mul_left, mul_matSmul_right, mul_one, matSmul_smul,
        hm_p, hp_m, ← matSmul_add_left]
    have h1 : (⟨1 / 2, 0⟩ : RatComplex) + ⟨1 / 2, 0⟩ = 1 := by ext <;> norm_num
    rw [h1, matSmul_one_left]
  have hdiag2 : matSmul bsPlus (1 : CMat 2) * matSmul bsMinus 1 +
      matSmul bsMinus 1 * matSmul bsPlus 1 = 1 := by
    rw [add_comm]
    exact hdiag1
  have hoff1 : matSmul bsMinus (1 : CMat 2) * matSmul bsMinus 1 +
      matSmul bsPlus 1 * matSmul bsPlus 1 = 0 := by
    rw [matSmul_mul_left, mul_matSmul_right, mul_one, matSmul_smul,
        matSmul_mul_left, mul_matSmul_right, mul_one, matSmul_smul,
        hm_m, hp_p, ← matSmul_add_left]
    have h0 : (⟨0, -(1 / 2)⟩ : RatComplex) + ⟨0, 1 / 2⟩ = 0 := by ext <;> norm_num
    rw [h0, matSmul_zero_left]
  have hoff2 : matSmul bsPlus (1 : CMat 2) * matSmul bsPlus 1 +
      matSmul bsMinus 1 * matSmul bsMinus 1 = 0 := by
    rw [add_comm]
    exact hoff1
  unfold IsUnitary
  rw [hdag]
  unfold mzSplitter
  rw [blockMat4_mul, blockMat4_mul, hdiag1, hdiag2, hoff1, hoff2, blockMat4_one]
  exact ⟨rfl, rfl⟩

/-- **Exact `50:50` Rational Beam Split**:
Injecting `bispinor ψ zeroVec2` into `mzSplitter` produces equal `1/2` Born norms in both arms! -/
theorem mzSplitter_equal_born_split (ψ : CVec 2) :
    let u₀ := smulVec2 bsPlus ψ
    let v₀ := smulVec2 bsMinus ψ
    matVec mzSplitter (bispinor ψ zeroVec2) = bispinor u₀ v₀ ∧
    vecNormSq u₀ = (1 / 2) * vecNormSq ψ ∧
    vecNormSq v₀ = (1 / 2) * vecNormSq ψ := by
  intro u₀ v₀
  have hact : matVec mzSplitter (bispinor ψ zeroVec2) = bispinor u₀ v₀ := by
    unfold mzSplitter
    rw [matVec_blockMat4]
    apply cvec4_ext <;>
    · simp only [bispinor_0, bispinor_1, bispinor_2, bispinor_3, u₀, v₀, smulVec2_apply]
      unfold matVec
      rw [finSum_two, finSum_two]
      simp only [zeroVec2_apply, mul_zero, add_zero, matSmul_apply, CMat.one_apply,
        (show ¬((0 : Fin 2) = 1) by decide), (show ¬((1 : Fin 2) = 0) by decide),
        ↓reduceIte, mul_one]
      ring
  have hnp : bsPlus.normSq = 1 / 2 := by norm_num [RatComplex.normSq, bsPlus]
  have hnm : bsMinus.normSq = 1 / 2 := by norm_num [RatComplex.normSq, bsMinus]
  exact ⟨hact,
    by dsimp only [u₀]; rw [vecNormSq_smulVec2, hnp],
    by dsimp only [v₀]; rw [vecNormSq_smulVec2, hnm]⟩

theorem evolveUnitary_diagReal_apply {n : ℕ} (τ : ℚ) (d : Fin n → ℚ) (k : ℕ)
    (φ : CVec n) (i : Fin n) :
    evolveUnitary τ (diagReal d) k φ i = (rotorComplex (-(τ * d i))) ^ k * φ i := by
  rw [evolveUnitary_eq]
  have hstep : ∀ (m : ℕ) (χ : CVec n),
      evolveSteps (cayleyUnitary τ (diagReal d)) m χ i =
        (rotorComplex (-(τ * d i))) ^ m * χ i := by
    intro m
    induction m with
    | zero => intro χ; simp
    | succ s ih =>
      intro χ
      rw [evolveSteps_succ, ih, cayleyUnitary_diagReal, matVec_diagComplex,
          pow_succ, mul_assoc]
  exact hstep k φ

/-- One `2π` Larmor circuit corresponds to `2` Cayley steps at `τ = 1` (each step rotates the
3D Bloch vector by `180° = π`). After `c` full `2π`-circuits (`2 * c` steps), Arm 0 is
unchanged while Arm 1 acquires the exact fermionic sign factor `(-1)^c`! -/
theorem mzPhaseHam_full_circuits (c : ℕ) (u v : CVec 2) :
    evolveUnitary 1 mzPhaseHam (2 * c) (bispinor u v) =
      bispinor u (smulVec2 ((-1 : RatComplex) ^ c) v) := by
  have hrm1_sq : (rotorComplex (-1)) ^ 2 = -1 := by
    rw [rotorComplex_neg, rotorComplex_one, conj_sympUnit, neg_sq, sympUnit_sq]
  have hr1_sq : (rotorComplex 1) ^ 2 = -1 := by
    rw [rotorComplex_one, sympUnit_sq]
  unfold mzPhaseHam
  apply cvec4_ext
  · rw [evolveUnitary_diagReal_apply]
    change (rotorComplex (-(1 * 0))) ^ (2 * c) * u 0 = u 0
    simp
  · rw [evolveUnitary_diagReal_apply]
    change (rotorComplex (-(1 * 0))) ^ (2 * c) * u 1 = u 1
    simp
  · rw [evolveUnitary_diagReal_apply]
    change (rotorComplex (-(1 * 1))) ^ (2 * c) * v 0 = ((-1 : RatComplex) ^ c) * v 0
    rw [mul_one, pow_mul, hrm1_sq]
  · rw [evolveUnitary_diagReal_apply]
    change (rotorComplex (-(1 * (-1)))) ^ (2 * c) * v 1 = ((-1 : RatComplex) ^ c) * v 1
    have h1 : -((1 : ℚ) * (-1)) = 1 := by norm_num
    rw [h1, pow_mul, hr1_sq]

/-- Full Mach--Zehnder spin interferometer output after `c` complete `2π` Larmor rotations:
1. Split input `bispinor ψ 0` via `mzSplitter`;
2. Evolve `2 * c` Larmor steps (`c × 2π` spatial rotation) in Arm 1;
3. Recombine via `matDag mzSplitter`. -/
def mzInterferometer (c : ℕ) (ψ : CVec 2) : CVec 4 :=
  matVec (matDag mzSplitter)
    (evolveUnitary 1 mzPhaseHam (2 * c) (matVec mzSplitter (bispinor ψ zeroVec2)))

/-- Closed-form interferometer recombination for any `c : ℕ` full `2π` circuits. -/
theorem mzInterferometer_general (c : ℕ) (ψ : CVec 2) :
    mzInterferometer c ψ =
      bispinor (smulVec2 (bsMinus * bsPlus + bsPlus * (((-1 : RatComplex) ^ c) * bsMinus)) ψ)
               (smulVec2 (bsPlus * bsPlus + bsMinus * (((-1 : RatComplex) ^ c) * bsMinus)) ψ) := by
  have hconj_p : bsPlus.conj = bsMinus := by ext <;> simp [bsPlus, bsMinus, conj]
  have hconj_m : bsMinus.conj = bsPlus := by ext <;> (simp [bsPlus, bsMinus, conj])
  have hdag : matDag mzSplitter =
      blockMat4 (matSmul bsMinus 1) (matSmul bsPlus 1) (matSmul bsPlus 1) (matSmul bsMinus 1) := by
    unfold mzSplitter
    rw [matDag_blockMat4, matDag_smul, matDag_smul, matDag_one, hconj_p, hconj_m]
  unfold mzInterferometer
  rw [(mzSplitter_equal_born_split ψ).1, mzPhaseHam_full_circuits, hdag, matVec_blockMat4]
  apply cvec4_ext <;>
  · simp only [bispinor_0, bispinor_1, bispinor_2, bispinor_3, smulVec2_apply]
    unfold matVec
    rw [finSum_two, finSum_two]
    simp only [smulVec2_apply, matSmul_apply, CMat.one_apply,
      (show ¬((0 : Fin 2) = 1) by decide), (show ¬((1 : Fin 2) = 0) by decide),
      ↓reduceIte, mul_one, mul_zero]
    ring

/-- **Fermionic `2π` Destructive Cancellation vs.\ `4π` Restoration Theorem**:
For **every** input 2-spinor `ψ : CVec 2`:
1. **`0` rotations (`c = 0`)**: `mzInterferometer 0 ψ = bispinor ψ zeroVec2`;
2. **`1` full `2π` Bloch rotation (`c = 1`)**: Although the 3D spatial Bloch vector in Arm 1 has
   returned identically (`hopfBloch (-v) = hopfBloch v`), the Bright Port (Arm 0) suffers **100%
   destructive interference (`= zeroVec2`)**, diverting all probability to Dark Port `J • ψ`!
3. **`2` full `4π` Bloch rotations (`c = 2`)**: Exact identity restoration `bispinor ψ zeroVec2`! -/
theorem fermionic_2pi_4pi_interferometry (ψ : CVec 2) :
    mzInterferometer 0 ψ = bispinor ψ zeroVec2 ∧
    mzInterferometer 1 ψ = bispinor zeroVec2 (smulVec2 sympUnit ψ) ∧
    mzInterferometer 2 ψ = bispinor ψ zeroVec2 ∧
    hopfBloch (smulVec2 (-1) ψ) = hopfBloch ψ := by
  have hc0 : bsMinus * bsPlus + bsPlus * (((-1 : RatComplex) ^ 0) * bsMinus) = 1 := by
    ext <;> norm_num [bsPlus, bsMinus]
  have hd0 : bsPlus * bsPlus + bsMinus * (((-1 : RatComplex) ^ 0) * bsMinus) = 0 := by
    ext <;> norm_num [bsPlus, bsMinus]
  have hc1 : bsMinus * bsPlus + bsPlus * (((-1 : RatComplex) ^ 1) * bsMinus) = 0 := by
    ext <;> norm_num [bsPlus, bsMinus]
  have hd1 : bsPlus * bsPlus + bsMinus * (((-1 : RatComplex) ^ 1) * bsMinus) = sympUnit := by
    ext <;> norm_num [bsPlus, bsMinus, sympUnit]
  have hc2 : bsMinus * bsPlus + bsPlus * (((-1 : RatComplex) ^ 2) * bsMinus) = 1 := by
    ext <;> norm_num [bsPlus, bsMinus]
  have hd2 : bsPlus * bsPlus + bsMinus * (((-1 : RatComplex) ^ 2) * bsMinus) = 0 := by
    ext <;> norm_num [bsPlus, bsMinus]
  have h1_smul : smulVec2 1 ψ = ψ := funext fun i => one_mul (ψ i)
  have h0_smul : smulVec2 0 ψ = zeroVec2 := funext fun i => zero_mul (ψ i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mzInterferometer_general, hc0, hd0, h1_smul, h0_smul]
  · rw [mzInterferometer_general, hc1, hd1, h0_smul]
  · rw [mzInterferometer_general, hc2, hd2, h1_smul, h0_smul]
  · have hcomm : smulVec2 (-1) ψ = fun i => ψ i * (-1 : RatComplex) :=
      funext fun i => mul_comm (-1) (ψ i)
    have hn1 : (-1 : RatComplex).normSq = 1 := by rw [normSq_neg, normSq_one]
    rw [hcomm]
    exact hopfBloch_phase_invariant hn1 ψ

/-- Map a discrete Clifford-torus `SpinState B` (`MobiusSpin.lean`) to its spinor sheet sign
`±1 ∈ RatComplex`. -/
def spinSheetFactor {B : ℕ} (s : SpinState B) : RatComplex :=
  if s.sheet then -1 else 1

/-- **Topological Bridge to `MobiusSpin` (`OddCircle B` Horizon Holonomy)**:
At **every** finite budget `B : ℕ`, traversing one horizon circuit (`2B + 1` steps) flips
`spinSheetFactor` to `-1` (governing the `c = 1` destructive `mzInterferometer 1` phase), while
two horizon circuits (`2 * (2B + 1)` steps) restore `+1` (governing `mzInterferometer 2`)! -/
theorem mobius_spin_interferometer_bridge (B : ℕ) (ψ : CVec 2) :
    spinSheetFactor (spinIter (2 * B + 1) (SpinState.origin B false)) = (-1 : RatComplex) ^ 1 ∧
    spinSheetFactor (spinIter (2 * (2 * B + 1)) (SpinState.origin B false)) =
      (-1 : RatComplex) ^ 2 ∧
    evolveUnitary 1 mzPhaseHam (2 * 1) (bispinor ψ ψ) =
      bispinor ψ (smulVec2
        (spinSheetFactor (spinIter (2 * B + 1) (SpinState.origin B false))) ψ) ∧
    evolveUnitary 1 mzPhaseHam (2 * 2) (bispinor ψ ψ) =
      bispinor ψ (smulVec2
        (spinSheetFactor (spinIter (2 * (2 * B + 1)) (SpinState.origin B false))) ψ) := by
  have h1 : spinSheetFactor (spinIter (2 * B + 1) (SpinState.origin B false)) = -1 := by
    rw [spinIter_one_circuit]
    rfl
  have h2 : spinSheetFactor (spinIter (2 * (2 * B + 1)) (SpinState.origin B false)) = 1 := by
    rw [spinIter_two_circuits]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, pow_one]
  · rw [h2]; norm_num
  · rw [mzPhaseHam_full_circuits 1, h1, pow_one]
  · rw [mzPhaseHam_full_circuits 2, h2]
    have hsq : (-1 : RatComplex) ^ 2 = 1 := by norm_num
    rw [hsq]

end Physics

end ConstructiveContinuum
