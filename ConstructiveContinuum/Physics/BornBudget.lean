/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Core.SharedBudget
public import ConstructiveContinuum.Clifford.GeometricProduct
public import ConstructiveContinuum.Clifford.ExactUnitary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational Born Rule, Hopf--Bloch Fibration, and Exact Rabi Equivariance (`BornBudget`)

File path: `ConstructiveContinuum/Physics/BornBudget.lean`

This file inaugurates the `Physics/` layer by unifying shared-budget wavefront partitions
(`SharedBudget.lean`), `i`-free 3D Pauli--Clifford geometry (`GeometricProduct.lean`), and
arbitrary-step operator Cayley dynamics (`ExactUnitary.lean`) strictly over `ℚ`:
1. **Born Probabilities & Wavefront Budget Partition**:
   * Exact conservation `bornUp ψ + bornDown ψ = vecNormSq ψ` (`= 1` on unit spinors), mirroring
     the exact wavefront budget partition `budgetShareX P + budgetShareW P = 1`;
   * **Clifford Equator Equivalence**: `bornUp ψ = bornDown ψ` (`σ = 1/2` balanced budget sector)
     holds if and only if the state lies on the Bloch equator `S_z(ψ) = 0`.
2. **`i`-Free Pauli Matrices & Rational Hopf Fibration (`hopfBloch : CVec 2 → RatVec3`)**:
   * Exact pure-state sphere identity `normSq3 (hopfBloch ψ) = (vecNormSq ψ) ^ 2`;
   * Global `U(1)` gauge invariance under `CayleyRotor` phase multiplication.
3. **Master `SU(2) → SO(3)` Dynamical Equivariance (`hopfBloch_cayleyUnitary`)**:
   Evolving a spinor under the Zeeman/Rabi Hamiltonian `H(B) = B_x σ₁ + B_y σ₂ + B_z σ₃` via
   `cayleyUnitary τ (zeemanHam B)` rotates its 3D Bloch vector by the exact square-root-free
   `Cl3` rotation `rodriguesCayley (τ • B)` with **zero unitarity or Larmor-energy drift**!
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Physics

open PrimeVec Valuation Valuation.RatComplex Horizon Clifford

/-! ### 1. Explicit `2D` Spinor & `2 × 2` Matrix Helpers (Zero `Fin` Pattern Friction) -/

/-- Construct a 2-component rational spinor `(ψ₀, ψ₁) ∈ CVec 2`. -/
def spin2 (ψ₀ ψ₁ : RatComplex) : CVec 2 :=
  vec2 ψ₀ ψ₁

/-- Construct an explicit `2 × 2` matrix over `RatComplex`. -/
def mat2 (a₀₀ a₀₁ a₁₀ a₁₁ : RatComplex) : CMat 2 :=
  CMat.mk fun i j =>
    if i.val = 0 then
      (if j.val = 0 then a₀₀ else a₀₁)
    else
      (if j.val = 0 then a₁₀ else a₁₁)

@[simp] theorem spin2_zero (ψ₀ ψ₁ : RatComplex) : spin2 ψ₀ ψ₁ 0 = ψ₀ := rfl
@[simp] theorem spin2_one (ψ₀ ψ₁ : RatComplex) : spin2 ψ₀ ψ₁ 1 = ψ₁ := rfl

@[simp] theorem mat2_00 (a b c d : RatComplex) : mat2 a b c d 0 0 = a := rfl
@[simp] theorem mat2_01 (a b c d : RatComplex) : mat2 a b c d 0 1 = b := rfl
@[simp] theorem mat2_10 (a b c d : RatComplex) : mat2 a b c d 1 0 = c := rfl
@[simp] theorem mat2_11 (a b c d : RatComplex) : mat2 a b c d 1 1 = d := rfl

/-- Extensionality for `CVec 2` checking only indices `0` and `1`. -/
theorem cvec2_ext {u v : CVec 2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  funext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · exact h0
  · have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    exact h1

/-- Extensionality for `CMat 2` checking the four entries `(0,0), (0,1), (1,0), (1,1)`. -/
theorem cmat2_ext {A B : CMat 2}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  apply CMat.ext
  intro i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · exact h00
  · have hj0 : j' = 0 := Fin.ext (by omega); subst hj0; exact h01
  · have hi0 : i' = 0 := Fin.ext (by omega); subst hi0; exact h10
  · have hi0 : i' = 0 := Fin.ext (by omega)
    have hj0 : j' = 0 := Fin.ext (by omega)
    subst hi0; subst hj0; exact h11

theorem vecNormSq_two (ψ : CVec 2) :
    vecNormSq ψ = (ψ 0).normSq + (ψ 1).normSq :=
  finSum_two _

theorem vecDot_two (u v : CVec 2) :
    vecDot u v = (u 0).conj * v 0 + (u 1).conj * v 1 :=
  finSum_two _

theorem matVec_two (A : CMat 2) (ψ : CVec 2) :
    matVec A ψ 0 = A 0 0 * ψ 0 + A 0 1 * ψ 1 ∧
    matVec A ψ 1 = A 1 0 * ψ 0 + A 1 1 * ψ 1 :=
  ⟨finSum_two _, finSum_two _⟩

theorem cmat2_mul_apply (A B : CMat 2) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [CMat.mul_apply, finSum_two]

theorem cmat2_one_eq : (1 : CMat 2) = mat2 1 0 0 1 := by
  apply cmat2_ext <;> rfl

/-! ### 2. Wavefront Budget Partition & Rational Born Rule -/

/-- Rational budget share `σ = L(x) / B ∈ [0, 1] ∩ ℚ` of the forward wavefront branch. -/
def budgetShareX (P : PrimeVec.State) : ℚ :=
  (wordLen P.x : ℚ) / (P.budget : ℚ)

/-- Rational budget share `1 - σ = L(w) / B ∈ [0, 1] ∩ ℚ` of the dual wavefront branch. -/
def budgetShareW (P : PrimeVec.State) : ℚ :=
  (wordLen P.w : ℚ) / (P.budget : ℚ)

/-- **Wavefront Budget Probability Conservation**:
For any state `P` with positive budget `B(P) > 0`, `σ_x + σ_w = 1` holds identically in `ℚ`,
and `P` admits Perfect Cancellation on its sector iff `σ_x = 1/2 ∧ σ_w = 1/2`. -/
theorem budgetShare_sum_eq_one {P : PrimeVec.State} (hB : 0 < P.budget) :
    budgetShareX P + budgetShareW P = 1 := by
  have hB0 : (P.budget : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB)
  unfold budgetShareX budgetShareW
  rw [← add_div]
  have hnum : (wordLen P.x : ℚ) + (wordLen P.w : ℚ) = (P.budget : ℚ) := by
    unfold PrimeVec.State.budget
    push_cast
    rfl
  rw [hnum]
  exact div_self hB0

theorem budgetShare_eq_half_of_perfectCancellation {P : PrimeVec.State}
    (hB : 0 < P.budget) (hcanc : P.hasPerfectCancellation) :
    budgetShareX P = 1 / 2 ∧ budgetShareW P = 1 / 2 := by
  have hsec : PrimeVec.State.inSector (wordLen P.x) (wordLen P.w) P := ⟨rfl, rfl⟩
  have hkl : wordLen P.x = wordLen P.w :=
    PrimeVec.State.eq_of_inSector_of_hasPerfectCancellation hsec hcanc
  have hB0 : (P.budget : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB)
  have hbud_eq : (P.budget : ℚ) = 2 * (wordLen P.x : ℚ) := by
    unfold PrimeVec.State.budget
    rw [hkl]
    push_cast
    ring
  have hx0 : (wordLen P.x : ℚ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hbud_eq
    exact hB0 hbud_eq
  unfold budgetShareX budgetShareW
  rw [hkl] at *
  constructor <;> (rw [hbud_eq]; field_simp [hx0])

/-- Predicate for a normalized 2-component quantum spinor (`‖ψ‖² = |ψ₀|² + |ψ₁|² = 1`). -/
def IsUnitSpinor (ψ : CVec 2) : Prop :=
  vecNormSq ψ = 1

/-- Rational Born probability `P_↑(ψ) = |ψ₀|² ∈ ℚ` of measuring spin `+1`. -/
def bornUp (ψ : CVec 2) : ℚ := (ψ 0).normSq

/-- Rational Born probability `P_↓(ψ) = |ψ₁|² ∈ ℚ` of measuring spin `-1`. -/
def bornDown (ψ : CVec 2) : ℚ := (ψ 1).normSq

theorem bornUp_nonneg (ψ : CVec 2) : 0 ≤ bornUp ψ := normSq_nonneg (ψ 0)
theorem bornDown_nonneg (ψ : CVec 2) : 0 ≤ bornDown ψ := normSq_nonneg (ψ 1)

/-- **Exact Rational Born Probability Sum**: `P_↑(ψ) + P_↓(ψ) = ‖ψ‖²`. -/
theorem bornUp_add_bornDown (ψ : CVec 2) :
    bornUp ψ + bornDown ψ = vecNormSq ψ :=
  (vecNormSq_two ψ).symm

theorem born_prob_bounds_of_unit {ψ : CVec 2} (hψ : IsUnitSpinor ψ) :
    bornUp ψ + bornDown ψ = 1 ∧
    0 ≤ bornUp ψ ∧ bornUp ψ ≤ 1 ∧
    0 ≤ bornDown ψ ∧ bornDown ψ ≤ 1 := by
  have hsum : bornUp ψ + bornDown ψ = 1 := (bornUp_add_bornDown ψ).trans hψ
  have h0 := bornUp_nonneg ψ
  have h1 := bornDown_nonneg ψ
  exact ⟨hsum, h0, by linarith, h1, by linarith⟩

/-! ### 3. `i`-Free Pauli Matrices and Rational Hopf--Bloch Fibration -/

/-- **`i`-Free Pauli Spin Operators `σ₁, σ₂, σ₃ ∈ CMat 2`**:
Constructed purely over `RatComplex` using `sympUnit = ⟨0, 1⟩` (`J`) in place of `i`. -/
def pauliX : CMat 2 := mat2 0 1 1 0
def pauliY : CMat 2 := mat2 0 (-sympUnit) sympUnit 0
def pauliZ : CMat 2 := mat2 1 0 0 (-1)

theorem isHermitian_pauliX : IsHermitian pauliX := by
  apply cmat2_ext <;> (ext <;> simp [pauliX, matDag, mat2])

theorem isHermitian_pauliY : IsHermitian pauliY := by
  apply cmat2_ext <;> (ext <;> simp [pauliY, matDag, mat2, sympUnit])

theorem isHermitian_pauliZ : IsHermitian pauliZ := by
  apply cmat2_ext <;> (ext <;> simp [pauliZ, matDag, mat2])

/-- Exact involutivity and cyclic `SU(2)` Lie algebra: `σ_a² = I` and `σ₁ σ₂ = J σ₃`. -/
theorem pauli_matrix_algebra :
    pauliX * pauliX = 1 ∧
    pauliY * pauliY = 1 ∧
    pauliZ * pauliZ = 1 ∧
    pauliX * pauliY = matSmul sympUnit pauliZ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply cmat2_ext <;>
      (rw [cmat2_mul_apply]; ext <;> norm_num [pauliX, pauliY, pauliZ, sympUnit, mat2, matSmul]))

/-- **Rational Hopf--Bloch Fibration `hopfBloch : CVec 2 → RatVec3`**:
Projects any 2-component spinor `ψ` onto its 3D expectation vector
`S(ψ) = (⟨ψ, σ₁ ψ⟩, ⟨ψ, σ₂ ψ⟩, ⟨ψ, σ₃ ψ⟩) ∈ ℚ³`. -/
def hopfBloch (ψ : CVec 2) : RatVec3 :=
  (expectRat pauliX ψ, expectRat pauliY ψ, expectRat pauliZ ψ)

/-- Closed algebraic formulas for the three Hopf--Bloch coordinates in `ℚ`. -/
theorem hopfBloch_coords (ψ : CVec 2) :
    (hopfBloch ψ).1 = 2 * ((ψ 0).re * (ψ 1).re + (ψ 0).im * (ψ 1).im) ∧
    (hopfBloch ψ).2.1 = 2 * ((ψ 0).re * (ψ 1).im - (ψ 0).im * (ψ 1).re) ∧
    (hopfBloch ψ).2.2 = (ψ 0).normSq - (ψ 1).normSq := by
  unfold hopfBloch expectRat
  have hx := matVec_two pauliX ψ
  have hy := matVec_two pauliY ψ
  have hz := matVec_two pauliZ ψ
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    rw [vecDot_two, hx.1, hx.2]
    simp only [pauliX, mat2_00, mat2_01, mat2_10, mat2_11,
      zero_mul, one_mul, zero_add, add_zero, add_re, mul_re, conj_re, conj_im]
    ring
  · dsimp only
    rw [vecDot_two, hy.1, hy.2]
    simp only [pauliY, mat2_00, mat2_01, mat2_10, mat2_11,
      zero_mul, zero_add, add_zero, add_re, mul_re, mul_im, conj_re, conj_im,
      neg_mul, neg_re, neg_im, sympUnit_re, sympUnit_im]
    ring
  · dsimp only
    rw [vecDot_two, hz.1, hz.2]
    unfold RatComplex.normSq
    simp only [pauliZ, mat2_00, mat2_01, mat2_10, mat2_11,
      zero_mul, one_mul, add_zero, zero_add, add_re, mul_re, conj_re, conj_im,
      neg_mul, neg_re, neg_im]
    ring

/-- **Exact Rational Hopf Sphere Identity (`S³ → S²`)**:
`normSq3 (hopfBloch ψ) = (vecNormSq ψ) ^ 2` holds identically over `ℚ`! In particular, every
`IsUnitSpinor ψ` lies strictly on the rational Bloch unit sphere `S_x² + S_y² + S_z² = 1`. -/
@[simp]
theorem normSq3_hopfBloch (ψ : CVec 2) :
    normSq3 (hopfBloch ψ) = (vecNormSq ψ) ^ 2 := by
  obtain ⟨hx, hy, hz⟩ := hopfBloch_coords ψ
  unfold normSq3
  rw [hx, hy, hz, vecNormSq_two]
  unfold RatComplex.normSq
  ring

theorem normSq3_hopfBloch_of_unit {ψ : CVec 2} (hψ : IsUnitSpinor ψ) :
    normSq3 (hopfBloch ψ) = 1 := by
  rw [normSq3_hopfBloch, hψ, one_pow]

/-- **Exact Born Reconstruction from Bloch Polarization `S_z`**:
For a normalized spinor `‖ψ‖² = 1`, `P_↑ = (1 + S_z)/2` and `P_↓ = (1 - S_z)/2`. -/
theorem born_from_blochZ {ψ : CVec 2} (hψ : IsUnitSpinor ψ) :
    bornUp ψ = (1 + (hopfBloch ψ).2.2) / 2 ∧
    bornDown ψ = (1 - (hopfBloch ψ).2.2) / 2 := by
  have hsum : bornUp ψ + bornDown ψ = 1 := (bornUp_add_bornDown ψ).trans hψ
  have hdiff : (hopfBloch ψ).2.2 = bornUp ψ - bornDown ψ := (hopfBloch_coords ψ).2.2
  constructor <;> linarith [hsum, hdiff]

/-- **Clifford Torus Equator Theorem**:
Equal Born partition `bornUp ψ = bornDown ψ` (`|ψ₀|² = |ψ₁|²`, corresponding to the balanced
Clifford torus sector `σ = 1/2`) holds if and only if `ψ` lies on the Bloch equator `S_z = 0`! -/
theorem clifford_equator_iff (ψ : CVec 2) :
    bornUp ψ = bornDown ψ ↔ (hopfBloch ψ).2.2 = 0 := by
  rw [(hopfBloch_coords ψ).2.2]
  unfold bornUp bornDown
  constructor <;> intro h <;> linarith

/-- **Global `U(1)` Hopf Gauge Invariance**:
Multiplying both components of `ψ` by any unit-norm phase `u` (`u.normSq = 1`, e.g. any
`rotorComplex τ` or `expRotorB B τ`) leaves `hopfBloch` strictly invariant! -/
theorem hopfBloch_phase_invariant {u : RatComplex} (hu : u.normSq = 1) (ψ : CVec 2) :
    hopfBloch (fun i => ψ i * u) = hopfBloch ψ := by
  have hu_eq : u.re ^ 2 + u.im ^ 2 = 1 := hu
  obtain ⟨hx1, hy1, hz1⟩ := hopfBloch_coords (fun i => ψ i * u)
  obtain ⟨hx0, hy0, hz0⟩ := hopfBloch_coords ψ
  apply Prod.ext
  · rw [hx1, hx0]
    dsimp only [mul_re, mul_im]
    calc
      2 * (((ψ 0).re * u.re - (ψ 0).im * u.im) * ((ψ 1).re * u.re - (ψ 1).im * u.im) +
           ((ψ 0).re * u.im + (ψ 0).im * u.re) * ((ψ 1).re * u.im + (ψ 1).im * u.re))
        = 2 * ((ψ 0).re * (ψ 1).re + (ψ 0).im * (ψ 1).im) * (u.re ^ 2 + u.im ^ 2) := by ring
      _ = 2 * ((ψ 0).re * (ψ 1).re + (ψ 0).im * (ψ 1).im) := by rw [hu_eq, mul_one]
  · apply Prod.ext
    · rw [hy1, hy0]
      dsimp only [mul_re, mul_im]
      calc
        2 * (((ψ 0).re * u.re - (ψ 0).im * u.im) * ((ψ 1).re * u.im + (ψ 1).im * u.re) -
             ((ψ 0).re * u.im + (ψ 0).im * u.re) * ((ψ 1).re * u.re - (ψ 1).im * u.im))
          = 2 * ((ψ 0).re * (ψ 1).im - (ψ 0).im * (ψ 1).re) * (u.re ^ 2 + u.im ^ 2) := by ring
        _ = 2 * ((ψ 0).re * (ψ 1).im - (ψ 0).im * (ψ 1).re) := by rw [hu_eq, mul_one]
    · rw [hz1, hz0]
      rw [normSq_mul, normSq_mul, hu, mul_one, mul_one]

/-! ### 4. Zeeman/Rabi Hamiltonian and `SU(2) → SO(3)` Cayley--Bloch Equivariance -/

/-- Scale a 3D rational vector `B = (Bx, By, Bz)` by `τ : ℚ`. -/
def scaleVec3 (τ : ℚ) (B : RatVec3) : RatVec3 :=
  (τ * B.1, τ * B.2.1, τ * B.2.2)

/-- **`i`-Free Zeeman / Rabi Hamiltonian `H(B) = B_x σ₁ + B_y σ₂ + B_z σ₃ ∈ CMat 2`**
for an arbitrary 3D rational magnetic/control field `B = (B_x, B_y, B_z) ∈ ℚ³`. -/
def zeemanHam (B : RatVec3) : CMat 2 :=
  mat2 ⟨B.2.2, 0⟩ ⟨B.1, -B.2.1⟩ ⟨B.1, B.2.1⟩ ⟨-B.2.2, 0⟩

theorem zeemanHam_decomp (B : RatVec3) :
    zeemanHam B =
      matSmul (ofRat B.1) pauliX +
      matSmul (ofRat B.2.1) pauliY +
      matSmul (ofRat B.2.2) pauliZ := by
  apply cmat2_ext <;>
    (ext <;> simp [zeemanHam, pauliX, pauliY, pauliZ, mat2, matSmul, ofRat, sympUnit])

/-- `zeemanHam B` is strictly Hermitian (`H(B)† = H(B)`) for every `B ∈ ℚ³`. -/
theorem isHermitian_zeemanHam (B : RatVec3) : IsHermitian (zeemanHam B) := by
  apply cmat2_ext <;> (ext <;> simp [zeemanHam, matDag, mat2])

/-- **Larmor Energy = Bloch Inner Product**:
For any spinor `ψ` and field `B ∈ ℚ³`, `⟨ψ, H(B) ψ⟩ = B · hopfBloch ψ`! -/
theorem expectRat_zeemanHam (B : RatVec3) (ψ : CVec 2) :
    expectRat (zeemanHam B) ψ = dot3 B (hopfBloch ψ) := by
  obtain ⟨hx, hy, hz⟩ := hopfBloch_coords ψ
  unfold dot3
  rw [hx, hy, hz]
  unfold expectRat
  have hm := matVec_two (zeemanHam B) ψ
  rw [vecDot_two, hm.1, hm.2]
  unfold RatComplex.normSq
  simp only [zeemanHam, mat2_00, mat2_01, mat2_10, mat2_11,
    add_re, add_im, mul_re, mul_im, conj_re, conj_im]
  ring

/-- **Traceless Involution of `zeemanHam`**: `H(B)² = |B|² • I₂`. -/
theorem zeemanHam_sq (B : RatVec3) :
    zeemanHam B * zeemanHam B = matSmul (ofRat (normSq3 B)) (1 : CMat 2) := by
  apply cmat2_ext <;>
    (rw [cmat2_mul_apply]
     ext <;>
       (dsimp only [zeemanHam, normSq3, matSmul_apply, CMat.one_apply, ofRat,
          mat2_00, mat2_01, mat2_10, mat2_11, add_re, add_im, mul_re, mul_im]
        norm_num
        ring))

-- skewGen_zeemanHam_sq (第 361–367 行)
theorem skewGen_zeemanHam_sq (τ : ℚ) (B : RatVec3) :
    skewGen τ (zeemanHam B) * skewGen τ (zeemanHam B) =
      matSmul (ofRat (-normSq3 (scaleVec3 τ B))) (1 : CMat 2) := by
  unfold skewGen scaleVec3
  rw [matSmul_mul_left, mul_matSmul_right, zeemanHam_sq]
  apply cmat2_ext <;>
    (ext <;>
      (dsimp only [matSmul_apply, CMat.one_apply, ofRat, sympUnit, normSq3,
        mul_re, mul_im]
       first | (norm_num; done) | (norm_num; ring)))

/-- Closed-form polynomial expression for `cayleyUnitary τ (zeemanHam B)`:
`U(τ, H(B)) = matSmul (1 / (1 + |τ B|²)) ((1 - A) * (1 - A))`
where `A = skewGen τ (zeemanHam B)`! -/
theorem cayleyUnitary_zeemanHam_closed (τ : ℚ) (B : RatVec3) :
    let A := skewGen τ (zeemanHam B)
    let d := 1 + normSq3 (scaleVec3 τ B)
    cayleyUnitary τ (zeemanHam B) = matSmul (ofRat (1 / d)) ((1 - A) * (1 - A)) := by
  intro A d
  have hd_pos : 0 < d := one_add_normSq3_pos (scaleVec3 τ B)
  have hd0 : d ≠ 0 := ne_of_gt hd_pos
  have hskew : IsSkewHermitian A := isSkewHermitian_skewGen τ (isHermitian_zeemanHam B)
  have hL : matSmul (ofRat (1 / d)) (1 - A) * (1 + A) = 1 := by
    rw [matSmul_mul_left]
    have hprod : (1 - A) * (1 + A) = matSmul (ofRat d) 1 := by
      have hexp : (1 - A) * (1 + A) = 1 - A * A := by
        rw [sub_mul, one_mul, mul_add, mul_one]
        apply CMat.ext
        intro i j
        simp only [CMat.sub_apply, CMat.add_apply]
        ring
      rw [hexp]
      dsimp only [A]
      rw [skewGen_zeemanHam_sq]
      apply cmat2_ext <;>
        (ext <;>
          (dsimp only [d, CMat.sub_apply, CMat.one_apply, matSmul_apply, ofRat,
            mul_re, mul_im, sub_re, sub_im]
           norm_num))
    rw [hprod]
    apply cmat2_ext <;>
      (ext <;>
        simp [matSmul_apply, CMat.one_apply, ofRat, inv_mul_cancel₀ hd0,
          (show ¬((0 : Fin 2) = 1) by decide), (show ¬((1 : Fin 2) = 0) by decide)])
  have hR : (1 + A) * schurInv (1 + A) = 1 := (schurInv_one_add_skew hskew).1
  have hinv_eq : schurInv (1 + A) = matSmul (ofRat (1 / d)) (1 - A) :=
    (cmat_inv_unique hL hR).symm
  change (1 - A) * schurInv (1 + A) = matSmul (ofRat (1 / d)) ((1 - A) * (1 - A))
  rw [hinv_eq, mul_matSmul_right]

/-- Componentwise expansion of `(1 - τ J H(B)) v` in terms of `Ω = τ • B`. -/
private theorem one_sub_skewGen_zeemanHam_coords (τ : ℚ) (B : RatVec3) (v : CVec 2) :
    let Ω := scaleVec3 τ B
    let w := matVec (1 - skewGen τ (zeemanHam B)) v
    (w 0).re = (v 0).re + Ω.2.2 * (v 0).im - Ω.2.1 * (v 1).re + Ω.1 * (v 1).im ∧
    (w 0).im = (v 0).im - Ω.2.2 * (v 0).re - Ω.1 * (v 1).re - Ω.2.1 * (v 1).im ∧
    (w 1).re = Ω.2.1 * (v 0).re + Ω.1 * (v 0).im + (v 1).re - Ω.2.2 * (v 1).im ∧
    (w 1).im = -Ω.1 * (v 0).re + Ω.2.1 * (v 0).im + Ω.2.2 * (v 1).re + (v 1).im := by
  intro Ω w
  have hm := matVec_two (1 - skewGen τ (zeemanHam B)) v
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [w, Ω]
    rw [hm.1]
    simp [CMat.sub_apply, CMat.one_apply, (show ¬((0 : Fin 2) = 1) by decide),
      skewGen, matSmul_apply, zeemanHam, ofRat, sympUnit, scaleVec3]
    ring
  · dsimp only [w, Ω]
    rw [hm.1]
    simp [CMat.sub_apply, CMat.one_apply, (show ¬((0 : Fin 2) = 1) by decide),
      skewGen, matSmul_apply, zeemanHam, ofRat, sympUnit, scaleVec3]
    ring
  · dsimp only [w, Ω]
    rw [hm.2]
    simp [CMat.sub_apply, CMat.one_apply, (show ¬((1 : Fin 2) = 0) by decide),
      skewGen, matSmul_apply, zeemanHam, ofRat, sympUnit, scaleVec3]
    ring
  · dsimp only [w, Ω]
    rw [hm.2]
    simp [CMat.sub_apply, CMat.one_apply, (show ¬((1 : Fin 2) = 0) by decide),
      skewGen, matSmul_apply, zeemanHam, ofRat, sympUnit, scaleVec3]
    ring

/-- Single half-angle Cayley factor `(1 - τ J H(B))` induces the exact unnormalized
3D Rodrigues rotation `Cl3.rodriguesNumer (τ • B)` on the Hopf--Bloch vector. -/
theorem hopfBloch_one_sub_skewGen (τ : ℚ) (B : RatVec3) (ψ : CVec 2) :
    hopfBloch (matVec (1 - skewGen τ (zeemanHam B)) ψ) =
      Cl3.rodriguesNumer (scaleVec3 τ B) (hopfBloch ψ) := by
  let Ω : RatVec3 := scaleVec3 τ B
  let χ : CVec 2 := matVec (1 - skewGen τ (zeemanHam B)) ψ
  obtain ⟨hχ0_re, hχ0_im, hχ1_re, hχ1_im⟩ := one_sub_skewGen_zeemanHam_coords τ B ψ
  obtain ⟨hχx, hχy, hχz⟩ := hopfBloch_coords χ
  obtain ⟨hsx, hsy, hsz⟩ := hopfBloch_coords ψ
  change hopfBloch χ = Cl3.rodriguesNumer Ω (hopfBloch ψ)
  unfold Cl3.rodriguesNumer cross3 dot3 normSq3
  apply Prod.ext
  · rw [hχx, hχ0_re, hχ0_im, hχ1_re, hχ1_im, hsx, hsy, hsz]
    dsimp only [RatComplex.normSq]
    ring
  · apply Prod.ext
    · rw [hχy, hχ0_re, hχ0_im, hχ1_re, hχ1_im, hsx, hsy, hsz]
      dsimp only [RatComplex.normSq]
      ring
    · rw [hχz]
      unfold RatComplex.normSq at hsz ⊢
      rw [hχ0_re, hχ0_im, hχ1_re, hχ1_im, hsx, hsy, hsz]
      ring

private theorem hopfBloch_ofRat_mul (c : ℚ) (ψ : CVec 2) :
    hopfBloch (fun i => ofRat c * ψ i) =
      (c ^ 2 * (hopfBloch ψ).1,
       c ^ 2 * (hopfBloch ψ).2.1,
       c ^ 2 * (hopfBloch ψ).2.2) := by
  obtain ⟨hx1, hy1, hz1⟩ := hopfBloch_coords (fun i => ofRat c * ψ i)
  obtain ⟨hx0, hy0, hz0⟩ := hopfBloch_coords ψ
  apply Prod.ext
  · rw [hx1, hx0]; simp [ofRat]; ring
  · apply Prod.ext
    · rw [hy1, hy0]; simp [ofRat]; ring
    · rw [hz1, hz0]; unfold RatComplex.normSq; simp [ofRat]; ring

private theorem rodriguesNumer_scale (c : ℚ) (Ω x : RatVec3) :
    Cl3.rodriguesNumer Ω (c * x.1, c * x.2.1, c * x.2.2) =
      (c * (Cl3.rodriguesNumer Ω x).1,
       c * (Cl3.rodriguesNumer Ω x).2.1,
       c * (Cl3.rodriguesNumer Ω x).2.2) := by
  unfold Cl3.rodriguesNumer cross3 dot3 normSq3
  dsimp only
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

/-- **Master `SU(2) → SO(3)` Cayley--Bloch Equivariance Theorem**:
Since `cayleyUnitary τ (zeemanHam B) = (1 / (1 + |τ B|²)) (1 - τ J H(B))²`, evolving `ψ`
by `U(τ, H(B))` rotates its 3D Hopf--Bloch vector by **two** exact rational `Cl3` half-step
rotations `Cl3.rodriguesCayley (τ • B)`! -/
theorem hopfBloch_cayleyUnitary (τ : ℚ) (B : RatVec3) (ψ : CVec 2) :
    hopfBloch (matVec (cayleyUnitary τ (zeemanHam B)) ψ) =
      Cl3.rodriguesCayley (scaleVec3 τ B)
        (Cl3.rodriguesCayley (scaleVec3 τ B) (hopfBloch ψ)) := by
  let Ω : RatVec3 := scaleVec3 τ B
  let d : ℚ := 1 + normSq3 Ω
  have hclosed := cayleyUnitary_zeemanHam_closed τ B
  let χ : CVec 2 := matVec (1 - skewGen τ (zeemanHam B)) ψ
  let η : CVec 2 := matVec (1 - skewGen τ (zeemanHam B)) χ
  let φ : CVec 2 := matVec (cayleyUnitary τ (zeemanHam B)) ψ
  have hφ_eq : ∀ i : Fin 2, φ i = ofRat (1 / d) * η i := by
    intro i
    let A := skewGen τ (zeemanHam B)
    calc
      φ i = matVec (matSmul (ofRat (1 / d)) ((1 - A) * (1 - A))) ψ i := by
        dsimp only [φ, A]
        rw [hclosed]
      _ = finSum (fun j => ofRat (1 / d) * (((1 - A) * (1 - A)) i j * ψ j)) := by
        unfold matVec
        simp only [matSmul_apply, mul_assoc]
      _ = ofRat (1 / d) * matVec ((1 - A) * (1 - A)) ψ i := by
        rw [finSum_mul_left]
        rfl
      _ = ofRat (1 / d) * η i := by
        congr 1
        change matVec ((1 - A) * (1 - A)) ψ i = matVec (1 - A) (matVec (1 - A) ψ) i
        rw [matVec_mul]
  have h1 : hopfBloch χ = Cl3.rodriguesNumer Ω (hopfBloch ψ) :=
    hopfBloch_one_sub_skewGen τ B ψ
  have h2 : hopfBloch η = Cl3.rodriguesNumer Ω (hopfBloch χ) :=
    hopfBloch_one_sub_skewGen τ B χ
  have hφ_scale : hopfBloch φ =
      ((1 / d) ^ 2 * (hopfBloch η).1,
       (1 / d) ^ 2 * (hopfBloch η).2.1,
       (1 / d) ^ 2 * (hopfBloch η).2.2) := by
    have hfun : φ = fun i => ofRat (1 / d) * η i := funext hφ_eq
    rw [hfun]
    exact hopfBloch_ofRat_mul (1 / d) η
  change hopfBloch φ = Cl3.rodriguesCayley Ω (Cl3.rodriguesCayley Ω (hopfBloch ψ))
  rw [hφ_scale, h2, h1]
  unfold Cl3.rodriguesCayley
  dsimp only
  rw [rodriguesNumer_scale]
  apply Prod.ext
  · dsimp only [d]; ring
  · apply Prod.ext <;> (dsimp only [d]; ring)

/-- **Multi-Step Zero-Drift Rabi Precession Theorem**:
Across **any** `k : ℕ` discrete time steps under `zeemanHam B`:
1. Total Born probability `bornUp + bornDown` remains strictly equal to `vecNormSq ψ`;
2. The 3D Bloch sphere radius `normSq3 (hopfBloch ψ_k)` remains strictly invariant;
3. The Larmor magnetic alignment `B · hopfBloch ψ_k` is strictly conserved! -/
theorem rabi_precession_conservation (τ : ℚ) (B : RatVec3) (k : ℕ) (ψ : CVec 2) :
    let ψ_k := evolveUnitary τ (zeemanHam B) k ψ
    bornUp ψ_k + bornDown ψ_k = vecNormSq ψ ∧
    normSq3 (hopfBloch ψ_k) = (vecNormSq ψ) ^ 2 ∧
    dot3 B (hopfBloch ψ_k) = dot3 B (hopfBloch ψ) := by
  intro ψ_k
  have hH : IsHermitian (zeemanHam B) := isHermitian_zeemanHam B
  have hnorm : vecNormSq ψ_k = vecNormSq ψ := vecNormSq_evolveUnitary τ hH k ψ
  have henergy : expectRat (zeemanHam B) ψ_k = expectRat (zeemanHam B) ψ :=
    energy_evolveUnitary_conserved τ hH k ψ
  refine ⟨(bornUp_add_bornDown ψ_k).trans hnorm, ?_, ?_⟩
  · rw [normSq3_hopfBloch, hnorm]
  · rw [← expectRat_zeemanHam, ← expectRat_zeemanHam, henergy]

end Physics

end ConstructiveContinuum
