/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Clifford.CayleyRotor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rational Clifford Geometric Product and `i`-Free Pauli Spinors (`GeometricProduct`)

File path: `ConstructiveContinuum/Clifford/GeometricProduct.lean`

This file constructs the rational Clifford algebras `Cl_{2,0}(ℚ)` (`Cl2`) and `Cl_{3,0}(ℚ)`
(`Cl3`, the `i`-free Pauli algebra of 3D quantum mechanics) strictly over `ℚ`:
1. **Fundamental Geometric Product (`ofVec_mul_ofVec`)**:
   `u * v = (u · v) 1 + (u ∧ v) e₁₂`, uniting symmetric Gromov contraction `dot2` with the
   antisymmetric Shoelace exterior wedge `Valuation.wedge`, where `e₁₂² = -1`.
2. **Square-Root-Free 2D Spinor Sandwich (`spinor2_sandwich_ofVec`)**:
   Unnormalized rational half-angle spinor `ψ(τ) = 1 - τ e₁₂` satisfies
   `ψ(τ) v ψ(τ)⁻¹ = ofVec (actPoint (rotorComplex τ) v)` with `±ψ` double-cover invariance.
3. **`i`-Free 3D Pauli--Clifford Algebra (`Cl3`) & Bloch--Rodrigues Rotations**:
   Generators `σ₁, σ₂, σ₃` (`σ_a² = 1`, `σ_a σ_b + σ_b σ_a = 0`) generate the central volume
   pseudoscalar `vol3 = σ₁ σ₂ σ₃` (`vol3² = -1`, `vol3 * M = M * vol3`), yielding
   `σ₁ σ₂ = vol3 * σ₃` and exact rational 3D `SO(3)` spinor rotations without square roots.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Clifford

open Valuation Valuation.RatComplex

/-! ### 1. Planar Rational Clifford Algebra `Cl2` (`Cl_{2,0}(ℚ)`) -/

/-- Symmetric Euclidean inner product `u · v = u₁ v₁ + u₂ v₂ ∈ ℚ` on `RatPoint`. -/
def dot2 (u v : RatPoint) : ℚ :=
  u.1 * v.1 + u.2 * v.2

/-- Exact Gromov polarization identity relating `dot2` to squared norms. -/
theorem two_mul_dot2 (u v : RatPoint) :
    2 * dot2 u v =
      Valuation.normSq (u.1 + v.1, u.2 + v.2) - Valuation.normSq u - Valuation.normSq v := by
  unfold dot2 Valuation.normSq
  ring

/-- Lagrange's geometric identity: `(u · v)² + (u ∧ v)² = |u|² |v|²`. -/
theorem dot2_sq_add_wedge_sq (u v : RatPoint) :
    dot2 u v ^ 2 + wedge u v ^ 2 = Valuation.normSq u * Valuation.normSq v := by
  unfold dot2 wedge Valuation.normSq
  ring

/-- **4D Planar Rational Clifford Multivector `Cl2` (`Cl_{2,0}(ℚ)`)**:
Graded into scalar `s` (`1`), vector `(v1, v2)` (`e₁, e₂`), and bivector `b12` (`e₁₂`). -/
@[ext]
structure Cl2 where
  /-- Grade-0 scalar part. -/
  s : ℚ
  /-- Grade-1 `e₁`-vector component. -/
  v1 : ℚ
  /-- Grade-1 `e₂`-vector component. -/
  v2 : ℚ
  /-- Grade-2 `e₁₂ = e₁ e₂` bivector area component. -/
  b12 : ℚ
  deriving DecidableEq, Repr

namespace Cl2

instance : Zero Cl2 := ⟨⟨0, 0, 0, 0⟩⟩
instance : One Cl2 := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add Cl2 := ⟨fun a b => ⟨a.s + b.s, a.v1 + b.v1, a.v2 + b.v2, a.b12 + b.b12⟩⟩
instance : Neg Cl2 := ⟨fun a => ⟨-a.s, -a.v1, -a.v2, -a.b12⟩⟩
instance : Sub Cl2 := ⟨fun a b => ⟨a.s - b.s, a.v1 - b.v1, a.v2 - b.v2, a.b12 - b.b12⟩⟩

/-- Associative, non-commutative Clifford geometric product on `Cl_{2,0}(ℚ)`. -/
def mul (a b : Cl2) : Cl2 where
  s   := a.s * b.s   + a.v1 * b.v1 + a.v2 * b.v2 - a.b12 * b.b12
  v1  := a.s * b.v1  + a.v1 * b.s  - a.v2 * b.b12 + a.b12 * b.v2
  v2  := a.s * b.v2  + a.v1 * b.b12 + a.v2 * b.s  - a.b12 * b.v1
  b12 := a.s * b.b12 + a.v1 * b.v2 - a.v2 * b.v1 + a.b12 * b.s

instance : Mul Cl2 := ⟨mul⟩

@[simp] theorem zero_s : (0 : Cl2).s = 0 := rfl
@[simp] theorem zero_v1 : (0 : Cl2).v1 = 0 := rfl
@[simp] theorem zero_v2 : (0 : Cl2).v2 = 0 := rfl
@[simp] theorem zero_b12 : (0 : Cl2).b12 = 0 := rfl

@[simp] theorem one_s : (1 : Cl2).s = 1 := rfl
@[simp] theorem one_v1 : (1 : Cl2).v1 = 0 := rfl
@[simp] theorem one_v2 : (1 : Cl2).v2 = 0 := rfl
@[simp] theorem one_b12 : (1 : Cl2).b12 = 0 := rfl

@[simp] theorem add_s (a b : Cl2) : (a + b).s = a.s + b.s := rfl
@[simp] theorem add_v1 (a b : Cl2) : (a + b).v1 = a.v1 + b.v1 := rfl
@[simp] theorem add_v2 (a b : Cl2) : (a + b).v2 = a.v2 + b.v2 := rfl
@[simp] theorem add_b12 (a b : Cl2) : (a + b).b12 = a.b12 + b.b12 := rfl

@[simp] theorem neg_s (a : Cl2) : (-a).s = -a.s := rfl
@[simp] theorem neg_v1 (a : Cl2) : (-a).v1 = -a.v1 := rfl
@[simp] theorem neg_v2 (a : Cl2) : (-a).v2 = -a.v2 := rfl
@[simp] theorem neg_b12 (a : Cl2) : (-a).b12 = -a.b12 := rfl

@[simp] theorem sub_s (a b : Cl2) : (a - b).s = a.s - b.s := rfl
@[simp] theorem sub_v1 (a b : Cl2) : (a - b).v1 = a.v1 - b.v1 := rfl
@[simp] theorem sub_v2 (a b : Cl2) : (a - b).v2 = a.v2 - b.v2 := rfl
@[simp] theorem sub_b12 (a b : Cl2) : (a - b).b12 = a.b12 - b.b12 := rfl

@[simp] theorem mul_s (a b : Cl2) :
    (a * b).s = a.s * b.s + a.v1 * b.v1 + a.v2 * b.v2 - a.b12 * b.b12 := rfl
@[simp] theorem mul_v1 (a b : Cl2) :
    (a * b).v1 = a.s * b.v1 + a.v1 * b.s - a.v2 * b.b12 + a.b12 * b.v2 := rfl
@[simp] theorem mul_v2 (a b : Cl2) :
    (a * b).v2 = a.s * b.v2 + a.v1 * b.b12 + a.v2 * b.s - a.b12 * b.v1 := rfl
@[simp] theorem mul_b12 (a b : Cl2) :
    (a * b).b12 = a.s * b.b12 + a.v1 * b.v2 - a.v2 * b.v1 + a.b12 * b.s := rfl

instance : Ring Cl2 where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  sub := (· - ·)
  mul := (· * ·)
  add_assoc a b c := by
    apply Cl2.ext <;> (dsimp only [add_s, add_v1, add_v2, add_b12]; ring)
  zero_add a := by
    apply Cl2.ext <;>
      (dsimp only [add_s, add_v1, add_v2, add_b12, zero_s, zero_v1, zero_v2, zero_b12]; ring)
  add_zero a := by
    apply Cl2.ext <;>
      (dsimp only [add_s, add_v1, add_v2, add_b12, zero_s, zero_v1, zero_v2, zero_b12]; ring)
  neg_add_cancel a := by
    apply Cl2.ext <;>
      (dsimp only [add_s, add_v1, add_v2, add_b12, neg_s, neg_v1, neg_v2, neg_b12,
        zero_s, zero_v1, zero_v2, zero_b12]; ring)
  add_comm a b := by
    apply Cl2.ext <;> (dsimp only [add_s, add_v1, add_v2, add_b12]; ring)
  sub_eq_add_neg a b := by
    apply Cl2.ext <;>
      (dsimp only [sub_s, sub_v1, sub_v2, sub_b12, add_s, add_v1, add_v2, add_b12,
        neg_s, neg_v1, neg_v2, neg_b12]; ring)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by
    apply Cl2.ext <;> (dsimp only [mul_s, mul_v1, mul_v2, mul_b12]; ring)
  one_mul a := by
    apply Cl2.ext <;>
      (dsimp only [mul_s, mul_v1, mul_v2, mul_b12, one_s, one_v1, one_v2, one_b12]; ring)
  mul_one a := by
    apply Cl2.ext <;>
      (dsimp only [mul_s, mul_v1, mul_v2, mul_b12, one_s, one_v1, one_v2, one_b12]; ring)
  left_distrib a b c := by
    apply Cl2.ext <;>
      (dsimp only [add_s, add_v1, add_v2, add_b12, mul_s, mul_v1, mul_v2, mul_b12]; ring)
  right_distrib a b c := by
    apply Cl2.ext <;>
      (dsimp only [add_s, add_v1, add_v2, add_b12, mul_s, mul_v1, mul_v2, mul_b12]; ring)
  zero_mul a := by
    apply Cl2.ext <;>
      (dsimp only [mul_s, mul_v1, mul_v2, mul_b12, zero_s, zero_v1, zero_v2, zero_b12]; ring)
  mul_zero a := by
    apply Cl2.ext <;>
      (dsimp only [mul_s, mul_v1, mul_v2, mul_b12, zero_s, zero_v1, zero_v2, zero_b12]; ring)

/-- Rational scalar multiplication `q • M` on `Cl2`. -/
def smulRat (q : ℚ) (a : Cl2) : Cl2 :=
  ⟨q * a.s, q * a.v1, q * a.v2, q * a.b12⟩

/-- Embed a rational scalar `q : ℚ` as `⟨q, 0, 0, 0⟩`. -/
def ofScalar (q : ℚ) : Cl2 := ⟨q, 0, 0, 0⟩

/-- Embed a 2D vector `u = (u₁, u₂) ∈ ℚ²` into Grade 1 of `Cl2`. -/
def ofVec (u : RatPoint) : Cl2 := ⟨0, u.1, u.2, 0⟩

/-- Embed `RatComplex` onto the Even Spinor Subalgebra `Cl2⁺ = span{1, e₁₂}`. -/
def ofEven (z : RatComplex) : Cl2 := ⟨z.re, 0, 0, z.im⟩

/-- Orthonormal basis vectors `e₁`, `e₂` and unit oriented bivector `e₁₂ = e₁ e₂`. -/
def e1 : Cl2 := ⟨0, 1, 0, 0⟩
def e2 : Cl2 := ⟨0, 0, 1, 0⟩
def e12 : Cl2 := ⟨0, 0, 0, 1⟩

/-- Clifford Reversion (`rev`, `M̃`): reverses order of vector factors (`e₁₂ ↦ -e₁₂`). -/
def rev (a : Cl2) : Cl2 := ⟨a.s, a.v1, a.v2, -a.b12⟩

@[simp]
theorem ofScalar_one : ofScalar 1 = 1 := rfl

theorem smulRat_ofScalar (q r : ℚ) : smulRat q (ofScalar r) = ofScalar (q * r) := by
  apply Cl2.ext <;> simp [smulRat, ofScalar]

theorem smulRat_ofVec (q : ℚ) (u : RatPoint) :
    smulRat q (ofVec u) = ofVec (q * u.1, q * u.2) := by
  apply Cl2.ext <;> simp [smulRat, ofVec]

theorem mul_smulRat (a b : Cl2) (q : ℚ) : a * smulRat q b = smulRat q (a * b) := by
  apply Cl2.ext <;> (dsimp only [smulRat, mul_s, mul_v1, mul_v2, mul_b12]; ring)

theorem smulRat_mul (q : ℚ) (a b : Cl2) : smulRat q a * b = smulRat q (a * b) := by
  apply Cl2.ext <;> (dsimp only [smulRat, mul_s, mul_v1, mul_v2, mul_b12]; ring)

@[simp]
theorem e1_sq : e1 * e1 = 1 := by
  apply Cl2.ext <;> norm_num [e1]

@[simp]
theorem e2_sq : e2 * e2 = 1 := by
  apply Cl2.ext <;> norm_num [e2]

@[simp]
theorem e1_mul_e2 : e1 * e2 = e12 := by
  apply Cl2.ext <;> norm_num [e1, e2, e12]

@[simp]
theorem e2_mul_e1 : e2 * e1 = -e12 := by
  apply Cl2.ext <;> norm_num [e1, e2, e12]

/-- **Purely Geometric Origin of `-1`**: the oriented unit area bivector squares to `-1`! -/
@[simp]
theorem e12_sq : e12 * e12 = -1 := by
  apply Cl2.ext <;> norm_num [e12]

/-- **Fundamental Geometric Product Theorem (`u v = u · v + u ∧ v`)**:
Multiplying two 2D vectors splits natively into symmetric contraction `dot2 u v` (Grade 0)
plus antisymmetric Shoelace wedge area `Valuation.wedge u v` along `e₁₂` (Grade 2)! -/
theorem ofVec_mul_ofVec (u v : RatPoint) :
    ofVec u * ofVec v = ofScalar (dot2 u v) + smulRat (wedge u v) e12 := by
  apply Cl2.ext <;>
    (dsimp only [ofVec, ofScalar, smulRat, e12, dot2, wedge,
      mul_s, mul_v1, mul_v2, mul_b12, add_s, add_v1, add_v2, add_b12]; ring)

/-- Reversion is an exact anti-automorphism: `(a * b).rev = b.rev * a.rev`. -/
theorem rev_mul (a b : Cl2) : (a * b).rev = b.rev * a.rev := by
  apply Cl2.ext <;> (dsimp only [rev, mul_s, mul_v1, mul_v2, mul_b12]; ring)

/-- Exact algebra homomorphism `ofEven : RatComplex → Cl2⁺`, mapping `conj` to `rev`. -/
theorem ofEven_mul (z w : RatComplex) : ofEven (z * w) = ofEven z * ofEven w := by
  apply Cl2.ext <;>
    (dsimp only [ofEven, mul_s, mul_v1, mul_v2, mul_b12, mul_re, mul_im]; ring)

theorem ofEven_conj (z : RatComplex) : ofEven z.conj = (ofEven z).rev := rfl

/-! ### 2. Square-Root-Free 2D Spinor Sandwich = Cayley Rotor -/

/-- Unnormalized rational half-angle spinor `ψ(τ) = 1 - τ e₁₂ ∈ Cl2⁺`. -/
def spinor2 (τ : ℚ) : Cl2 := ⟨1, 0, 0, -τ⟩

/-- Exact Clifford inverse `ψ(τ)⁻¹ = (1 / (1 + τ²)) * ψ̃(τ)` without square roots! -/
def spinor2Inv (τ : ℚ) : Cl2 :=
  smulRat (1 / (1 + τ ^ 2)) (spinor2 τ).rev

theorem spinor2_mul_rev (τ : ℚ) :
    spinor2 τ * (spinor2 τ).rev = ofScalar (1 + τ ^ 2) := by
  apply Cl2.ext <;> (dsimp only [spinor2, rev, ofScalar, mul_s, mul_v1, mul_v2, mul_b12]; ring)

theorem rev_mul_spinor2 (τ : ℚ) :
    (spinor2 τ).rev * spinor2 τ = ofScalar (1 + τ ^ 2) := by
  apply Cl2.ext <;> (dsimp only [spinor2, rev, ofScalar, mul_s, mul_v1, mul_v2, mul_b12]; ring)

@[simp]
theorem spinor2_mul_inv (τ : ℚ) : spinor2 τ * spinor2Inv τ = 1 := by
  have hd : 1 + τ ^ 2 ≠ 0 := one_add_sq_ne_zero τ
  unfold spinor2Inv
  rw [mul_smulRat, spinor2_mul_rev, smulRat_ofScalar, one_div_mul_cancel hd, ofScalar_one]

@[simp]
theorem spinor2Inv_mul (τ : ℚ) : spinor2Inv τ * spinor2 τ = 1 := by
  have hd : 1 + τ ^ 2 ≠ 0 := one_add_sq_ne_zero τ
  unfold spinor2Inv
  rw [smulRat_mul, rev_mul_spinor2, smulRat_ofScalar, one_div_mul_cancel hd, ofScalar_one]

/-- Denominator-free polynomial spinor sandwich `ψ(τ) v ψ̃(τ)` in `Cl2`. -/
theorem spinor2_poly_sandwich (τ : ℚ) (v : RatPoint) :
    spinor2 τ * ofVec v * (spinor2 τ).rev =
      ofVec ((1 - τ ^ 2) * v.1 - 2 * τ * v.2, 2 * τ * v.1 + (1 - τ ^ 2) * v.2) := by
  apply Cl2.ext <;>
    (dsimp only [spinor2, rev, ofVec, mul_s, mul_v1, mul_v2, mul_b12]; ring)

/-- **2D Spinor--Cayley Unification Theorem**:
Two-sided conjugation `ψ(τ) v ψ(τ)⁻¹` by the rational half-angle spinor `1 - τ e₁₂`
reproduces the exact `CayleyRotor` action `actPoint (rotorComplex τ) v` without square roots! -/
theorem spinor2_sandwich_ofVec (τ : ℚ) (v : RatPoint) :
    spinor2 τ * ofVec v * spinor2Inv τ = ofVec (actPoint (rotorComplex τ) v) := by
  unfold spinor2Inv
  rw [mul_smulRat, spinor2_poly_sandwich, smulRat_ofVec]
  congr 1
  unfold actPoint rotorComplex cayleyRotor RatComplex.ofPoint RatComplex.toPoint
  ext
  · dsimp only [mul_re]; ring
  · dsimp only [mul_im]; ring

/-- **`Spin(2) → SO(2)` Double-Cover Sign Invariance**:
Flipping spinor sheet `+ψ ↦ -ψ` (matching the `2π` Möbius horizon flip in `MobiusSpin.lean`)
leaves the physical vector sandwich strictly invariant! -/
theorem spinor2_double_cover_invariance (τ : ℚ) (M : Cl2) :
    (-spinor2 τ) * M * (-spinor2Inv τ) = spinor2 τ * M * spinor2Inv τ := by
  rw [neg_mul, mul_neg, neg_mul, neg_neg]

end Cl2

/-! ### 3. `i`-Free 3D Pauli--Clifford Algebra `Cl3` (`Cl_{3,0}(ℚ)`) & Bloch Rotations -/

/-- Rational 3D spatial vector `(x, y, z) ∈ ℚ³`. -/
abbrev RatVec3 : Type := ℚ × ℚ × ℚ

/-- 3D Euclidean inner product `u · v ∈ ℚ`. -/
def dot3 (u v : RatVec3) : ℚ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- 3D exterior cross product `u × v ∈ ℚ³`. -/
def cross3 (u v : RatVec3) : RatVec3 :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1   - u.1   * v.2.2,
   u.1   * v.2.1 - u.2.1 * v.1)

/-- 3D squared Euclidean norm `x² + y² + z² ∈ ℚ`. -/
def normSq3 (u : RatVec3) : ℚ :=
  u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2

theorem normSq3_eq_dot3 (u : RatVec3) : normSq3 u = dot3 u u := by
  unfold normSq3 dot3
  ring

theorem normSq3_scale (c : ℚ) (u : RatVec3) :
    normSq3 (c * u.1, c * u.2.1, c * u.2.2) = c ^ 2 * normSq3 u := by
  unfold normSq3
  dsimp only
  ring

theorem one_add_normSq3_pos (τ : RatVec3) : 0 < 1 + normSq3 τ := by
  unfold normSq3
  linarith [sq_nonneg τ.1, sq_nonneg τ.2.1, sq_nonneg τ.2.2]

theorem one_add_normSq3_ne_zero (τ : RatVec3) : 1 + normSq3 τ ≠ 0 :=
  ne_of_gt (one_add_normSq3_pos τ)

/-- **8D Rational Pauli--Clifford Multivector `Cl3` (`Cl_{3,0}(ℚ)`)**:
Constructs the entire 3D Pauli spin algebra purely over `ℚ` without any complex scalar `i`:
* Grade 0: scalar `s` (`1`)
* Grade 1: spatial Pauli vectors `v1, v2, v3` (`σ₁, σ₂, σ₃`)
* Grade 2: cyclic spin bivectors `b23, b31, b12` (`σ₂σ₃, σ₃σ₁, σ₁σ₂`)
* Grade 3: oriented volume pseudoscalar `p` (`I₃ = σ₁σ₂σ₃`, satisfying `I₃² = -1`). -/
@[ext]
structure Cl3 where
  /-- Grade-0 scalar component. -/
  s : ℚ
  /-- Grade-1 `σ₁` vector component. -/
  v1 : ℚ
  /-- Grade-1 `σ₂` vector component. -/
  v2 : ℚ
  /-- Grade-1 `σ₃` vector component. -/
  v3 : ℚ
  /-- Grade-2 `σ₂ σ₃` bivector component. -/
  b23 : ℚ
  /-- Grade-2 `σ₃ σ₁` bivector component. -/
  b31 : ℚ
  /-- Grade-2 `σ₁ σ₂` bivector component. -/
  b12 : ℚ
  /-- Grade-3 `σ₁ σ₂ σ₃` volume pseudoscalar component. -/
  p : ℚ
  deriving DecidableEq, Repr

namespace Cl3

instance : Zero Cl3 := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : One Cl3 := ⟨⟨1, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : Add Cl3 := ⟨fun a b =>
  ⟨a.s + b.s, a.v1 + b.v1, a.v2 + b.v2, a.v3 + b.v3,
   a.b23 + b.b23, a.b31 + b.b31, a.b12 + b.b12, a.p + b.p⟩⟩
instance : Neg Cl3 := ⟨fun a =>
  ⟨-a.s, -a.v1, -a.v2, -a.v3, -a.b23, -a.b31, -a.b12, -a.p⟩⟩
instance : Sub Cl3 := ⟨fun a b =>
  ⟨a.s - b.s, a.v1 - b.v1, a.v2 - b.v2, a.v3 - b.v3,
   a.b23 - b.b23, a.b31 - b.b31, a.b12 - b.b12, a.p - b.p⟩⟩

/-- Exact associative 3D Clifford geometric product on `Cl_{3,0}(ℚ)`. -/
def mul (a b : Cl3) : Cl3 where
  s := a.s * b.s - a.p * b.p
       + (a.v1 * b.v1 + a.v2 * b.v2 + a.v3 * b.v3)
       - (a.b23 * b.b23 + a.b31 * b.b31 + a.b12 * b.b12)
  v1 := a.s * b.v1 + a.v1 * b.s - a.p * b.b23 - a.b23 * b.p
        - (a.v2 * b.b12 - a.v3 * b.b31 + a.b31 * b.v3 - a.b12 * b.v2)
  v2 := a.s * b.v2 + a.v2 * b.s - a.p * b.b31 - a.b31 * b.p
        - (a.v3 * b.b23 - a.v1 * b.b12 + a.b12 * b.v1 - a.b23 * b.v3)
  v3 := a.s * b.v3 + a.v3 * b.s - a.p * b.b12 - a.b12 * b.p
        - (a.v1 * b.b31 - a.v2 * b.b23 + a.b23 * b.v2 - a.b31 * b.v1)
  b23 := a.s * b.b23 + a.b23 * b.s + a.p * b.v1 + a.v1 * b.p
         + (a.v2 * b.v3 - a.v3 * b.v2) - (a.b31 * b.b12 - a.b12 * b.b31)
  b31 := a.s * b.b31 + a.b31 * b.s + a.p * b.v2 + a.v2 * b.p
         + (a.v3 * b.v1 - a.v1 * b.v3) - (a.b12 * b.b23 - a.b23 * b.b12)
  b12 := a.s * b.b12 + a.b12 * b.s + a.p * b.v3 + a.v3 * b.p
         + (a.v1 * b.v2 - a.v2 * b.v1) - (a.b23 * b.b31 - a.b31 * b.b23)
  p := a.s * b.p + a.p * b.s
       + (a.v1 * b.b23 + a.v2 * b.b31 + a.v3 * b.b12)
       + (a.b23 * b.v1 + a.b31 * b.v2 + a.b12 * b.v3)

instance : Mul Cl3 := ⟨mul⟩

@[simp] theorem zero_s : (0 : Cl3).s = 0 := rfl
@[simp] theorem zero_v1 : (0 : Cl3).v1 = 0 := rfl
@[simp] theorem zero_v2 : (0 : Cl3).v2 = 0 := rfl
@[simp] theorem zero_v3 : (0 : Cl3).v3 = 0 := rfl
@[simp] theorem zero_b23 : (0 : Cl3).b23 = 0 := rfl
@[simp] theorem zero_b31 : (0 : Cl3).b31 = 0 := rfl
@[simp] theorem zero_b12 : (0 : Cl3).b12 = 0 := rfl
@[simp] theorem zero_p : (0 : Cl3).p = 0 := rfl

@[simp] theorem one_s : (1 : Cl3).s = 1 := rfl
@[simp] theorem one_v1 : (1 : Cl3).v1 = 0 := rfl
@[simp] theorem one_v2 : (1 : Cl3).v2 = 0 := rfl
@[simp] theorem one_v3 : (1 : Cl3).v3 = 0 := rfl
@[simp] theorem one_b23 : (1 : Cl3).b23 = 0 := rfl
@[simp] theorem one_b31 : (1 : Cl3).b31 = 0 := rfl
@[simp] theorem one_b12 : (1 : Cl3).b12 = 0 := rfl
@[simp] theorem one_p : (1 : Cl3).p = 0 := rfl

@[simp] theorem add_s (a b : Cl3) : (a + b).s = a.s + b.s := rfl
@[simp] theorem add_v1 (a b : Cl3) : (a + b).v1 = a.v1 + b.v1 := rfl
@[simp] theorem add_v2 (a b : Cl3) : (a + b).v2 = a.v2 + b.v2 := rfl
@[simp] theorem add_v3 (a b : Cl3) : (a + b).v3 = a.v3 + b.v3 := rfl
@[simp] theorem add_b23 (a b : Cl3) : (a + b).b23 = a.b23 + b.b23 := rfl
@[simp] theorem add_b31 (a b : Cl3) : (a + b).b31 = a.b31 + b.b31 := rfl
@[simp] theorem add_b12 (a b : Cl3) : (a + b).b12 = a.b12 + b.b12 := rfl
@[simp] theorem add_p (a b : Cl3) : (a + b).p = a.p + b.p := rfl

@[simp] theorem neg_s (a : Cl3) : (-a).s = -a.s := rfl
@[simp] theorem neg_v1 (a : Cl3) : (-a).v1 = -a.v1 := rfl
@[simp] theorem neg_v2 (a : Cl3) : (-a).v2 = -a.v2 := rfl
@[simp] theorem neg_v3 (a : Cl3) : (-a).v3 = -a.v3 := rfl
@[simp] theorem neg_b23 (a : Cl3) : (-a).b23 = -a.b23 := rfl
@[simp] theorem neg_b31 (a : Cl3) : (-a).b31 = -a.b31 := rfl
@[simp] theorem neg_b12 (a : Cl3) : (-a).b12 = -a.b12 := rfl
@[simp] theorem neg_p (a : Cl3) : (-a).p = -a.p := rfl

@[simp] theorem sub_s (a b : Cl3) : (a - b).s = a.s - b.s := rfl
@[simp] theorem sub_v1 (a b : Cl3) : (a - b).v1 = a.v1 - b.v1 := rfl
@[simp] theorem sub_v2 (a b : Cl3) : (a - b).v2 = a.v2 - b.v2 := rfl
@[simp] theorem sub_v3 (a b : Cl3) : (a - b).v3 = a.v3 - b.v3 := rfl
@[simp] theorem sub_b23 (a b : Cl3) : (a - b).b23 = a.b23 - b.b23 := rfl
@[simp] theorem sub_b31 (a b : Cl3) : (a - b).b31 = a.b31 - b.b31 := rfl
@[simp] theorem sub_b12 (a b : Cl3) : (a - b).b12 = a.b12 - b.b12 := rfl
@[simp] theorem sub_p (a b : Cl3) : (a - b).p = a.p - b.p := rfl

@[simp] theorem mul_s (a b : Cl3) : (a * b).s =
    a.s * b.s - a.p * b.p + (a.v1 * b.v1 + a.v2 * b.v2 + a.v3 * b.v3) -
      (a.b23 * b.b23 + a.b31 * b.b31 + a.b12 * b.b12) := rfl
@[simp] theorem mul_v1 (a b : Cl3) : (a * b).v1 =
    a.s * b.v1 + a.v1 * b.s - a.p * b.b23 - a.b23 * b.p -
      (a.v2 * b.b12 - a.v3 * b.b31 + a.b31 * b.v3 - a.b12 * b.v2) := rfl
@[simp] theorem mul_v2 (a b : Cl3) : (a * b).v2 =
    a.s * b.v2 + a.v2 * b.s - a.p * b.b31 - a.b31 * b.p -
      (a.v3 * b.b23 - a.v1 * b.b12 + a.b12 * b.v1 - a.b23 * b.v3) := rfl
@[simp] theorem mul_v3 (a b : Cl3) : (a * b).v3 =
    a.s * b.v3 + a.v3 * b.s - a.p * b.b12 - a.b12 * b.p -
      (a.v1 * b.b31 - a.v2 * b.b23 + a.b23 * b.v2 - a.b31 * b.v1) := rfl
@[simp] theorem mul_b23 (a b : Cl3) : (a * b).b23 =
    a.s * b.b23 + a.b23 * b.s + a.p * b.v1 + a.v1 * b.p +
      (a.v2 * b.v3 - a.v3 * b.v2) - (a.b31 * b.b12 - a.b12 * b.b31) := rfl
@[simp] theorem mul_b31 (a b : Cl3) : (a * b).b31 =
    a.s * b.b31 + a.b31 * b.s + a.p * b.v2 + a.v2 * b.p +
      (a.v3 * b.v1 - a.v1 * b.v3) - (a.b12 * b.b23 - a.b23 * b.b12) := rfl
@[simp] theorem mul_b12 (a b : Cl3) : (a * b).b12 =
    a.s * b.b12 + a.b12 * b.s + a.p * b.v3 + a.v3 * b.p +
      (a.v1 * b.v2 - a.v2 * b.v1) - (a.b23 * b.b31 - a.b31 * b.b23) := rfl
@[simp] theorem mul_p (a b : Cl3) : (a * b).p =
    a.s * b.p + a.p * b.s + (a.v1 * b.b23 + a.v2 * b.b31 + a.v3 * b.b12) +
      (a.b23 * b.v1 + a.b31 * b.v2 + a.b12 * b.v3) := rfl

instance : Ring Cl3 where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  sub := (· - ·)
  mul := (· * ·)
  add_assoc a b c := by
    apply Cl3.ext <;>
      (dsimp only [add_s, add_v1, add_v2, add_v3, add_b23, add_b31, add_b12, add_p]; ring)
  zero_add a := by
    apply Cl3.ext <;>
      (dsimp only [add_s, add_v1, add_v2, add_v3, add_b23, add_b31, add_b12, add_p,
        zero_s, zero_v1, zero_v2, zero_v3, zero_b23, zero_b31, zero_b12, zero_p]; ring)
  add_zero a := by
    apply Cl3.ext <;>
      (dsimp only [add_s, add_v1, add_v2, add_v3, add_b23, add_b31, add_b12, add_p,
        zero_s, zero_v1, zero_v2, zero_v3, zero_b23, zero_b31, zero_b12, zero_p]; ring)
  neg_add_cancel a := by
    apply Cl3.ext <;>
      (dsimp only [add_s, add_v1, add_v2, add_v3, add_b23, add_b31, add_b12, add_p,
        neg_s, neg_v1, neg_v2, neg_v3, neg_b23, neg_b31, neg_b12, neg_p,
        zero_s, zero_v1, zero_v2, zero_v3, zero_b23, zero_b31, zero_b12, zero_p]; ring)
  add_comm a b := by
    apply Cl3.ext <;>
      (dsimp only [add_s, add_v1, add_v2, add_v3, add_b23, add_b31, add_b12, add_p]; ring)
  sub_eq_add_neg a b := by
    apply Cl3.ext <;>
      (dsimp only [sub_s, sub_v1, sub_v2, sub_v3, sub_b23, sub_b31, sub_b12, sub_p,
        add_s, add_v1, add_v2, add_v3, add_b23, add_b31, add_b12, add_p,
        neg_s, neg_v1, neg_v2, neg_v3, neg_b23, neg_b31, neg_b12, neg_p]; ring)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by
    apply Cl3.ext <;>
      (dsimp only [mul_s, mul_v1, mul_v2, mul_v3, mul_b23, mul_b31, mul_b12, mul_p]; ring)
  one_mul a := by
    apply Cl3.ext <;>
      (dsimp only [mul_s, mul_v1, mul_v2, mul_v3, mul_b23, mul_b31, mul_b12, mul_p,
        one_s, one_v1, one_v2, one_v3, one_b23, one_b31, one_b12, one_p]; ring)
  mul_one a := by
    apply Cl3.ext <;>
      (dsimp only [mul_s, mul_v1, mul_v2, mul_v3, mul_b23, mul_b31, mul_b12, mul_p,
        one_s, one_v1, one_v2, one_v3, one_b23, one_b31, one_b12, one_p]; ring)
  left_distrib a b c := by
    apply Cl3.ext <;>
      (dsimp only [add_s, add_v1, add_v2, add_v3, add_b23, add_b31, add_b12, add_p,
        mul_s, mul_v1, mul_v2, mul_v3, mul_b23, mul_b31, mul_b12, mul_p]; ring)
  right_distrib a b c := by
    apply Cl3.ext <;>
      (dsimp only [add_s, add_v1, add_v2, add_v3, add_b23, add_b31, add_b12, add_p,
        mul_s, mul_v1, mul_v2, mul_v3, mul_b23, mul_b31, mul_b12, mul_p]; ring)
  zero_mul a := by
    apply Cl3.ext <;>
      (dsimp only [mul_s, mul_v1, mul_v2, mul_v3, mul_b23, mul_b31, mul_b12, mul_p,
        zero_s, zero_v1, zero_v2, zero_v3, zero_b23, zero_b31, zero_b12, zero_p]; ring)
  mul_zero a := by
    apply Cl3.ext <;>
      (dsimp only [mul_s, mul_v1, mul_v2, mul_v3, mul_b23, mul_b31, mul_b12, mul_p,
        zero_s, zero_v1, zero_v2, zero_v3, zero_b23, zero_b31, zero_b12, zero_p]; ring)

/-- Rational scalar multiplication on `Cl3`. -/
def smulRat (q : ℚ) (a : Cl3) : Cl3 :=
  ⟨q * a.s, q * a.v1, q * a.v2, q * a.v3, q * a.b23, q * a.b31, q * a.b12, q * a.p⟩

/-- Embed a rational scalar `q : ℚ` into Grade 0 of `Cl3`. -/
def ofScalar (q : ℚ) : Cl3 := ⟨q, 0, 0, 0, 0, 0, 0, 0⟩

/-- Embed a 3D spatial vector `u = (x, y, z) ∈ ℚ³` into Grade 1 of `Cl3`. -/
def ofVec3 (u : RatVec3) : Cl3 := ⟨0, u.1, u.2.1, u.2.2, 0, 0, 0, 0⟩

/-- Clifford Reversion (`rev`) on `Cl3`: flips Grade 2 bivectors and Grade 3 pseudoscalar. -/
def rev (a : Cl3) : Cl3 :=
  ⟨a.s, a.v1, a.v2, a.v3, -a.b23, -a.b31, -a.b12, -a.p⟩

@[simp]
theorem ofScalar_one : ofScalar 1 = 1 := rfl

theorem smulRat_ofScalar (q r : ℚ) : smulRat q (ofScalar r) = ofScalar (q * r) := by
  apply Cl3.ext <;> simp [smulRat, ofScalar]

theorem smulRat_ofVec3 (q : ℚ) (u : RatVec3) :
    smulRat q (ofVec3 u) = ofVec3 (q * u.1, q * u.2.1, q * u.2.2) := by
  apply Cl3.ext <;> simp [smulRat, ofVec3]

theorem mul_smulRat (a b : Cl3) (q : ℚ) : a * smulRat q b = smulRat q (a * b) := by
  apply Cl3.ext <;>
    (dsimp only [smulRat, mul_s, mul_v1, mul_v2, mul_v3, mul_b23, mul_b31, mul_b12, mul_p];
     ring)

theorem smulRat_mul (q : ℚ) (a b : Cl3) : smulRat q a * b = smulRat q (a * b) := by
  apply Cl3.ext <;>
    (dsimp only [smulRat, mul_s, mul_v1, mul_v2, mul_v3, mul_b23, mul_b31, mul_b12, mul_p];
     ring)

/-- **`i`-Free Rational Pauli Generators `σ₁, σ₂, σ₃` and Central Pseudoscalar `vol3`**. -/
def pauli1 : Cl3 := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
def pauli2 : Cl3 := ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
def pauli3 : Cl3 := ⟨0, 0, 0, 1, 0, 0, 0, 0⟩
def vol3 : Cl3 := ⟨0, 0, 0, 0, 0, 0, 0, 1⟩

/-- Pauli generators square to `+1` and mutually anticommute. -/
theorem pauli_relations :
    pauli1 * pauli1 = 1 ∧ pauli2 * pauli2 = 1 ∧ pauli3 * pauli3 = 1 ∧
    pauli1 * pauli2 + pauli2 * pauli1 = 0 ∧
    pauli2 * pauli3 + pauli3 * pauli2 = 0 ∧
    pauli3 * pauli1 + pauli1 * pauli3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply Cl3.ext <;> norm_num [pauli1, pauli2, pauli3])

/-- **Geometric Origin of Pauli `i`**:
The oriented 3D unit volume element `vol3 = σ₁ σ₂ σ₃` squares to `-1` and **commutes with
every multivector** in `Cl3`! -/
theorem vol3_eq_pauli_prod : pauli1 * pauli2 * pauli3 = vol3 := by
  apply Cl3.ext <;> norm_num [pauli1, pauli2, pauli3, vol3]

@[simp]
theorem vol3_sq : vol3 * vol3 = -1 := by
  apply Cl3.ext <;> norm_num [vol3]

theorem vol3_comm (M : Cl3) : vol3 * M = M * vol3 := by
  apply Cl3.ext <;>
    (dsimp only [vol3, mul_s, mul_v1, mul_v2, mul_v3, mul_b23, mul_b31, mul_b12, mul_p]; ring)

/-- **`i`-Free Pauli Cyclic Multiplication**: `σ₁ σ₂ = I₃ σ₃`, `σ₂ σ₃ = I₃ σ₁`, `σ₃ σ₁ = I₃ σ₂`. -/
theorem pauli_cyclic_mul :
    pauli1 * pauli2 = vol3 * pauli3 ∧
    pauli2 * pauli3 = vol3 * pauli1 ∧
    pauli3 * pauli1 = vol3 * pauli2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (apply Cl3.ext <;> norm_num [pauli1, pauli2, pauli3, vol3])

/-- **3D Fundamental Geometric Product (`u v = u · v + I₃ (u × v)`)**. -/
theorem ofVec3_mul_ofVec3 (u v : RatVec3) :
    ofVec3 u * ofVec3 v = ofScalar (dot3 u v) + vol3 * ofVec3 (cross3 u v) := by
  apply Cl3.ext <;>
    (dsimp only [ofVec3, ofScalar, vol3, dot3, cross3,
      mul_s, mul_v1, mul_v2, mul_v3, mul_b23, mul_b31, mul_b12, mul_p,
      add_s, add_v1, add_v2, add_v3, add_b23, add_b31, add_b12, add_p]; ring)

/-- Reversion anti-automorphism on `Cl3`: `(a * b).rev = b.rev * a.rev`. -/
theorem rev_mul (a b : Cl3) : (a * b).rev = b.rev * a.rev := by
  apply Cl3.ext <;>
    (dsimp only [rev, mul_s, mul_v1, mul_v2, mul_v3, mul_b23, mul_b31, mul_b12, mul_p]; ring)

/-! ### 4. 3D Rational Cayley--Rodrigues Spinor Sandwich (Bloch `SO(3)` Engine) -/

/-- Unnormalized 3D rational half-angle spinor `ψ(τ) = 1 - I₃ τ ∈ Cl3⁺` (`Spin(3)`). -/
def spinor3 (τ : RatVec3) : Cl3 :=
  ⟨1, 0, 0, 0, -τ.1, -τ.2.1, -τ.2.2, 0⟩

/-- Exact rational inverse spinor `ψ(τ)⁻¹ = (1 / (1 + |τ|²)) * ψ̃(τ)` without square roots! -/
def spinor3Inv (τ : RatVec3) : Cl3 :=
  smulRat (1 / (1 + normSq3 τ)) (spinor3 τ).rev

/-- Numerator `(1 - |τ|²)x + 2(τ × x) + 2(τ · x)τ` of 3D Cayley--Rodrigues rotation. -/
def rodriguesNumer (τ x : RatVec3) : RatVec3 :=
  let s := 1 - normSq3 τ
  let d := 2 * dot3 τ x
  let c := cross3 τ x
  (s * x.1 + 2 * c.1 + d * τ.1,
   s * x.2.1 + 2 * c.2.1 + d * τ.2.1,
   s * x.2.2 + 2 * c.2.2 + d * τ.2.2)

/-- **3D Rational Cayley--Rodrigues Rotation `rodriguesCayley τ x ∈ ℚ³`** (Bloch `SO(3)`). -/
def rodriguesCayley (τ x : RatVec3) : RatVec3 :=
  let invD := 1 / (1 + normSq3 τ)
  let num := rodriguesNumer τ x
  (invD * num.1, invD * num.2.1, invD * num.2.2)

theorem spinor3_mul_rev (τ : RatVec3) :
    spinor3 τ * (spinor3 τ).rev = ofScalar (1 + normSq3 τ) := by
  apply Cl3.ext <;>
    (dsimp only [spinor3, rev, ofScalar, normSq3,
      mul_s, mul_v1, mul_v2, mul_v3, mul_b23, mul_b31, mul_b12, mul_p]; ring)

theorem rev_mul_spinor3 (τ : RatVec3) :
    (spinor3 τ).rev * spinor3 τ = ofScalar (1 + normSq3 τ) := by
  apply Cl3.ext <;>
    (dsimp only [spinor3, rev, ofScalar, normSq3,
      mul_s, mul_v1, mul_v2, mul_v3, mul_b23, mul_b31, mul_b12, mul_p]; ring)

@[simp]
theorem spinor3_mul_inv (τ : RatVec3) : spinor3 τ * spinor3Inv τ = 1 := by
  have hd : 1 + normSq3 τ ≠ 0 := one_add_normSq3_ne_zero τ
  unfold spinor3Inv
  rw [mul_smulRat, spinor3_mul_rev, smulRat_ofScalar, one_div_mul_cancel hd, ofScalar_one]

@[simp]
theorem spinor3Inv_mul (τ : RatVec3) : spinor3Inv τ * spinor3 τ = 1 := by
  have hd : 1 + normSq3 τ ≠ 0 := one_add_normSq3_ne_zero τ
  unfold spinor3Inv
  rw [smulRat_mul, rev_mul_spinor3, smulRat_ofScalar, one_div_mul_cancel hd, ofScalar_one]

/-- Denominator-free polynomial 3D spinor sandwich `ψ(τ) x ψ̃(τ)` in `Cl3`. -/
theorem spinor3_poly_sandwich (τ x : RatVec3) :
    spinor3 τ * ofVec3 x * (spinor3 τ).rev = ofVec3 (rodriguesNumer τ x) := by
  apply Cl3.ext <;>
    (dsimp only [spinor3, rev, ofVec3, rodriguesNumer, cross3, dot3, normSq3,
      mul_s, mul_v1, mul_v2, mul_v3, mul_b23, mul_b31, mul_b12, mul_p]; ring)

/-- **3D Spinor--Bloch Sandwich Theorem (`Spin(3) → SO(3)`)**:
Conjugating any 3D spatial vector `ofVec3 x` by the rational Pauli spinor `spinor3 τ`
stays strictly inside Grade 1 (scalar, bivector, and pseudoscalar grades vanish identically!)
and equals `ofVec3 (rodriguesCayley τ x)`. -/
theorem spinor3_sandwich_ofVec3 (τ x : RatVec3) :
    spinor3 τ * ofVec3 x * spinor3Inv τ = ofVec3 (rodriguesCayley τ x) := by
  unfold spinor3Inv rodriguesCayley
  rw [mul_smulRat, spinor3_poly_sandwich, smulRat_ofVec3]

/-- **`Spin(3) → SO(3)` Fermionic Double-Cover Invariance**:
Flipping the Pauli spinor sheet `+ψ ↦ -ψ` leaves the 3D spatial observable invariant! -/
theorem spinor3_double_cover_invariance (τ : RatVec3) (M : Cl3) :
    (-spinor3 τ) * M * (-spinor3Inv τ) = spinor3 τ * M * spinor3Inv τ := by
  rw [neg_mul, mul_neg, neg_mul, neg_neg]

/-- **Exact Zero-Drift 3D Bloch Norm Conservation**:
`|rodriguesCayley τ x|² = |x|²` holds identically over `ℚ` for all `τ, x ∈ ℚ³`! -/
@[simp]
theorem normSq3_rodriguesCayley (τ x : RatVec3) :
    normSq3 (rodriguesCayley τ x) = normSq3 x := by
  have hd : 1 + normSq3 τ ≠ 0 := one_add_normSq3_ne_zero τ
  have hnum : normSq3 (rodriguesNumer τ x) = (1 + normSq3 τ) ^ 2 * normSq3 x := by
    unfold rodriguesNumer cross3 dot3 normSq3
    dsimp only
    ring
  unfold rodriguesCayley
  dsimp only
  rw [normSq3_scale, hnum, ← mul_assoc, ← mul_pow, one_div_mul_cancel hd, one_pow, one_mul]

end Cl3

end Clifford

end ConstructiveContinuum
