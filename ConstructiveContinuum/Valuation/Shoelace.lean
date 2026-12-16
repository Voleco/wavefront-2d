/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Rational Exterior Wedge Product, Shoelace Operator, and Cayley Rotors

File path: `ConstructiveContinuum/Valuation/Shoelace.lean`

This file formalizes Section 4.2 of the manuscript strictly over `ℚ × ℚ` without `ℝ`, `ℂ`, or `i`:
1. **2D Exterior Wedge Product**: `wedge P Q = P.1 * Q.2 - P.2 * Q.1` (`det [P, Q]`).
2. **Planar `90°` Rotation & Planar Multiplication**: `rot90 (U, V) = (-V, U)` and `planarMul`,
   satisfying exact wedge invariance `wedge (rot90 P) (rot90 Q) = wedge P Q`.
3. **Polygonal Shoelace Operator**: `shoelaceArea` computing exact rational sector areas `∈ ℚ`.
4. **Cayley Rational Rotors**: `cayleyRotor τ = ((1 - τ²)/(1 + τ²), 2τ/(1 + τ²))`, satisfying
   exact unit norm `(R₁ τ).1² + (R₁ τ).2² = 1` for every `τ : ℚ`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Valuation

/-- Rational planar point `(X, Y) ∈ ℚ × ℚ` (completely `i`-free). -/
abbrev RatPoint : Type := ℚ × ℚ

/-- Canonical 2D exterior wedge product `(X₁, Y₁) ∧ (X₂, Y₂) = X₁ Y₂ - X₂ Y₁ ∈ ℚ`. -/
def wedge (P Q : RatPoint) : ℚ :=
  P.1 * Q.2 - Q.1 * P.2

/-- Elementary oriented triangle area from the origin: `(1/2) * (P ∧ Q)`. -/
def sectorStep (P Q : RatPoint) : ℚ :=
  (1 / 2 : ℚ) * wedge P Q

/-- Planar `90°` counterclockwise rotation `(U, V) ↦ (-V, U)` induced by `sympJ`. -/
def rot90 (P : RatPoint) : RatPoint :=
  (-P.2, P.1)

/-- Planar complex-isomorphic multiplication `(U₁, V₁) ×_{ℚ²} (U₂, V₂)` without `i`. -/
def planarMul (P Q : RatPoint) : RatPoint :=
  (P.1 * Q.1 - P.2 * Q.2, P.1 * Q.2 + P.2 * Q.1)

/-- Squared Euclidean norm `U² + V² ∈ ℚ`. -/
def normSq (P : RatPoint) : ℚ :=
  P.1 ^ 2 + P.2 ^ 2

@[simp]
theorem wedge_self (P : RatPoint) : wedge P P = 0 := by
  unfold wedge
  ring

theorem wedge_skew (P Q : RatPoint) : wedge P Q = -wedge Q P := by
  unfold wedge
  ring

/-- `rot90` preserves the exterior wedge product (`det` of rotation is `+1`). -/
@[simp]
theorem wedge_rot90 (P Q : RatPoint) : wedge (rot90 P) (rot90 Q) = wedge P Q := by
  unfold wedge rot90
  ring

@[simp]
theorem rot90_rot90 (P : RatPoint) : rot90 (rot90 P) = (-P.1, -P.2) := by
  unfold rot90
  simp

theorem planarMul_comm (P Q : RatPoint) : planarMul P Q = planarMul Q P := by
  unfold planarMul
  ext <;> ring

theorem planarMul_assoc (P Q R : RatPoint) :
    planarMul (planarMul P Q) R = planarMul P (planarMul Q R) := by
  unfold planarMul
  ext <;> ring

@[simp]
theorem planarMul_one_left (P : RatPoint) : planarMul (1, 0) P = P := by
  unfold planarMul
  ext <;> ring

@[simp]
theorem planarMul_one_right (P : RatPoint) : planarMul P (1, 0) = P := by
  unfold planarMul
  ext <;> ring

/-- Multiplying by `(0, 1)` coincides identically with `rot90`. -/
theorem planarMul_I_left (P : RatPoint) : planarMul (0, 1) P = rot90 P := by
  unfold planarMul rot90
  ext <;> ring

/-- Brahmagupta--Fibonacci norm multiplicativity: `|P × Q|² = |P|² |Q|²`. -/
theorem normSq_planarMul (P Q : RatPoint) :
    normSq (planarMul P Q) = normSq P * normSq Q := by
  unfold normSq planarMul
  ring

/-! ### Polygonal Shoelace Area Operator -/

/-- Sum of exterior wedge products along a polygonal chain `[Q₀, Q₁, ..., Qₘ]`. -/
def chainWedgeSum : List RatPoint → ℚ
  | [] => 0
  | [_] => 0
  | P :: Q :: rest => wedge P Q + chainWedgeSum (Q :: rest)

/-- **The Shoelace Operator `𝒜(Γ)`** (Equation 6 of the manuscript):
Oriented sector area swept from the origin along a rational polygonal chain `Γ`. -/
def shoelaceArea (Γ : List RatPoint) : ℚ :=
  (1 / 2 : ℚ) * chainWedgeSum Γ

@[simp]
theorem shoelaceArea_nil : shoelaceArea [] = 0 := by
  simp [shoelaceArea, chainWedgeSum]

@[simp]
theorem shoelaceArea_singleton (P : RatPoint) : shoelaceArea [P] = 0 := by
  simp [shoelaceArea, chainWedgeSum]

theorem shoelaceArea_pair (P Q : RatPoint) : shoelaceArea [P, Q] = sectorStep P Q := by
  simp [shoelaceArea, chainWedgeSum, sectorStep]

/-- Rotating an entire polygonal chain by `90°` leaves its Shoelace area strictly invariant. -/
theorem chainWedgeSum_map_rot90 (Γ : List RatPoint) :
    chainWedgeSum (Γ.map rot90) = chainWedgeSum Γ := by
  induction Γ with
  | nil => rfl
  | cons P tl ih =>
    cases tl with
    | nil => rfl
    | cons Q rest =>
      simp only [List.map_cons, chainWedgeSum, wedge_rot90]
      rw [List.map_cons] at ih
      rw [ih]

theorem shoelaceArea_map_rot90 (Γ : List RatPoint) :
    shoelaceArea (Γ.map rot90) = shoelaceArea Γ := by
  unfold shoelaceArea
  rw [chainWedgeSum_map_rot90]

/-- Indexed Shoelace sum for a parametrized curve `f : ℕ → RatPoint` over `k = a, ..., a + n - 1`:
computes `(1/2) * ∑_{j=0}^{n-1} wedge (f (a + j)) (f (a + j + 1))`. -/
def shoelaceRange (f : ℕ → RatPoint) (a n : ℕ) : ℚ :=
  (Finset.range n).sum fun j => sectorStep (f (a + j)) (f (a + j + 1))

/-! ### Cayley Rational Rotors -/

theorem one_add_sq_pos (τ : ℚ) : 0 < 1 + τ ^ 2 := by
  positivity

theorem one_add_sq_ne_zero (τ : ℚ) : 1 + τ ^ 2 ≠ 0 :=
  ne_of_gt (one_add_sq_pos τ)

/-- **Cayley Rational Rotor `R₁(τ)`** (Equation 8 of the manuscript):
`R₁(τ) = ((1 - τ²)/(1 + τ²), 2τ/(1 + τ²)) ∈ ℚ²`. -/
def cayleyRotor (τ : ℚ) : RatPoint :=
  ((1 - τ ^ 2) / (1 + τ ^ 2), (2 * τ) / (1 + τ ^ 2))

@[simp]
theorem cayleyRotor_zero : cayleyRotor 0 = (1, 0) := by
  unfold cayleyRotor
  norm_num

@[simp]
theorem cayleyRotor_one : cayleyRotor 1 = (0, 1) := by
  unfold cayleyRotor
  norm_num

/-- **Exact Unit-Circle Identity**: Every Cayley rotor lies strictly on `X² + Y² = 1`
with zero floating-point or truncation drift. -/
@[simp]
theorem normSq_cayleyRotor (τ : ℚ) : normSq (cayleyRotor τ) = 1 := by
  unfold normSq cayleyRotor
  have hne : 1 + τ ^ 2 ≠ 0 := one_add_sq_ne_zero τ
  field_simp [hne]
  ring

/-- Exact wedge product between two Cayley rotors `R₁(τ₁)` and `R₁(τ₂)`:
`R₁(τ₁) ∧ R₁(τ₂) = 2(τ₂ - τ₁)(1 + τ₁ τ₂) / ((1 + τ₁²)(1 + τ₂²))`. -/
theorem wedge_cayleyRotor (τ₁ τ₂ : ℚ) :
    wedge (cayleyRotor τ₁) (cayleyRotor τ₂) =
      2 * (τ₂ - τ₁) * (1 + τ₁ * τ₂) / ((1 + τ₁ ^ 2) * (1 + τ₂ ^ 2)) := by
  unfold wedge cayleyRotor
  have h1 : 1 + τ₁ ^ 2 ≠ 0 := one_add_sq_ne_zero τ₁
  have h2 : 1 + τ₂ ^ 2 ≠ 0 := one_add_sq_ne_zero τ₂
  field_simp [h1, h2]
  ring

end Valuation

end ConstructiveContinuum
