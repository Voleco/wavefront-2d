/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Rational Exterior Wedge Product, Shoelace Operator, and Cayley Rotors

File path: `ConstructiveContinuum/Valuation/Shoelace.lean`

This file formalizes Section 4.2 of the manuscript strictly over `ℚ × ℚ` without `ℝ`, `ℂ`, `i`,
or `Classical.choice`:
1. **2D Exterior Wedge Product**: `wedge P Q = P.1 * Q.2 - Q.1 * P.2` (`det [P, Q]`).
2. **Planar `90°` Rotation & Planar Multiplication**: `rot90 (U, V) = (-V, U)` and `planarMul`,
   satisfying exact wedge invariance `wedge (rot90 P) (rot90 Q) = wedge P Q`.
3. **Polygonal Shoelace Operator**: `shoelaceArea` computing exact rational sector areas `∈ ℚ`.
4. **Cayley Rational Rotors**: `cayleyRotor τ = ((1 - τ²)/(1 + τ²), 2τ/(1 + τ²))`, satisfying
   exact unit norm `(R₁ τ).1² + (R₁ τ).2² = 1` for every `τ : ℚ`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Valuation

/-! ### Constructive Choice-Free Rational Fraction & Order Helpers -/

/-- Choice-free right cancellation of non-zero rational factors using only `Field ℚ` axioms. -/
theorem rat_mul_right_cancel {x y b : ℚ} (hb : b ≠ 0) (h : x * b = y * b) : x = y := by
  calc
    x = x * (b * b⁻¹) := by rw [mul_inv_cancel₀ hb, mul_one]
    _ = (x * b) * b⁻¹ := (mul_assoc x b b⁻¹).symm
    _ = (y * b) * b⁻¹ := by rw [h]
    _ = y * (b * b⁻¹) := mul_assoc y b b⁻¹
    _ = y := by rw [mul_inv_cancel₀ hb, mul_one]

/-- Choice-free `(a / b) * b = a` for `b ≠ 0`. -/
theorem rat_div_mul_cancel {a b : ℚ} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [div_eq_mul_inv, mul_assoc, mul_comm b⁻¹ b, mul_inv_cancel₀ hb, mul_one]

/-- Choice-free `c = a / b` from `c * b = a` for `b ≠ 0`. -/
theorem rat_eq_div_of_mul_eq {a b c : ℚ} (hb : b ≠ 0) (h : c * b = a) : c = a / b := by
  rw [div_eq_mul_inv, ← h, mul_assoc, mul_inv_cancel₀ hb, mul_one]

/-- Choice-free product of non-zero rationals is non-zero. -/
theorem rat_mul_ne_zero {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  apply ha
  apply rat_mul_right_cancel hb
  rw [hab, zero_mul]

/-- Choice-free square of a non-zero rational is non-zero. -/
theorem rat_sq_ne_zero {a : ℚ} (ha : a ≠ 0) : a ^ 2 ≠ 0 := by
  have hsq : a ^ 2 = a * a := by ring
  rw [hsq]
  exact rat_mul_ne_zero ha ha

/-- Choice-free cross-multiplication criterion `a * d = c * b → a / b = c / d`
(avoiding `field_simp` and classical `GroupWithZero` case splits). -/
theorem rat_div_eq_div {a b c d : ℚ} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) :
    a / b = c / d := by
  apply rat_mul_right_cancel hd
  apply rat_mul_right_cancel hb
  have hcomm : ∀ u d' b' : ℚ, u * d' * b' = u * b' * d' := fun u d' b' => by ring
  rw [hcomm (a / b) d b, rat_div_mul_cancel hb, h, rat_div_mul_cancel hd]

theorem rat_div_self {d : ℚ} (hd : d ≠ 0) : d / d = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel₀ hd]

theorem rat_add_div {a b d : ℚ} (hd : d ≠ 0) : a / d + b / d = (a + b) / d := by
  apply rat_eq_div_of_mul_eq hd
  rw [add_mul, rat_div_mul_cancel hd, rat_div_mul_cancel hd]

theorem rat_sub_div {a b d : ℚ} (hd : d ≠ 0) : a / d - b / d = (a - b) / d := by
  apply rat_eq_div_of_mul_eq hd
  rw [sub_mul, rat_div_mul_cancel hd, rat_div_mul_cancel hd]

theorem rat_div_mul_div {a b c d : ℚ} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply rat_eq_div_of_mul_eq (rat_mul_ne_zero hb hd)
  have h4 : ∀ u v b' d' : ℚ, (u * v) * (b' * d') = (u * b') * (v * d') :=
    fun u v b' d' => by ring
  rw [h4 (a / b) (c / d) b d, rat_div_mul_cancel hb, rat_div_mul_cancel hd]

theorem rat_div_sq {a b : ℚ} (hb : b ≠ 0) : (a / b) ^ 2 = a ^ 2 / b ^ 2 := by
  apply rat_eq_div_of_mul_eq (rat_sq_ne_zero hb)
  have hsq : ∀ u b' : ℚ, u ^ 2 * b' ^ 2 = (u * b') ^ 2 := fun u b' => by ring
  rw [hsq (a / b) b, rat_div_mul_cancel hb]

/-- Choice-free non-negativity of rational squares `0 ≤ a ^ 2` via decidable `le_total`. -/
theorem rat_sq_nonneg (a : ℚ) : 0 ≤ a ^ 2 := by
  have hsq : a ^ 2 = a * a := by ring
  rw [hsq]
  rcases le_total 0 a with h | h
  · exact mul_nonneg h h
  · have hneg : 0 ≤ -a := neg_nonneg.mpr h
    have hm : (-a) * (-a) = a * a := by ring
    rw [← hm]
    exact mul_nonneg hneg hneg

/-- Choice-free positivity of `b⁻¹` for `0 < b` on `ℚ`. -/
theorem rat_inv_pos {b : ℚ} (hb : 0 < b) : 0 < b⁻¹ := by
  rcases lt_trichotomy 0 b⁻¹ with hpos | hzero | hneg
  · exact hpos
  · exfalso
    have h1 : b * b⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hb)
    rw [← hzero, mul_zero] at h1
    exact zero_ne_one h1
  · exfalso
    have hmul : b * b⁻¹ < b * 0 := mul_lt_mul_of_pos_left hneg hb
    rw [mul_inv_cancel₀ (ne_of_gt hb), mul_zero] at hmul
    exact absurd (lt_trans zero_lt_one hmul) (lt_irrefl 0)

theorem rat_div_pos {a b : ℚ} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [div_eq_mul_inv]
  exact mul_pos ha (rat_inv_pos hb)

theorem rat_pow_pos {a : ℚ} (ha : 0 < a) (n : ℕ) : 0 < a ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact zero_lt_one
  | succ k ih =>
    rw [pow_succ]
    exact mul_pos ih ha

/-! ### Planar Operations and Exterior Wedge Product -/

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

@[simp]
theorem chainWedgeSum_nil : chainWedgeSum [] = 0 := rfl

@[simp]
theorem chainWedgeSum_singleton (P : RatPoint) : chainWedgeSum [P] = 0 := rfl

@[simp]
theorem chainWedgeSum_cons_cons (P Q : RatPoint) (rest : List RatPoint) :
    chainWedgeSum (P :: Q :: rest) = wedge P Q + chainWedgeSum (Q :: rest) := rfl

/-- **The Shoelace Operator `𝒜(Γ)`** (Equation 6 of the manuscript):
Oriented sector area swept from the origin along a rational polygonal chain `Γ`. -/
def shoelaceArea (Γ : List RatPoint) : ℚ :=
  (1 / 2 : ℚ) * chainWedgeSum Γ

@[simp]
theorem shoelaceArea_nil : shoelaceArea [] = 0 := by
  unfold shoelaceArea
  rw [chainWedgeSum_nil, mul_zero]

@[simp]
theorem shoelaceArea_singleton (P : RatPoint) : shoelaceArea [P] = 0 := by
  unfold shoelaceArea
  rw [chainWedgeSum_singleton, mul_zero]

theorem shoelaceArea_pair (P Q : RatPoint) : shoelaceArea [P, Q] = sectorStep P Q := by
  unfold shoelaceArea sectorStep
  rw [chainWedgeSum_cons_cons, chainWedgeSum_singleton, add_zero]

/-- Rotating an entire polygonal chain by `90°` leaves its Shoelace area strictly invariant. -/
theorem chainWedgeSum_map_rot90 (Γ : List RatPoint) :
    chainWedgeSum (Γ.map rot90) = chainWedgeSum Γ := by
  induction Γ with
  | nil => rfl
  | cons P tl ih =>
    cases tl with
    | nil => rfl
    | cons Q rest =>
      simp only [List.map_cons, chainWedgeSum_cons_cons, wedge_rot90]
      rw [List.map_cons] at ih
      rw [ih]

theorem shoelaceArea_map_rot90 (Γ : List RatPoint) :
    shoelaceArea (Γ.map rot90) = shoelaceArea Γ := by
  unfold shoelaceArea
  rw [chainWedgeSum_map_rot90]

/-- Indexed Shoelace sum for a parametrized curve `f : ℕ → RatPoint` over `k = a, ..., a + n - 1`:
computes `∑_{j=0}^{n-1} sectorStep (f (a + j)) (f (a + j + 1))`. -/
def shoelaceRange (f : ℕ → RatPoint) (a n : ℕ) : ℚ :=
  (Finset.range n).sum fun j => sectorStep (f (a + j)) (f (a + j + 1))

/-! ### Cayley Rational Rotors -/

theorem one_add_sq_pos (τ : ℚ) : 0 < 1 + τ ^ 2 :=
  add_pos_of_pos_of_nonneg zero_lt_one (rat_sq_nonneg τ)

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
  have hd : 1 + τ ^ 2 ≠ 0 := one_add_sq_ne_zero τ
  have hd2 : (1 + τ ^ 2) ^ 2 ≠ 0 := rat_sq_ne_zero hd
  change ((1 - τ ^ 2) / (1 + τ ^ 2)) ^ 2 + ((2 * τ) / (1 + τ ^ 2)) ^ 2 = 1
  rw [rat_div_sq hd, rat_div_sq hd, rat_add_div hd2]
  have hnum : (1 - τ ^ 2) ^ 2 + (2 * τ) ^ 2 = (1 + τ ^ 2) ^ 2 := by ring
  rw [hnum]
  exact rat_div_self hd2

/-- Exact wedge product between two Cayley rotors `R₁(τ₁)` and `R₁(τ₂)`:
`R₁(τ₁) ∧ R₁(τ₂) = 2(τ₂ - τ₁)(1 + τ₁ τ₂) / ((1 + τ₁²)(1 + τ₂²))`. -/
theorem wedge_cayleyRotor (τ₁ τ₂ : ℚ) :
    wedge (cayleyRotor τ₁) (cayleyRotor τ₂) =
      2 * (τ₂ - τ₁) * (1 + τ₁ * τ₂) / ((1 + τ₁ ^ 2) * (1 + τ₂ ^ 2)) := by
  unfold wedge cayleyRotor
  have h1 : 1 + τ₁ ^ 2 ≠ 0 := one_add_sq_ne_zero τ₁
  have h2 : 1 + τ₂ ^ 2 ≠ 0 := one_add_sq_ne_zero τ₂
  have h12 : (1 + τ₁ ^ 2) * (1 + τ₂ ^ 2) ≠ 0 := rat_mul_ne_zero h1 h2
  change ((1 - τ₁ ^ 2) / (1 + τ₁ ^ 2)) * ((2 * τ₂) / (1 + τ₂ ^ 2)) -
      ((1 - τ₂ ^ 2) / (1 + τ₂ ^ 2)) * ((2 * τ₁) / (1 + τ₁ ^ 2)) = _
  have hswap : ((1 - τ₂ ^ 2) / (1 + τ₂ ^ 2)) * ((2 * τ₁) / (1 + τ₁ ^ 2)) =
      ((2 * τ₁) / (1 + τ₁ ^ 2)) * ((1 - τ₂ ^ 2) / (1 + τ₂ ^ 2)) := mul_comm _ _
  rw [hswap, rat_div_mul_div h1 h2, rat_div_mul_div h1 h2, rat_sub_div h12]
  congr 1
  ring

end Valuation

end ConstructiveContinuum
