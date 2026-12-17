/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Valuation.PreLimitField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational Cayley Rotors, Projective Circle Group Law, and Discrete Trigonometry (`CayleyRotor`)

File path: `ConstructiveContinuum/Clifford/CayleyRotor.lean`

This file builds the 1D/2D kinematic foundation of the `Clifford/` layer strictly over `ℚ`
(100% computable via `#eval`, free of `Real`, `Complex`, `i`, and `Classical.choice`):
1. **`*-Field` API on `RatComplex`**: Conjugation `conj`, rational norm squared `normSq`,
   and the native symplectic unit `sympUnit = ⟨0, 1⟩` (`J² = -1`, `J† = -J`).
2. **Projective & Affine Cayley Rotors (`projRotor`, `rotorComplex`)**:
   * Covers all of `S¹(ℚ)` including the half-turn south pole `projRotor 1 0 = -1`;
   * Exact projective group law `projRotor_mul` and affine tangent addition `rotorComplex_mul`;
   * Exact 1D operator Cayley identity: `rotorComplex (∓τ) = (1 ∓ τ J)(1 ± τ J)⁻¹`.
3. **Budget-Compounded Discrete Trigonometry (`expRotorB`, `cosB`, `sinB`)**:
   * Exact Pythagorean conservation `(cosB B τ)² + (sinB B τ)² = 1` for **every** `B : ℕ`, `τ : ℚ`;
   * Exact parity (`cosB` even, `sinB` odd) and time-reversal invertibility;
   * Exact zero-drift unitarity across arbitrary integer steps `k : ℤ` (`normSq_actPoint_zpow`).
-/

@[expose] public section

namespace ConstructiveContinuum

/-! ### 1. `*-Field` Conjugation, Norm, and Symplectic Unit on `RatComplex` -/

namespace Valuation.RatComplex

/-- Embed a rational scalar `q : ℚ` onto the real/radial axis `⟨q, 0⟩`. -/
def ofRat (q : ℚ) : RatComplex := ⟨q, 0⟩

/-- Native `i`-free symplectic unit `J = ⟨0, 1⟩` representing a `90°` planar turn. -/
def sympUnit : RatComplex := ⟨0, 1⟩

/-- Star-conjugation `(u, v)† = (u, -v)` on `RatComplex`. -/
def conj (z : RatComplex) : RatComplex := ⟨z.re, -z.im⟩

/-- Rational squared Euclidean norm `|z|² = u² + v² ∈ ℚ`. -/
def normSq (z : RatComplex) : ℚ := z.re ^ 2 + z.im ^ 2

@[simp] theorem ofRat_re (q : ℚ) : (ofRat q).re = q := rfl
@[simp] theorem ofRat_im (q : ℚ) : (ofRat q).im = 0 := rfl
@[simp] theorem sympUnit_re : sympUnit.re = 0 := rfl
@[simp] theorem sympUnit_im : sympUnit.im = 1 := rfl
@[simp] theorem conj_re (z : RatComplex) : z.conj.re = z.re := rfl
@[simp] theorem conj_im (z : RatComplex) : z.conj.im = -z.im := rfl

@[simp]
theorem ofRat_zero : ofRat 0 = 0 := rfl

@[simp]
theorem ofRat_one : ofRat 1 = 1 := rfl

theorem ofRat_add (a b : ℚ) : ofRat (a + b) = ofRat a + ofRat b := by
  ext <;> simp

theorem ofRat_neg (a : ℚ) : ofRat (-a) = -ofRat a := by
  ext <;> simp

theorem ofRat_mul (a b : ℚ) : ofRat (a * b) = ofRat a * ofRat b := by
  ext <;> simp

/-- `J² = -1` in `RatComplex`. -/
@[simp]
theorem sympUnit_sq : sympUnit ^ 2 = -1 := by
  rw [sq]
  ext <;> norm_num [sympUnit]

/-- `J` is strictly skew-Hermitian: `J† = -J`. -/
@[simp]
theorem conj_sympUnit : sympUnit.conj = -sympUnit := by
  ext <;> simp

@[simp]
theorem conj_conj (z : RatComplex) : z.conj.conj = z := by
  ext <;> simp

@[simp]
theorem conj_zero : (0 : RatComplex).conj = 0 := by
  ext <;> simp

@[simp]
theorem conj_one : (1 : RatComplex).conj = 1 := by
  ext <;> simp

@[simp]
theorem conj_ofRat (q : ℚ) : (ofRat q).conj = ofRat q := by
  ext <;> simp

theorem conj_add (z w : RatComplex) : (z + w).conj = z.conj + w.conj := by
  ext
  · rfl
  · dsimp only [conj_im, add_im]
    ring

theorem conj_neg (z : RatComplex) : (-z).conj = -z.conj := by
  ext <;> simp

theorem conj_sub (z w : RatComplex) : (z - w).conj = z.conj - w.conj := by
  ext
  · rfl
  · dsimp only [conj_im, sub_im]
    ring

theorem conj_mul (z w : RatComplex) : (z * w).conj = z.conj * w.conj := by
  ext
  · dsimp only [conj_re, mul_re, conj_im]
    ring
  · dsimp only [conj_im, mul_im, conj_re]
    ring

theorem conj_pow (z : RatComplex) (n : ℕ) : (z ^ n).conj = z.conj ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, conj_mul, ih]

/-- `z * z† = ofRat (|z|²)`. -/
theorem mul_conj (z : RatComplex) : z * z.conj = ofRat z.normSq := by
  unfold normSq ofRat
  ext
  · dsimp only [mul_re, conj_re, conj_im]
    ring
  · dsimp only [mul_im, conj_re, conj_im]
    ring

/-- `z† * z = ofRat (|z|²)`. -/
theorem conj_mul_self (z : RatComplex) : z.conj * z = ofRat z.normSq := by
  rw [mul_comm, mul_conj]

/-- Twice the real part equals `z + z†`: `(z + z†).re = 2 * z.re` and `(z + z†).im = 0`. -/
theorem add_conj_eq (z : RatComplex) : z + z.conj = ofRat (2 * z.re) := by
  unfold ofRat
  ext
  · dsimp only [add_re, conj_re]
    ring
  · dsimp only [add_im, conj_im]
    ring

@[simp]
theorem normSq_zero : (0 : RatComplex).normSq = 0 := by
  simp [normSq]

@[simp]
theorem normSq_one : (1 : RatComplex).normSq = 1 := by
  simp [normSq]

@[simp]
theorem normSq_sympUnit : sympUnit.normSq = 1 := by
  norm_num [normSq, sympUnit]

@[simp]
theorem normSq_conj (z : RatComplex) : z.conj.normSq = z.normSq := by
  unfold normSq
  simp

@[simp]
theorem normSq_neg (z : RatComplex) : (-z).normSq = z.normSq := by
  unfold normSq
  simp

theorem normSq_nonneg (z : RatComplex) : 0 ≤ z.normSq := by
  unfold normSq
  positivity

theorem normSq_eq_zero_iff {z : RatComplex} : z.normSq = 0 ↔ z = 0 := by
  constructor
  · intro h0
    by_contra hne
    have hpos : 0 < z.normSq := normSq_pos_of_ne_zero hne
    linarith
  · rintro rfl
    exact normSq_zero

theorem normSq_mul (z w : RatComplex) : (z * w).normSq = z.normSq * w.normSq := by
  unfold normSq
  simp only [mul_re, mul_im]
  ring

theorem normSq_pow (z : RatComplex) (n : ℕ) : (z ^ n).normSq = z.normSq ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, normSq_mul, ih]

/-- For any unit-norm element `z.normSq = 1`, its field inverse coincides with `z.conj`! -/
theorem inv_eq_conj_of_normSq_eq_one {z : RatComplex} (hz : z.normSq = 1) :
    z⁻¹ = z.conj := by
  have hd : z.re ^ 2 + z.im ^ 2 = 1 := hz
  ext
  · rw [inv_re, conj_re, hd, div_one]
  · rw [inv_im, conj_im, hd, div_one]

/-- Unit-norm elements remain strictly on the unit circle under all integer powers `k : ℤ`. -/
theorem normSq_zpow_of_normSq_eq_one {z : RatComplex} (hz : z.normSq = 1) (k : ℤ) :
    (z ^ k).normSq = 1 := by
  cases k with
  | ofNat n =>
    change (z ^ (n : ℤ)).normSq = 1
    rw [zpow_natCast, normSq_pow, hz, one_pow]
  | negSucc n =>
    have hpow1 : (z ^ (n + 1)).normSq = 1 := by rw [normSq_pow, hz, one_pow]
    rw [zpow_negSucc, inv_eq_conj_of_normSq_eq_one hpow1, normSq_conj, hpow1]

theorem conj_zpow_of_normSq_eq_one {z : RatComplex} (hz : z.normSq = 1) (k : ℤ) :
    (z ^ k).conj = z ^ (-k) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => simp
    | succ m =>
      have hpow1 : (z ^ (m + 1)).normSq = 1 := by rw [normSq_pow, hz, one_pow]
      change (z ^ (m + 1)).conj = z ^ (Int.negSucc m)
      rw [zpow_negSucc, inv_eq_conj_of_normSq_eq_one hpow1]
  | negSucc n =>
    have hpow1 : (z ^ (n + 1)).normSq = 1 := by rw [normSq_pow, hz, one_pow]
    have hneg : -(Int.negSucc n) = ((n + 1 : ℕ) : ℤ) := rfl
    rw [hneg, zpow_natCast, zpow_negSucc,
        inv_eq_conj_of_normSq_eq_one hpow1, conj_conj]

end Valuation.RatComplex

/-! ### 2. Projective & Affine Cayley Rotors and Exact 1D Operator Identity -/

namespace Clifford

open Valuation Valuation.RatComplex

/-- **Homogeneous Projective Cayley Rotor `projRotor a b`** (`[b : a] ∈ ℙ¹(ℚ) ≅ S¹(ℚ)`):
Maps `(a, b) ≠ (0, 0)` onto `((b² - a²)/(b² + a²), 2ab/(b² + a²))`, smoothly including
the `180°` half-turn south pole `(-1, 0)` at `(a, b) = (1, 0)`. -/
def projRotor (a b : ℚ) : RatComplex :=
  ⟨(b ^ 2 - a ^ 2) / (b ^ 2 + a ^ 2), (2 * a * b) / (b ^ 2 + a ^ 2)⟩

/-- **Affine Cayley Rotor `rotorComplex τ`** in `RatComplex`:
`R₁(τ) = ((1 - τ²)/(1 + τ²), 2τ/(1 + τ²))`. -/
def rotorComplex (τ : ℚ) : RatComplex :=
  RatComplex.ofPoint (cayleyRotor τ)

theorem sq_add_sq_pos_of_ne {a b : ℚ} (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < b ^ 2 + a ^ 2 := by
  rcases hab with ha | hb
  · linarith [sq_pos_of_ne_zero ha, sq_nonneg b]
  · linarith [sq_nonneg a, sq_pos_of_ne_zero hb]

/-- Every non-zero homogeneous pair `(a, b)` maps strictly onto the unit circle `|z|² = 1`. -/
theorem normSq_projRotor {a b : ℚ} (hab : a ≠ 0 ∨ b ≠ 0) :
    (projRotor a b).normSq = 1 := by
  have hd : b ^ 2 + a ^ 2 ≠ 0 := ne_of_gt (sq_add_sq_pos_of_ne hab)
  unfold RatComplex.normSq projRotor
  dsimp only
  field_simp [hd]
  ring

/-- At `(a, b) = (1, 0)`, `projRotor` hits the exact half-turn pole `-1 = ⟨-1, 0⟩`. -/
@[simp]
theorem projRotor_south_pole : projRotor 1 0 = -1 := by
  unfold projRotor
  ext <;> norm_num

/-- Whenever `b ≠ 0`, `projRotor a b` coincides with the affine rotor `rotorComplex (a / b)`. -/
theorem projRotor_eq_rotorComplex {a b : ℚ} (hb : b ≠ 0) :
    projRotor a b = rotorComplex (a / b) := by
  have hd1 : b ^ 2 + a ^ 2 ≠ 0 := ne_of_gt (sq_add_sq_pos_of_ne (Or.inr hb))
  have hd2 : 1 + (a / b) ^ 2 ≠ 0 := one_add_sq_ne_zero (a / b)
  unfold projRotor rotorComplex cayleyRotor RatComplex.ofPoint
  ext
  · dsimp only
    rw [div_eq_div_iff hd1 hd2]
    field_simp [hb]
  · dsimp only
    rw [div_eq_div_iff hd1 hd2]
    field_simp [hb]

/-- **Singularity-Free Projective Rotor Group Law**:
For any non-zero `(a₁, b₁)` and `(a₂, b₂)`, multiplying their rotors corresponds to exact
rational bilinear composition `(a₁ b₂ + b₁ a₂, b₁ b₂ - a₁ a₂)` with zero pole restrictions! -/
theorem projRotor_mul {a₁ b₁ a₂ b₂ : ℚ}
    (h₁ : a₁ ≠ 0 ∨ b₁ ≠ 0) (h₂ : a₂ ≠ 0 ∨ b₂ ≠ 0) :
    projRotor a₁ b₁ * projRotor a₂ b₂ =
      projRotor (a₁ * b₂ + b₁ * a₂) (b₁ * b₂ - a₁ * a₂) := by
  have hd1 : b₁ ^ 2 + a₁ ^ 2 ≠ 0 := ne_of_gt (sq_add_sq_pos_of_ne h₁)
  have hd2 : b₂ ^ 2 + a₂ ^ 2 ≠ 0 := ne_of_gt (sq_add_sq_pos_of_ne h₂)
  have hbf : (b₁ * b₂ - a₁ * a₂) ^ 2 + (a₁ * b₂ + b₁ * a₂) ^ 2 =
      (b₁ ^ 2 + a₁ ^ 2) * (b₂ ^ 2 + a₂ ^ 2) := by ring
  unfold projRotor
  ext
  · rw [mul_re]
    dsimp only
    rw [hbf]
    field_simp [hd1, hd2]
    ring
  · rw [mul_im]
    dsimp only
    rw [hbf]
    field_simp [hd1, hd2]
    ring

@[simp]
theorem rotorComplex_zero : rotorComplex 0 = 1 := by
  unfold rotorComplex
  rw [cayleyRotor_zero]
  rfl

@[simp]
theorem rotorComplex_one : rotorComplex 1 = sympUnit := by
  unfold rotorComplex
  rw [cayleyRotor_one]
  rfl

/-- **Exact Unit-Norm Conservation**: `|rotorComplex τ|² = 1` for every `τ : ℚ`. -/
@[simp]
theorem normSq_rotorComplex (τ : ℚ) : (rotorComplex τ).normSq = 1 :=
  Valuation.normSq_cayleyRotor τ

/-- Negating the step parameter `τ ↦ -τ` conjugates the rotor:
`rotorComplex (-τ) = (rotorComplex τ)†`. -/
theorem rotorComplex_neg (τ : ℚ) : rotorComplex (-τ) = (rotorComplex τ).conj := by
  have hsq : (-τ) ^ 2 = τ ^ 2 := by ring
  unfold rotorComplex cayleyRotor RatComplex.ofPoint RatComplex.conj
  ext
  · dsimp only
    rw [hsq]
  · dsimp only
    rw [hsq]
    ring

/-- Exact inverse law: `(rotorComplex τ)⁻¹ = rotorComplex (-τ)`. -/
@[simp]
theorem inv_rotorComplex (τ : ℚ) : (rotorComplex τ)⁻¹ = rotorComplex (-τ) := by
  rw [inv_eq_conj_of_normSq_eq_one (normSq_rotorComplex τ), rotorComplex_neg]

@[simp]
theorem rotorComplex_mul_neg (τ : ℚ) : rotorComplex τ * rotorComplex (-τ) = 1 := by
  rw [← inv_rotorComplex, mul_inv_cancel₀]
  intro h0
  have hn := normSq_rotorComplex τ
  rw [h0, normSq_zero] at hn
  norm_num at hn

/-- **Affine Half-Angle Tangent Group Law**:
Whenever `1 - τ₁ * τ₂ ≠ 0`, `R₁(τ₁) * R₁(τ₂) = R₁((τ₁ + τ₂) / (1 - τ₁ * τ₂))`. -/
theorem rotorComplex_mul {τ₁ τ₂ : ℚ} (h : 1 - τ₁ * τ₂ ≠ 0) :
    rotorComplex τ₁ * rotorComplex τ₂ =
      rotorComplex ((τ₁ + τ₂) / (1 - τ₁ * τ₂)) := by
  have h1 : rotorComplex τ₁ = projRotor τ₁ 1 := by
    rw [projRotor_eq_rotorComplex one_ne_zero, div_one]
  have h2 : rotorComplex τ₂ = projRotor τ₂ 1 := by
    rw [projRotor_eq_rotorComplex one_ne_zero, div_one]
  rw [h1, h2, projRotor_mul (Or.inr one_ne_zero) (Or.inr one_ne_zero)]
  simp only [mul_one, one_mul]
  exact projRotor_eq_rotorComplex h

/-- **1D Operator Cayley Transform Identity (Forward Sign)**:
`rotorComplex τ = (1 + τ J)(1 - τ J)⁻¹`, directly previewing `ExactUnitary.lean`! -/
theorem rotorComplex_eq_cayley_pos (τ : ℚ) :
    ((1 : RatComplex) + ofRat τ * sympUnit) *
      ((1 : RatComplex) - ofRat τ * sympUnit)⁻¹ = rotorComplex τ := by
  have hplus : (1 : RatComplex) + ofRat τ * sympUnit = ⟨1, τ⟩ := by
    ext <;> simp [ofRat, sympUnit]
  have hminus : (1 : RatComplex) - ofRat τ * sympUnit = ⟨1, -τ⟩ := by
    ext <;> simp [ofRat, sympUnit]
  have hd : 1 + τ ^ 2 ≠ 0 := one_add_sq_ne_zero τ
  have hden : (1 : ℚ) ^ 2 + (-τ) ^ 2 = 1 + τ ^ 2 := by ring
  rw [hplus, hminus]
  unfold rotorComplex cayleyRotor RatComplex.ofPoint
  ext
  · rw [mul_re, inv_re, inv_im]
    dsimp only
    rw [hden]
    field_simp [hd]
  · rw [mul_im, inv_re, inv_im]
    dsimp only
    rw [hden]
    field_simp [hd]
    ring

/-- **1D Quantum Evolution Cayley Identity (`e^{-i H τ}` Sign Convention)**:
`(1 - τ J)(1 + τ J)⁻¹ = rotorComplex (-τ)`. -/
theorem rotorComplex_eq_cayley_neg (τ : ℚ) :
    ((1 : RatComplex) - ofRat τ * sympUnit) *
      ((1 : RatComplex) + ofRat τ * sympUnit)⁻¹ = rotorComplex (-τ) := by
  have h := rotorComplex_eq_cayley_pos (-τ)
  have h1 : (1 : RatComplex) + ofRat (-τ) * sympUnit =
      (1 : RatComplex) - ofRat τ * sympUnit := by
    ext <;> simp [ofRat, sympUnit]
  have h2 : (1 : RatComplex) - ofRat (-τ) * sympUnit =
      (1 : RatComplex) + ofRat τ * sympUnit := by
    ext <;> simp [ofRat, sympUnit]
  rwa [h1, h2] at h

/-! ### 3. Budget-Compounded Discrete Trigonometry (`expRotorB`, `cosB`, `sinB`) -/

/-- **Budget-Compounded Rational Polar Exponential `expRotorB B τ`**:
Splits rational step parameter `τ` across `B` elementary Cayley rotor steps:
`expRotorB B τ = (R₁(τ / B)) ^ B ∈ RatComplex` (`= 1` at `B = 0`). -/
def expRotorB (B : ℕ) (τ : ℚ) : RatComplex :=
  (rotorComplex (τ / (B : ℚ))) ^ B

/-- **Budget-Driven Rational Cosine `cosB B τ ∈ ℚ`**. -/
def cosB (B : ℕ) (τ : ℚ) : ℚ :=
  (expRotorB B τ).re

/-- **Budget-Driven Rational Sine `sinB B τ ∈ ℚ`**. -/
def sinB (B : ℕ) (τ : ℚ) : ℚ :=
  (expRotorB B τ).im

theorem expRotorB_eq_mk (B : ℕ) (τ : ℚ) :
    expRotorB B τ = ⟨cosB B τ, sinB B τ⟩ := rfl

@[simp]
theorem expRotorB_zero_budget (τ : ℚ) : expRotorB 0 τ = 1 := by
  simp [expRotorB]

@[simp]
theorem expRotorB_one_budget (τ : ℚ) : expRotorB 1 τ = rotorComplex τ := by
  simp [expRotorB]

@[simp]
theorem expRotorB_zero_param (B : ℕ) : expRotorB B 0 = 1 := by
  unfold expRotorB
  rw [zero_div, rotorComplex_zero, one_pow]

@[simp]
theorem cosB_zero (B : ℕ) : cosB B 0 = 1 := by
  unfold cosB
  rw [expRotorB_zero_param]
  rfl

@[simp]
theorem sinB_zero (B : ℕ) : sinB B 0 = 0 := by
  unfold sinB
  rw [expRotorB_zero_param]
  rfl

/-- **Exact Unit-Circle Conservation for `expRotorB`**:
`|expRotorB B τ|² = 1` holds with zero error for **every** budget `B : ℕ` and `τ : ℚ`. -/
@[simp]
theorem normSq_expRotorB (B : ℕ) (τ : ℚ) :
    (expRotorB B τ).normSq = 1 := by
  unfold expRotorB
  rw [normSq_pow, normSq_rotorComplex, one_pow]

/-- **Exact Rational Pythagorean Identity**:
`(cosB B τ)² + (sinB B τ)² = 1` holds identically without truncation drift! -/
@[simp]
theorem cosB_sq_add_sinB_sq (B : ℕ) (τ : ℚ) :
    cosB B τ ^ 2 + sinB B τ ^ 2 = 1 :=
  normSq_expRotorB B τ

/-- **Time-Reversal Conjugation Symmetry**: `expRotorB B (-τ) = (expRotorB B τ)†`. -/
theorem expRotorB_neg (B : ℕ) (τ : ℚ) :
    expRotorB B (-τ) = (expRotorB B τ).conj := by
  unfold expRotorB
  rw [neg_div, rotorComplex_neg, conj_pow]

/-- **Even Symmetry of `cosB`**: `cosB B (-τ) = cosB B τ`. -/
@[simp]
theorem cosB_neg (B : ℕ) (τ : ℚ) : cosB B (-τ) = cosB B τ := by
  unfold cosB
  rw [expRotorB_neg, conj_re]

/-- **Odd Symmetry of `sinB`**: `sinB B (-τ) = -sinB B τ`. -/
@[simp]
theorem sinB_neg (B : ℕ) (τ : ℚ) : sinB B (-τ) = -sinB B τ := by
  unfold sinB
  rw [expRotorB_neg, conj_im]

/-- **Exact Time-Reversal Invertibility**: `expRotorB B τ * expRotorB B (-τ) = 1`. -/
@[simp]
theorem expRotorB_mul_neg (B : ℕ) (τ : ℚ) :
    expRotorB B τ * expRotorB B (-τ) = 1 := by
  rw [expRotorB_neg, mul_conj, normSq_expRotorB, ofRat_one]

@[simp]
theorem inv_expRotorB (B : ℕ) (τ : ℚ) :
    (expRotorB B τ)⁻¹ = expRotorB B (-τ) := by
  rw [inv_eq_conj_of_normSq_eq_one (normSq_expRotorB B τ), expRotorB_neg]

/-! ### 4. Zero-Drift Planar Vector Evolution Across Arbitrary Integer Steps -/

/-- Rotate/scale a 2D rational vector `v : RatPoint` by `z : RatComplex`. -/
def actPoint (z : RatComplex) (v : RatPoint) : RatPoint :=
  (z * RatComplex.ofPoint v).toPoint

@[simp]
theorem actPoint_one (v : RatPoint) : actPoint 1 v = v := by
  unfold actPoint
  rw [one_mul, RatComplex.toPoint_ofPoint]

theorem actPoint_mul (z₁ z₂ : RatComplex) (v : RatPoint) :
    actPoint (z₁ * z₂) v = actPoint z₁ (actPoint z₂ v) := by
  unfold actPoint
  rw [RatComplex.ofPoint_toPoint, mul_assoc]

theorem normSq_actPoint (z : RatComplex) (v : RatPoint) :
    Valuation.normSq (actPoint z v) = z.normSq * Valuation.normSq v := by
  unfold actPoint
  change (z * RatComplex.ofPoint v).normSq = z.normSq * (RatComplex.ofPoint v).normSq
  exact normSq_mul z (RatComplex.ofPoint v)

/-- **Zero-Drift Evolution Theorem**:
Iterating `expRotorB B τ` for **any** integer number of steps `k : ℤ` (forward or backward,
even `k = 10^9`) preserves the exact rational norm `v.1² + v.2²` with zero numerical drift! -/
theorem normSq_actPoint_zpow (B : ℕ) (τ : ℚ) (k : ℤ) (v : RatPoint) :
    Valuation.normSq (actPoint ((expRotorB B τ) ^ k) v) = Valuation.normSq v := by
  rw [normSq_actPoint, normSq_zpow_of_normSq_eq_one (normSq_expRotorB B τ) k, one_mul]

end Clifford

end ConstructiveContinuum
