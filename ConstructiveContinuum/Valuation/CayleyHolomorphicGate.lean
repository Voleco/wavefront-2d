/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Valuation.DiscreteCR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Branch Cayley Holomorphic Multiplicative Gates (`CayleyHolomorphicGate`)

File path: `ConstructiveContinuum/Valuation/CayleyHolomorphicGate.lean`

This file formalizes Stage 0.2 of the constructive wavefront program
strictly over `RatPoint = ℚ × ℚ`
without `ℝ`, `ℂ`, `i`, `Clifford/`, or `noncomputable` definitions:
1. **Planar Rational Division Calculus**: Constructive `planarInv` and `planarDiv` on `RatPoint`
   equipped with division-free characterization `eq_planarDiv_of_planarMul_eq`.
2. **Chiral Two-Branch Cayley Gate Polynomials**: Defines `gateANum`, `gateADen`, `gateBNum`,
   `gateBDen`, and combined radial polynomials `gateRadNum` (`1 + z + z²/2`), `gateRadDen`
   (`1 - z + z²/2`), proving the exact polynomial discrete Cauchy--Riemann equation.
3. **Unconditional Norm-Squared Master Identity & Pole Isolation**: Proves for ALL `z ∈ ℚ²`
   `‖1 + z + z²/2‖² - ‖1 - z + z²/2‖² = 4 z.1 (1 + (z.1² + z.2²)/2)`, isolates the two poles
   `z = (1, ±1)` and two zeros `z = (-1, ±1)`, and establishes the uniform anti-collapse lower
   bound `1 / 64 ≤ normSq (gateRadDen (σ - 1/2, τ))` across the entire closed strip `0 ≤ σ ≤ 1`.
4. **Critical-Line Unitary / Accretive Trichotomy & Holomorphic Waves**: Proves
   `normSq (gateA z ⋆ gateB z) = 1 ↔ z.1 = 0` (`σ = 1/2`), strict contraction/amplification off
   `σ = 1/2`, and exact discrete holomorphicity (`dbar = 0`, `diagLaplacian = 0`) of both
   `cayleyGridWave` on `ℕ × ℕ` and `cayleyPrimeWave` across `PrimeVec × PrimeVec`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Valuation

/-! ### 1. Planar Algebra Helpers and Division-Free Quotient Calculus on `RatPoint` -/

/-- Constructive multiplicative inverse `(U / (U² + V²), -V / (U² + V²))` on `RatPoint`
(evaluating to `(0, 0)` at `(0, 0)`). -/
def planarInv (P : RatPoint) : RatPoint :=
  (P.1 / normSq P, -P.2 / normSq P)

/-- Constructive planar quotient `P /_{ℚ²} Q = P ⋆ Q⁻¹` on `RatPoint`. -/
def planarDiv (P Q : RatPoint) : RatPoint :=
  planarMul P (planarInv Q)

@[simp]
theorem planarMul_zero_left (P : RatPoint) : planarMul (0, 0) P = (0, 0) := by
  unfold planarMul
  ext <;> ring

@[simp]
theorem planarMul_zero_right (P : RatPoint) : planarMul P (0, 0) = (0, 0) := by
  unfold planarMul
  ext <;> ring

theorem planarMul_add (P Q R : RatPoint) :
    planarMul P (Q + R) = planarMul P Q + planarMul P R := by
  unfold planarMul
  ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

theorem add_planarMul (P Q R : RatPoint) :
    planarMul (P + Q) R = planarMul P R + planarMul Q R := by
  unfold planarMul
  ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

theorem planarMul_sub (P Q R : RatPoint) :
    planarMul P (Q - R) = planarMul P Q - planarMul P R := by
  unfold planarMul
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring

theorem sub_planarMul (P Q R : RatPoint) :
    planarMul (P - Q) R = planarMul P R - planarMul Q R := by
  unfold planarMul
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring

theorem rot90_planarMul_left (P Q : RatPoint) :
    planarMul (rot90 P) Q = rot90 (planarMul P Q) := by
  unfold planarMul rot90
  ext <;> ring

theorem planarNormSq_pos_of_ne_zero {P : RatPoint} (hP : P ≠ (0, 0)) : 0 < normSq P := by
  unfold normSq
  by_cases h1 : P.1 = 0
  · have h2 : P.2 ≠ 0 := fun h20 => hP (Prod.ext h1 h20)
    have h2sq : 0 < P.2 ^ 2 :=
      lt_of_le_of_ne (rat_sq_nonneg P.2) (Ne.symm (rat_sq_ne_zero h2))
    linarith [rat_sq_nonneg P.1, h2sq]
  · have h1sq : 0 < P.1 ^ 2 :=
      lt_of_le_of_ne (rat_sq_nonneg P.1) (Ne.symm (rat_sq_ne_zero h1))
    linarith [h1sq, rat_sq_nonneg P.2]

theorem planarNormSq_ne_zero {P : RatPoint} (hP : P ≠ (0, 0)) : normSq P ≠ 0 :=
  ne_of_gt (planarNormSq_pos_of_ne_zero hP)

theorem planarMul_ne_zero {P Q : RatPoint} (hP : P ≠ (0, 0)) (hQ : Q ≠ (0, 0)) :
    planarMul P Q ≠ (0, 0) := by
  intro h0
  have hnorm : normSq (planarMul P Q) = 0 := by
    rw [h0]
    unfold normSq
    ring
  rw [normSq_planarMul] at hnorm
  exact rat_mul_ne_zero (planarNormSq_ne_zero hP) (planarNormSq_ne_zero hQ) hnorm

private theorem rat_mul_div_assoc (a b d : ℚ) : a * (b / d) = (a * b) / d := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

theorem planarMul_planarInv_cancel {P : RatPoint} (hP : P ≠ (0, 0)) :
    planarMul P (planarInv P) = (1, 0) := by
  have hd : normSq P ≠ 0 := planarNormSq_ne_zero hP
  unfold planarMul planarInv
  ext
  · dsimp only
    rw [rat_mul_div_assoc, rat_mul_div_assoc, rat_sub_div hd]
    have hnum : P.1 * P.1 - P.2 * -P.2 = normSq P := by unfold normSq; ring
    rw [hnum]
    exact rat_div_self hd
  · dsimp only
    rw [rat_mul_div_assoc, rat_mul_div_assoc, rat_add_div hd]
    have hnum : P.1 * -P.2 + P.2 * P.1 = 0 := by ring
    rw [hnum, zero_div]

theorem planarInv_planarMul_cancel {P : RatPoint} (hP : P ≠ (0, 0)) :
    planarMul (planarInv P) P = (1, 0) := by
  rw [planarMul_comm]
  exact planarMul_planarInv_cancel hP

theorem planarInv_ne_zero {P : RatPoint} (hP : P ≠ (0, 0)) : planarInv P ≠ (0, 0) := by
  intro h0
  have h1 := planarMul_planarInv_cancel hP
  rw [h0, planarMul_zero_right] at h1
  have hfalse : (0 : ℚ) = 1 := congrArg Prod.fst h1
  norm_num at hfalse

theorem planarDiv_planarMul_cancel {N D : RatPoint} (hD : D ≠ (0, 0)) :
    planarMul (planarDiv N D) D = N := by
  unfold planarDiv
  rw [planarMul_assoc, planarInv_planarMul_cancel hD, planarMul_one_right]

theorem eq_planarDiv_of_planarMul_eq {N D Q : RatPoint} (hD : D ≠ (0, 0))
    (h : planarMul Q D = N) : Q = planarDiv N D := by
  unfold planarDiv
  rw [← h, planarMul_assoc, planarMul_planarInv_cancel hD, planarMul_one_right]

theorem planarMul_right_cancel {P Q D : RatPoint} (hD : D ≠ (0, 0))
    (h : planarMul P D = planarMul Q D) : P = Q := by
  calc
    P = planarMul P (planarMul D (planarInv D)) := by
      rw [planarMul_planarInv_cancel hD, planarMul_one_right]
    _ = planarMul (planarMul P D) (planarInv D) := (planarMul_assoc P D (planarInv D)).symm
    _ = planarMul (planarMul Q D) (planarInv D) := by rw [h]
    _ = planarMul Q (planarMul D (planarInv D)) := planarMul_assoc Q D (planarInv D)
    _ = Q := by rw [planarMul_planarInv_cancel hD, planarMul_one_right]

theorem normSq_planarDiv {N D : RatPoint} (hD : D ≠ (0, 0)) :
    normSq (planarDiv N D) = normSq N / normSq D := by
  apply rat_eq_div_of_mul_eq (planarNormSq_ne_zero hD)
  rw [← normSq_planarMul, planarDiv_planarMul_cancel hD]

/-! ### 2. Two-Branch Chiral Cayley Gate Polynomials -/

/-- Forward chiral projector `((1 + j) / 2) ⋆ z = ((δ - τ)/2, (δ + τ)/2)`. -/
def chiralPlus (z : RatPoint) : RatPoint :=
  planarMul (1 / 2, 1 / 2) z

/-- Conjugate chiral projector `((1 - j) / 2) ⋆ z = ((δ + τ)/2, (τ - δ)/2)`. -/
def chiralMinus (z : RatPoint) : RatPoint :=
  planarMul (1 / 2, -1 / 2) z

/-- Numerator `1 + ((1 + j)/2) z` of the `x`-branch Cayley gate `A_p(z)`. -/
def gateANum (z : RatPoint) : RatPoint :=
  (1, 0) + chiralPlus z

/-- Denominator `1 - ((1 + j)/2) z` of the `x`-branch Cayley gate `A_p(z)`. -/
def gateADen (z : RatPoint) : RatPoint :=
  (1, 0) - chiralPlus z

/-- Numerator `1 + ((1 - j)/2) z` of the `w`-branch Cayley gate `B_p(z)`. -/
def gateBNum (z : RatPoint) : RatPoint :=
  (1, 0) + chiralMinus z

/-- Denominator `1 - ((1 - j)/2) z` of the `w`-branch Cayley gate `B_p(z)`. -/
def gateBDen (z : RatPoint) : RatPoint :=
  (1, 0) - chiralMinus z

/-- Combined radial numerator polynomial `1 + z + (1/2) z²` (`= gateANum z ⋆ gateBNum z`). -/
def gateRadNum (z : RatPoint) : RatPoint :=
  (1, 0) + z + planarMul (1 / 2, 0) (planarMul z z)

/-- Combined radial denominator polynomial `1 - z + (1/2) z²` (`= gateADen z ⋆ gateBDen z`). -/
def gateRadDen (z : RatPoint) : RatPoint :=
  (1, 0) - z + planarMul (1 / 2, 0) (planarMul z z)

@[simp]
theorem gateANum_zero : gateANum (0, 0) = (1, 0) := by
  unfold gateANum chiralPlus planarMul
  ext <;> norm_num

@[simp]
theorem gateADen_zero : gateADen (0, 0) = (1, 0) := by
  unfold gateADen chiralPlus planarMul
  ext <;> norm_num

@[simp]
theorem gateBNum_zero : gateBNum (0, 0) = (1, 0) := by
  unfold gateBNum chiralMinus planarMul
  ext <;> norm_num

@[simp]
theorem gateBDen_zero : gateBDen (0, 0) = (1, 0) := by
  unfold gateBDen chiralMinus planarMul
  ext <;> norm_num

theorem gateANum_mul_gateBNum (z : RatPoint) :
    planarMul (gateANum z) (gateBNum z) = gateRadNum z := by
  unfold gateANum gateBNum gateRadNum chiralPlus chiralMinus planarMul
  ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

theorem gateADen_mul_gateBDen (z : RatPoint) :
    planarMul (gateADen z) (gateBDen z) = gateRadDen z := by
  unfold gateADen gateBDen gateRadDen chiralPlus chiralMinus planarMul
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring

/-- **Division-Free Polynomial Discrete Holomorphic Gate Identity**:
`A_num ⋆ B_den - B_num ⋆ A_den = J (A_num ⋆ B_num - A_den ⋆ B_den)` holds identically for ALL
`z ∈ ℚ²` without any pole exclusion. -/
theorem cayleyGate_holomorphic_poly (z : RatPoint) :
    planarMul (gateANum z) (gateBDen z) - planarMul (gateBNum z) (gateADen z) =
      rot90 (gateRadNum z - gateRadDen z) := by
  unfold gateANum gateADen gateBNum gateBDen gateRadNum gateRadDen
    chiralPlus chiralMinus planarMul rot90
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring

/-! ### 3. Division-Free Norm Master Identity, SOS Denominators, and Pole Isolation -/

/-- **Unconditional Norm-Squared Master Identity**:
For EVERY `z = (δ, τ) ∈ ℚ²` (with zero division and zero pole restrictions),
`‖1 + z + (1/2) z²‖² - ‖1 - z + (1/2) z²‖² = 4 δ (1 + (δ² + τ²)/2)`. -/
theorem normSq_gateRadNum_sub_gateRadDen (z : RatPoint) :
    normSq (gateRadNum z) - normSq (gateRadDen z) =
      4 * z.1 * (1 + (z.1 ^ 2 + z.2 ^ 2) / 2) := by
  unfold gateRadNum gateRadDen normSq planarMul
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  ring

theorem normSq_gateRadNum_sub_gateRadDen' (z : RatPoint) :
    normSq (gateRadNum z) - normSq (gateRadDen z) =
      4 * z.1 * (1 + normSq z / 2) := by
  unfold normSq at *
  exact normSq_gateRadNum_sub_gateRadDen z

/-- Strict lower bound `1 ≤ 1 + (δ² + τ²)/2` ensuring complete absence of spurious roots. -/
theorem one_le_spectralWeight (z : RatPoint) :
    1 ≤ 1 + (z.1 ^ 2 + z.2 ^ 2) / 2 := by
  have hnn : 0 ≤ z.1 ^ 2 + z.2 ^ 2 := add_nonneg (rat_sq_nonneg z.1) (rat_sq_nonneg z.2)
  linarith

theorem spectralWeight_pos (z : RatPoint) :
    0 < 1 + (z.1 ^ 2 + z.2 ^ 2) / 2 :=
  lt_of_lt_of_le zero_lt_one (one_le_spectralWeight z)

/-- **Polynomial Unitary Trichotomy**: `‖1 + z + z²/2‖²` vs `‖1 - z + z²/2‖²` is governed
purely by the sign of `z.1` (`δ = σ - 1/2`). -/
theorem normSq_gateRadNum_eq_iff (z : RatPoint) :
    normSq (gateRadNum z) = normSq (gateRadDen z) ↔ z.1 = 0 := by
  have hmaster := normSq_gateRadNum_sub_gateRadDen z
  have hw : 0 < 1 + (z.1 ^ 2 + z.2 ^ 2) / 2 := spectralWeight_pos z
  constructor
  · intro heq
    have hprod : 4 * z.1 * (1 + (z.1 ^ 2 + z.2 ^ 2) / 2) = 0 := by linarith
    rcases lt_trichotomy z.1 0 with hneg | hzero | hpos
    · exfalso
      have hm : 0 < (-4 * z.1) * (1 + (z.1 ^ 2 + z.2 ^ 2) / 2) := mul_pos (by linarith) hw
      linarith
    · exact hzero
    · exfalso
      have hm : 0 < (4 * z.1) * (1 + (z.1 ^ 2 + z.2 ^ 2) / 2) := mul_pos (by linarith) hw
      linarith
  · intro hz0
    rw [hz0] at hmaster
    linarith

theorem normSq_gateRadDen_lt_num_iff (z : RatPoint) :
    normSq (gateRadDen z) < normSq (gateRadNum z) ↔ 0 < z.1 := by
  have hmaster := normSq_gateRadNum_sub_gateRadDen z
  have hw : 0 < 1 + (z.1 ^ 2 + z.2 ^ 2) / 2 := spectralWeight_pos z
  constructor
  · intro hlt
    rcases lt_trichotomy z.1 0 with hneg | hzero | hpos
    · exfalso
      have hm : 0 < (-4 * z.1) * (1 + (z.1 ^ 2 + z.2 ^ 2) / 2) := mul_pos (by linarith) hw
      linarith
    · exfalso
      rw [hzero] at hmaster
      linarith
    · exact hpos
  · intro hpos
    have hm : 0 < (4 * z.1) * (1 + (z.1 ^ 2 + z.2 ^ 2) / 2) := mul_pos (by linarith) hw
    linarith

theorem normSq_gateRadNum_lt_den_iff (z : RatPoint) :
    normSq (gateRadNum z) < normSq (gateRadDen z) ↔ z.1 < 0 := by
  have hmaster := normSq_gateRadNum_sub_gateRadDen z
  have hw : 0 < 1 + (z.1 ^ 2 + z.2 ^ 2) / 2 := spectralWeight_pos z
  constructor
  · intro hlt
    rcases lt_trichotomy z.1 0 with hneg | hzero | hpos
    · exact hneg
    · exfalso
      rw [hzero] at hmaster
      linarith
    · exfalso
      have hm : 0 < (4 * z.1) * (1 + (z.1 ^ 2 + z.2 ^ 2) / 2) := mul_pos (by linarith) hw
      linarith
  · intro hneg
    have hm : 0 < (-4 * z.1) * (1 + (z.1 ^ 2 + z.2 ^ 2) / 2) := mul_pos (by linarith) hw
    linarith

/-- Exact SOS factorization of `‖gateADen z‖²` isolating the single pole `z = (1, -1)`. -/
theorem normSq_gateADen (z : RatPoint) :
    normSq (gateADen z) = ((z.1 - 1) ^ 2 + (z.2 + 1) ^ 2) / 2 := by
  unfold gateADen chiralPlus planarMul normSq
  simp only [Prod.fst_sub, Prod.snd_sub]
  ring

/-- Exact SOS factorization of `‖gateBDen z‖²` isolating the single pole `z = (1, 1)`. -/
theorem normSq_gateBDen (z : RatPoint) :
    normSq (gateBDen z) = ((z.1 - 1) ^ 2 + (z.2 - 1) ^ 2) / 2 := by
  unfold gateBDen chiralMinus planarMul normSq
  simp only [Prod.fst_sub, Prod.snd_sub]
  ring

/-- Exact SOS factorization of `‖gateRadDen z‖² = ‖1 - z + z²/2‖²`. -/
theorem normSq_gateRadDen (z : RatPoint) :
    normSq (gateRadDen z) =
      ((z.1 - 1) ^ 2 + (z.2 + 1) ^ 2) * ((z.1 - 1) ^ 2 + (z.2 - 1) ^ 2) / 4 := by
  rw [← gateADen_mul_gateBDen, normSq_planarMul, normSq_gateADen, normSq_gateBDen]
  ring

theorem normSq_gateANum (z : RatPoint) :
    normSq (gateANum z) = ((z.1 + 1) ^ 2 + (z.2 - 1) ^ 2) / 2 := by
  unfold gateANum chiralPlus planarMul normSq
  simp only [Prod.fst_add, Prod.snd_add]
  ring

theorem normSq_gateBNum (z : RatPoint) :
    normSq (gateBNum z) = ((z.1 + 1) ^ 2 + (z.2 + 1) ^ 2) / 2 := by
  unfold gateBNum chiralMinus planarMul normSq
  simp only [Prod.fst_add, Prod.snd_add]
  ring

/-- Pole-free regularity condition `z ≠ (1, -1) ∧ z ≠ (1, 1)`. -/
def IsGateRegular (z : RatPoint) : Prop :=
  z ≠ (1, -1) ∧ z ≠ (1, 1)

/-- Invertible (pole-free AND zero-free) condition for bidirectional `ℤ`-exponent waves. -/
def IsGateInvertible (z : RatPoint) : Prop :=
  IsGateRegular z ∧ z ≠ (-1, 1) ∧ z ≠ (-1, -1)

theorem gateADen_eq_zero_iff (z : RatPoint) :
    gateADen z = (0, 0) ↔ z = (1, -1) := by
  constructor
  · intro h
    have h1 : (gateADen z).1 = 0 := congrArg Prod.fst h
    have h2 : (gateADen z).2 = 0 := congrArg Prod.snd h
    simp only [gateADen, chiralPlus, planarMul, Prod.fst_sub, Prod.snd_sub] at h1 h2
    exact Prod.ext (by linarith) (by linarith)
  · rintro rfl
    unfold gateADen chiralPlus planarMul
    ext <;> norm_num

theorem gateBDen_eq_zero_iff (z : RatPoint) :
    gateBDen z = (0, 0) ↔ z = (1, 1) := by
  constructor
  · intro h
    have h1 : (gateBDen z).1 = 0 := congrArg Prod.fst h
    have h2 : (gateBDen z).2 = 0 := congrArg Prod.snd h
    simp only [gateBDen, chiralMinus, planarMul, Prod.fst_sub, Prod.snd_sub] at h1 h2
    exact Prod.ext (by linarith) (by linarith)
  · rintro rfl
    unfold gateBDen chiralMinus planarMul
    ext <;> norm_num

theorem gateANum_eq_zero_iff (z : RatPoint) :
    gateANum z = (0, 0) ↔ z = (-1, 1) := by
  constructor
  · intro h
    have h1 : (gateANum z).1 = 0 := congrArg Prod.fst h
    have h2 : (gateANum z).2 = 0 := congrArg Prod.snd h
    simp only [gateANum, chiralPlus, planarMul, Prod.fst_add, Prod.snd_add] at h1 h2
    exact Prod.ext (by linarith) (by linarith)
  · rintro rfl
    unfold gateANum chiralPlus planarMul
    ext <;> norm_num

theorem gateBNum_eq_zero_iff (z : RatPoint) :
    gateBNum z = (0, 0) ↔ z = (-1, -1) := by
  constructor
  · intro h
    have h1 : (gateBNum z).1 = 0 := congrArg Prod.fst h
    have h2 : (gateBNum z).2 = 0 := congrArg Prod.snd h
    simp only [gateBNum, chiralMinus, planarMul, Prod.fst_add, Prod.snd_add] at h1 h2
    exact Prod.ext (by linarith) (by linarith)
  · rintro rfl
    unfold gateBNum chiralMinus planarMul
    ext <;> norm_num

theorem gateADen_ne_zero_of_regular {z : RatPoint} (hz : IsGateRegular z) :
    gateADen z ≠ (0, 0) :=
  fun h0 => hz.1 ((gateADen_eq_zero_iff z).mp h0)

theorem gateBDen_ne_zero_of_regular {z : RatPoint} (hz : IsGateRegular z) :
    gateBDen z ≠ (0, 0) :=
  fun h0 => hz.2 ((gateBDen_eq_zero_iff z).mp h0)

theorem gateRadDen_ne_zero_of_regular {z : RatPoint} (hz : IsGateRegular z) :
    gateRadDen z ≠ (0, 0) := by
  rw [← gateADen_mul_gateBDen]
  exact planarMul_ne_zero (gateADen_ne_zero_of_regular hz) (gateBDen_ne_zero_of_regular hz)

theorem normSq_gateRadDen_pos_of_regular {z : RatPoint} (hz : IsGateRegular z) :
    0 < normSq (gateRadDen z) :=
  planarNormSq_pos_of_ne_zero (gateRadDen_ne_zero_of_regular hz)

/-- Every parameter `z` with `z.1 ≠ 1` (in particular all `z.1 < 1`) is pole-free. -/
theorem isGateRegular_of_re_ne_one {z : RatPoint} (hz : z.1 ≠ 1) : IsGateRegular z :=
  ⟨fun h => hz (congrArg Prod.fst h), fun h => hz (congrArg Prod.fst h)⟩

/-- Inside the open strip `z.1² < 1` (`|δ| < 1`), the Cayley gates have neither poles nor zeros. -/
theorem isGateInvertible_of_re_sq_lt_one {z : RatPoint} (hz : z.1 ^ 2 < 1) :
    IsGateInvertible z := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
  · intro heq
    have h1 := congrArg Prod.fst heq
    dsimp only at h1
    rw [h1] at hz
    norm_num at hz

theorem normSq_gateRadDen_pos_of_re_sq_lt_one {z : RatPoint} (hz : z.1 ^ 2 < 1) :
    0 < normSq (gateRadDen z) :=
  normSq_gateRadDen_pos_of_regular (isGateInvertible_of_re_sq_lt_one hz).1

/-! ### 4. Rational Cayley Gates, Deviation Formula, and `σ = 1/2` Critical-Line Lock -/

/-- Rational `x`-branch Cayley gate `A_p(z) = (1 + ((1+j)/2) z) / (1 - ((1+j)/2) z)`. -/
def gateA (z : RatPoint) : RatPoint :=
  planarDiv (gateANum z) (gateADen z)

/-- Rational `w`-branch Cayley gate `B_p(z) = (1 + ((1-j)/2) z) / (1 - ((1-j)/2) z)`. -/
def gateB (z : RatPoint) : RatPoint :=
  planarDiv (gateBNum z) (gateBDen z)

/-- Combined radial Cayley factor `R_p(z) = (1 + z + z²/2) / (1 - z + z²/2)`. -/
def gateRad (z : RatPoint) : RatPoint :=
  planarDiv (gateRadNum z) (gateRadDen z)

/-- Budget-partition spectral parameterization `z(σ, τ) = (σ - 1/2, τ) ∈ ℚ²`. -/
def spectralParam (σ τ : ℚ) : RatPoint :=
  (σ - 1 / 2, τ)

theorem gateA_mul_gateB {z : RatPoint} (hz : IsGateRegular z) :
    planarMul (gateA z) (gateB z) = gateRad z := by
  have hA := gateADen_ne_zero_of_regular hz
  have hB := gateBDen_ne_zero_of_regular hz
  have hR := gateRadDen_ne_zero_of_regular hz
  apply eq_planarDiv_of_planarMul_eq hR
  rw [← gateADen_mul_gateBDen]
  have h4 : planarMul (planarMul (gateA z) (gateB z)) (planarMul (gateADen z) (gateBDen z)) =
      planarMul (planarMul (gateA z) (gateADen z)) (planarMul (gateB z) (gateBDen z)) := by
    unfold planarMul
    ext <;> ring
  rw [h4]
  unfold gateA gateB
  rw [planarDiv_planarMul_cancel hA, planarDiv_planarMul_cancel hB, gateANum_mul_gateBNum]

/-- **Exact Bilinear Discrete Holomorphic Gate Equation**:
`A_p(z) - B_p(z) = J (A_p(z) ⋆ B_p(z) - 1)` for every regular spectral parameter `z`. -/
theorem gateA_sub_gateB_eq_rot90 {z : RatPoint} (hz : IsGateRegular z) :
    gateA z - gateB z = rot90 (planarMul (gateA z) (gateB z) - (1, 0)) := by
  have hA := gateADen_ne_zero_of_regular hz
  have hB := gateBDen_ne_zero_of_regular hz
  have hR := gateRadDen_ne_zero_of_regular hz
  rw [gateA_mul_gateB hz]
  apply planarMul_right_cancel hR
  have hlhs : planarMul (gateA z - gateB z) (gateRadDen z) =
      planarMul (gateANum z) (gateBDen z) - planarMul (gateBNum z) (gateADen z) := by
    rw [← gateADen_mul_gateBDen, sub_planarMul]
    have h1 : planarMul (gateA z) (planarMul (gateADen z) (gateBDen z)) =
        planarMul (planarMul (gateA z) (gateADen z)) (gateBDen z) :=
      (planarMul_assoc _ _ _).symm
    have h2 : planarMul (gateB z) (planarMul (gateADen z) (gateBDen z)) =
        planarMul (planarMul (gateB z) (gateBDen z)) (gateADen z) := by
      unfold planarMul
      ext <;> ring
    rw [h1, h2]
    unfold gateA gateB
    rw [planarDiv_planarMul_cancel hA, planarDiv_planarMul_cancel hB]
  have hrhs : planarMul (rot90 (gateRad z - (1, 0))) (gateRadDen z) =
      rot90 (gateRadNum z - gateRadDen z) := by
    rw [rot90_planarMul_left, sub_planarMul]
    unfold gateRad
    rw [planarDiv_planarMul_cancel hR, planarMul_one_left]
  rw [hlhs, hrhs]
  exact cayleyGate_holomorphic_poly z

/-- **Exact Rational Norm-Squared Deviation Formula**:
`‖A_p(z) ⋆ B_p(z)‖² - 1 = 4 z.1 (1 + (z.1² + z.2²)/2) / ‖1 - z + z²/2‖²`. -/
theorem normSq_gateA_mul_gateB_sub_one {z : RatPoint} (hz : IsGateRegular z) :
    normSq (planarMul (gateA z) (gateB z)) - 1 =
      4 * z.1 * (1 + (z.1 ^ 2 + z.2 ^ 2) / 2) / normSq (gateRadDen z) := by
  have hR := gateRadDen_ne_zero_of_regular hz
  have hd : normSq (gateRadDen z) ≠ 0 := planarNormSq_ne_zero hR
  rw [gateA_mul_gateB hz]
  unfold gateRad
  rw [normSq_planarDiv hR]
  calc
    normSq (gateRadNum z) / normSq (gateRadDen z) - 1
        = normSq (gateRadNum z) / normSq (gateRadDen z) -
            normSq (gateRadDen z) / normSq (gateRadDen z) := by
          rw [rat_div_self hd]
    _ = (normSq (gateRadNum z) - normSq (gateRadDen z)) / normSq (gateRadDen z) := by
          rw [rat_sub_div hd]
    _ = 4 * z.1 * (1 + (z.1 ^ 2 + z.2 ^ 2) / 2) / normSq (gateRadDen z) := by
          rw [normSq_gateRadNum_sub_gateRadDen]

/-- **Critical-Line Unitary Lock**:
For any regular `z = (δ, τ)`, `‖A_p(z) ⋆ B_p(z)‖² = 1 ↔ δ = 0`. -/
theorem normSq_gateA_mul_gateB_eq_one_iff {z : RatPoint} (hz : IsGateRegular z) :
    normSq (planarMul (gateA z) (gateB z)) = 1 ↔ z.1 = 0 := by
  have hR := gateRadDen_ne_zero_of_regular hz
  have hd : normSq (gateRadDen z) ≠ 0 := planarNormSq_ne_zero hR
  rw [gateA_mul_gateB hz]
  unfold gateRad
  rw [normSq_planarDiv hR, ← normSq_gateRadNum_eq_iff z]
  constructor
  · intro h
    have hm := congrArg (· * normSq (gateRadDen z)) h
    rw [rat_div_mul_cancel hd, one_mul] at hm
    exact hm
  · intro h
    rw [h]
    exact rat_div_self hd

theorem one_lt_normSq_gateA_mul_gateB_iff {z : RatPoint} (hz : IsGateRegular z) :
    1 < normSq (planarMul (gateA z) (gateB z)) ↔ 0 < z.1 := by
  have hd_pos := normSq_gateRadDen_pos_of_regular hz
  have hdev := normSq_gateA_mul_gateB_sub_one hz
  rw [← normSq_gateRadDen_lt_num_iff z]
  have hnum := normSq_gateRadNum_sub_gateRadDen z
  constructor
  · intro hgt
    have hq_pos : 0 < 4 * z.1 * (1 + (z.1 ^ 2 + z.2 ^ 2) / 2) / normSq (gateRadDen z) := by
      linarith
    have hm_pos : 0 < (4 * z.1 * (1 + (z.1 ^ 2 + z.2 ^ 2) / 2) / normSq (gateRadDen z)) *
        normSq (gateRadDen z) := mul_pos hq_pos hd_pos
    rw [rat_div_mul_cancel (ne_of_gt hd_pos)] at hm_pos
    linarith
  · intro hlt
    have hq_pos : 0 < 4 * z.1 * (1 + (z.1 ^ 2 + z.2 ^ 2) / 2) / normSq (gateRadDen z) :=
      rat_div_pos (by linarith) hd_pos
    linarith

theorem normSq_gateA_mul_gateB_lt_one_iff {z : RatPoint} (hz : IsGateRegular z) :
    normSq (planarMul (gateA z) (gateB z)) < 1 ↔ z.1 < 0 := by
  have hd_pos := normSq_gateRadDen_pos_of_regular hz
  have hdev := normSq_gateA_mul_gateB_sub_one hz
  rw [← normSq_gateRadNum_lt_den_iff z]
  have hnum := normSq_gateRadNum_sub_gateRadDen z
  constructor
  · intro hlt
    have hq_pos : 0 < -(4 * z.1 * (1 + (z.1 ^ 2 + z.2 ^ 2) / 2) / normSq (gateRadDen z)) := by
      linarith
    have hm_pos : 0 < (-(4 * z.1 * (1 + (z.1 ^ 2 + z.2 ^ 2) / 2) / normSq (gateRadDen z))) *
        normSq (gateRadDen z) := mul_pos hq_pos hd_pos
    have hneg_mul : (-(4 * z.1 * (1 + (z.1 ^ 2 + z.2 ^ 2) / 2) / normSq (gateRadDen z))) *
        normSq (gateRadDen z) = -(4 * z.1 * (1 + (z.1 ^ 2 + z.2 ^ 2) / 2)) := by
      rw [neg_mul, rat_div_mul_cancel (ne_of_gt hd_pos)]
    rw [hneg_mul] at hm_pos
    linarith
  · intro hlt
    have hneg_pos : 0 < -(4 * z.1 * (1 + (z.1 ^ 2 + z.2 ^ 2) / 2)) / normSq (gateRadDen z) :=
      rat_div_pos (by linarith) hd_pos
    have hneg_div : -(4 * z.1 * (1 + (z.1 ^ 2 + z.2 ^ 2) / 2)) / normSq (gateRadDen z) =
        -(4 * z.1 * (1 + (z.1 ^ 2 + z.2 ^ 2) / 2) / normSq (gateRadDen z)) :=
      neg_div _ _
    rw [hneg_div] at hneg_pos
    linarith

/-- Across the entire **closed** budget strip `0 ≤ σ ≤ 1` (`δ ∈ [-1/2, 1/2]`), `spectralParam σ τ`
is both pole-free and zero-free, with uniform denominator lower bound `1 / 64`. -/
theorem isGateInvertible_spectralParam {σ : ℚ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (τ : ℚ) :
    IsGateInvertible (spectralParam σ τ) := by
  apply isGateInvertible_of_re_sq_lt_one
  unfold spectralParam
  dsimp only
  have hprod : 0 ≤ (σ + 1 / 4) * (5 / 4 - σ) := mul_nonneg (by linarith) (by linarith)
  have hid : (σ - 1 / 2) ^ 2 + (σ + 1 / 4) * (5 / 4 - σ) = 9 / 16 := by ring
  linarith

theorem one_div_64_le_normSq_gateRadDen_strip {σ : ℚ} (_h0 : 0 ≤ σ) (h1 : σ ≤ 1) (τ : ℚ) :
    (1 / 64 : ℚ) ≤ normSq (gateRadDen (spectralParam σ τ)) := by
  rw [normSq_gateRadDen]
  unfold spectralParam
  dsimp only
  have hsq : (1 / 4 : ℚ) ≤ (σ - 1 / 2 - 1) ^ 2 := by
    have hdiff : (σ - 1 / 2 - 1) ^ 2 - 1 / 4 = (1 - σ) * (2 - σ) := by ring
    have hnn : 0 ≤ (1 - σ) * (2 - σ) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hf1 : (1 / 4 : ℚ) ≤ (σ - 1 / 2 - 1) ^ 2 + (τ + 1) ^ 2 :=
    le_trans hsq (le_add_of_nonneg_right (rat_sq_nonneg (τ + 1)))
  have hf2 : (1 / 4 : ℚ) ≤ (σ - 1 / 2 - 1) ^ 2 + (τ - 1) ^ 2 :=
    le_trans hsq (le_add_of_nonneg_right (rat_sq_nonneg (τ - 1)))
  have hmul : (1 / 16 : ℚ) ≤
      ((σ - 1 / 2 - 1) ^ 2 + (τ + 1) ^ 2) * ((σ - 1 / 2 - 1) ^ 2 + (τ - 1) ^ 2) := by
    have hd : ((σ - 1 / 2 - 1) ^ 2 + (τ + 1) ^ 2) * ((σ - 1 / 2 - 1) ^ 2 + (τ - 1) ^ 2) - 1 / 16 =
        (((σ - 1 / 2 - 1) ^ 2 + (τ + 1) ^ 2) - 1 / 4) * ((σ - 1 / 2 - 1) ^ 2 + (τ - 1) ^ 2) +
          (1 / 4) * (((σ - 1 / 2 - 1) ^ 2 + (τ - 1) ^ 2) - 1 / 4) := by ring
    have hp1 : 0 ≤ (((σ - 1 / 2 - 1) ^ 2 + (τ + 1) ^ 2) - 1 / 4) *
        ((σ - 1 / 2 - 1) ^ 2 + (τ - 1) ^ 2) := mul_nonneg (by linarith) (by linarith)
    linarith
  linarith

/-- **Closed-Strip Critical-Line Lock (`σ = 1/2`)**:
For any budget share `σ ∈ [0, 1]` and frequency `τ ∈ ℚ`, the Cayley gate product has unit norm
if and only if `σ = 1 / 2`. -/
theorem critical_line_unitary_iff {σ : ℚ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (τ : ℚ) :
    normSq (planarMul (gateA (spectralParam σ τ)) (gateB (spectralParam σ τ))) = 1 ↔
      σ = 1 / 2 := by
  rw [normSq_gateA_mul_gateB_eq_one_iff (isGateInvertible_spectralParam h0 h1 τ).1]
  unfold spectralParam
  dsimp only
  constructor <;> intro h <;> linarith

/-! ### 5. Exact Discrete Holomorphic Multiplicative Waves (`dbar = 0` & `diagLaplacian = 0`) -/

/-- General multiplicative plaquette identity: if `x`-step multiplies by `A` and `w`-step
multiplies by `B`, then `∂̄_s F(x, w) = (A - B - J(A ⋆ B - 1)) ⋆ F(x, w)`. -/
theorem dbar_of_mul_steps {α : Type*} (s : α → α) (F : α → α → RatPoint)
    (A B : RatPoint) {x w : α}
    (hx : F (s x) w = planarMul A (F x w))
    (hw : F x (s w) = planarMul B (F x w))
    (hxw : F (s x) (s w) = planarMul (planarMul A B) (F x w)) :
    dbar s F x w = planarMul (A - B - rot90 (planarMul A B - (1, 0))) (F x w) := by
  unfold dbar angDiff radDiff
  rw [hx, hw, hxw]
  unfold planarMul rot90
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring

/-- Every wave evolving by `gateA z` along `x` and `gateB z` along `w` (`IsGateRegular z`)
is locally discrete holomorphic (`∂̄_s F(x, w) = (0, 0)`). -/
theorem isDiscreteHolomorphicAt_of_cayley_steps {α : Type*} (s : α → α)
    (F : α → α → RatPoint) {z : RatPoint} (hz : IsGateRegular z) {x w : α}
    (hx : F (s x) w = planarMul (gateA z) (F x w))
    (hw : F x (s w) = planarMul (gateB z) (F x w))
    (hxw : F (s x) (s w) = planarMul (planarMul (gateA z) (gateB z)) (F x w)) :
    IsDiscreteHolomorphicAt s F x w := by
  unfold IsDiscreteHolomorphicAt
  rw [dbar_of_mul_steps s F (gateA z) (gateB z) hx hw hxw, gateA_sub_gateB_eq_rot90 hz, sub_self]
  exact planarMul_zero_left _

/-- Constructive natural power `P^n` in `RatPoint`. -/
def planarPow (P : RatPoint) : ℕ → RatPoint
  | 0 => (1, 0)
  | n + 1 => planarMul P (planarPow P n)

theorem planarPow_succ (P : RatPoint) (n : ℕ) :
    planarPow P (n + 1) = planarMul P (planarPow P n) := rfl

/-- Constructive integer power `P^a` (`a ∈ ℤ`) in `RatPoint`. -/
def planarZPow (P : RatPoint) : ℤ → RatPoint
  | Int.ofNat n => planarPow P n
  | Int.negSucc n => planarInv (planarPow P (n + 1))

theorem planarPow_ne_zero {P : RatPoint} (hP : P ≠ (0, 0)) :
    ∀ n : ℕ, planarPow P n ≠ (0, 0)
  | 0 => fun h => by
    have h1 : (1 : ℚ) = 0 := congrArg Prod.fst h
    norm_num at h1
  | n + 1 => planarMul_ne_zero hP (planarPow_ne_zero hP n)

theorem planarZPow_add_one {P : RatPoint} (hP : P ≠ (0, 0)) (a : ℤ) :
    planarZPow P (a + 1) = planarMul P (planarZPow P a) := by
  cases a with
  | ofNat n =>
    have ha : Int.ofNat n + 1 = Int.ofNat (n + 1) := rfl
    rw [ha]
    rfl
  | negSucc n =>
    cases n with
    | zero =>
      have ha : Int.negSucc 0 + 1 = Int.ofNat 0 := rfl
      rw [ha]
      change (1, 0) = planarMul P (planarInv (planarMul P (1, 0)))
      rw [planarMul_one_right, planarMul_planarInv_cancel hP]
    | succ k =>
      have ha : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
      rw [ha]
      change planarInv (planarPow P (k + 1)) =
        planarMul P (planarInv (planarMul P (planarPow P (k + 1))))
      have hQ : planarPow P (k + 1) ≠ (0, 0) := planarPow_ne_zero hP (k + 1)
      have hPQ : planarMul P (planarPow P (k + 1)) ≠ (0, 0) := planarMul_ne_zero hP hQ
      apply planarMul_right_cancel hPQ
      rw [planarMul_assoc, planarInv_planarMul_cancel hPQ, planarMul_one_right,
          planarMul_comm P (planarPow P (k + 1)), ← planarMul_assoc,
          planarInv_planarMul_cancel hQ, planarMul_one_left]

/-- Constructive 2D Cayley holomorphic wave `(A_p(z))^i ⋆ (B_p(z))^j` on `ℕ × ℕ`. -/
def cayleyGridWave (z : RatPoint) (i j : ℕ) : RatPoint :=
  planarMul (planarPow (gateA z) i) (planarPow (gateB z) j)

theorem cayleyGridWave_holomorphic {z : RatPoint} (hz : IsGateRegular z) :
    IsDiscreteHolomorphic (· + 1) (cayleyGridWave z) := by
  intro i j
  apply isDiscreteHolomorphicAt_of_cayley_steps (· + 1) (cayleyGridWave z) hz
  · unfold cayleyGridWave
    rw [planarPow_succ]
    unfold planarMul
    ext <;> ring
  · unfold cayleyGridWave
    rw [planarPow_succ]
    unfold planarMul
    ext <;> ring
  · unfold cayleyGridWave
    rw [planarPow_succ, planarPow_succ]
    unfold planarMul
    ext <;> ring

theorem diagLaplacian_cayleyGridWave {z : RatPoint} (hz : IsGateRegular z) (i j : ℕ) :
    diagLaplacian (· + 1) (cayleyGridWave z) i j = (0, 0) :=
  diagLaplacian_eq_zero_of_holomorphic (· + 1) (cayleyGridWave_holomorphic hz) i j

theorem normSq_cayleyGridWave_radStep {z : RatPoint} (hz : IsGateRegular z) (i j : ℕ) :
    normSq (cayleyGridWave z (i + 1) (j + 1)) =
      normSq (gateRad z) * normSq (cayleyGridWave z i j) := by
  have hstep : cayleyGridWave z (i + 1) (j + 1) =
      planarMul (planarMul (gateA z) (gateB z)) (cayleyGridWave z i j) := by
    unfold cayleyGridWave
    rw [planarPow_succ, planarPow_succ]
    unfold planarMul
    ext <;> ring
  rw [hstep, normSq_planarMul, gateA_mul_gateB hz]

/-- Bidirectional `PrimeVec × PrimeVec` Cayley holomorphic wave along prime fiber `p`:
`E_{p, z}(x, w) = (A_p(z))^(x p) ⋆ (B_p(z))^(w p)`. -/
def cayleyPrimeWave (p : Primes) (z : RatPoint) (x w : PrimeVec) : RatPoint :=
  planarMul (planarZPow (gateA z) (x p)) (planarZPow (gateB z) (w p))

theorem gateA_ne_zero_of_invertible {z : RatPoint} (hz : IsGateInvertible z) :
    gateA z ≠ (0, 0) := by
  have hnum : gateANum z ≠ (0, 0) := fun h0 => hz.2.1 ((gateANum_eq_zero_iff z).mp h0)
  have hden : gateADen z ≠ (0, 0) := gateADen_ne_zero_of_regular hz.1
  exact planarMul_ne_zero hnum (planarInv_ne_zero hden)

theorem gateB_ne_zero_of_invertible {z : RatPoint} (hz : IsGateInvertible z) :
    gateB z ≠ (0, 0) := by
  have hnum : gateBNum z ≠ (0, 0) := fun h0 => hz.2.2 ((gateBNum_eq_zero_iff z).mp h0)
  have hden : gateBDen z ≠ (0, 0) := gateBDen_ne_zero_of_regular hz.1
  exact planarMul_ne_zero hnum (planarInv_ne_zero hden)

/-- **Global `PrimeVec` Discrete Holomorphicity of `cayleyPrimeWave`**:
For any invertible spectral parameter `z` (such as `spectralParam σ τ` for ANY `σ ∈ [0, 1]`),
`cayleyPrimeWave p z` satisfies `∂̄_q E = (0, 0)` along EVERY prime step `q : Primes`! -/
theorem cayleyPrimeWave_holomorphic (p q : Primes) {z : RatPoint} (hz : IsGateInvertible z) :
    IsDiscreteHolomorphic (primeStep q) (cayleyPrimeWave p z) := by
  intro x w
  by_cases hqp : q = p
  · subst hqp
    have hA0 := gateA_ne_zero_of_invertible hz
    have hB0 := gateB_ne_zero_of_invertible hz
    have hxp : (primeStep q x) q = x q + 1 := by simp [primeStep]
    have hwp : (primeStep q w) q = w q + 1 := by simp [primeStep]
    apply isDiscreteHolomorphicAt_of_cayley_steps (primeStep q) (cayleyPrimeWave q z) hz.1
    · unfold cayleyPrimeWave
      rw [hxp, planarZPow_add_one hA0]
      exact planarMul_assoc _ _ _
    · unfold cayleyPrimeWave
      rw [hwp, planarZPow_add_one hB0]
      unfold planarMul
      ext <;> ring
    · unfold cayleyPrimeWave
      rw [hxp, hwp, planarZPow_add_one hA0, planarZPow_add_one hB0]
      unfold planarMul
      ext <;> ring
  · have hpq : p ≠ q := fun h => hqp h.symm
    have hxp : (primeStep q x) p = x p := by simp [primeStep, hpq]
    have hwp : (primeStep q w) p = w p := by simp [primeStep, hpq]
    unfold IsDiscreteHolomorphicAt dbar angDiff radDiff cayleyPrimeWave rot90
    rw [hxp, hwp]
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring

end Valuation

end ConstructiveContinuum
