/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Valuation.Shoelace

/-!
# Twin Budget-Driven Rational Constants (`e_B` and `π_B`)

File path: `ConstructiveContinuum/Valuation/TwinConstants.lean`

This file formalizes Definition 4.2 and Example 4.3 of the manuscript completely without
`Classical.choice`:
1. **Rational Euler Base `dE B`**: `((B + 1) / B) ^ B ∈ ℚ_{>0}` (for `B ≥ 1`).
2. **Rational Archimedes--Clifford Constant `dPi B`**: Four times the first-quadrant Shoelace
   sector area swept by Cayley rotors `R₁(k / B)` for `k = 0, ..., B`, together with its closed
   rational sum `4 * ∑_{k=0}^{B-1} B(B² + k(k+1)) / ((B² + k²)(B² + (k+1)²))`.
3. **Exact Benchmarks**: Verification of `B = 1` (`e₁ = 2, π₁ = 2`) and
   `B = 2` (`e₂ = 9/4, π₂ = 14/5`).
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Valuation

/-- Choice-free positivity of natural casts `(0 : ℚ) < (B : ℚ)` for `0 < B`. -/
theorem natCast_rat_pos {B : ℕ} (hB : 0 < B) : (0 : ℚ) < (B : ℚ) := by
  induction B with
  | zero => omega
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one]
    by_cases hm : m = 0
    · subst hm
      rw [Nat.cast_zero, zero_add]
      exact zero_lt_one
    · exact add_pos (ih (by omega)) zero_lt_one

/-- Choice-free non-negativity of natural casts `(0 : ℚ) ≤ (k : ℚ)`. -/
theorem natCast_rat_nonneg (k : ℕ) : (0 : ℚ) ≤ (k : ℚ) := by
  by_cases hk : k = 0
  · subst hk
    rw [Nat.cast_zero]
  · exact le_of_lt (natCast_rat_pos (by omega))

/-- Choice-free cancellation `(1 / 2) * ((2 * X) / Y) = X / Y` for `Y ≠ 0`. -/
theorem half_mul_two_mul_div {X Y : ℚ} (hY : Y ≠ 0) :
    (1 / 2 : ℚ) * ((2 * X) / Y) = X / Y := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have h12 : (1 / 2 : ℚ) = (1 : ℚ) / (2 : ℚ) := rfl
  rw [h12, rat_div_mul_div h2 hY]
  apply rat_div_eq_div (rat_mul_ne_zero h2 hY) hY
  ring

/-- **Rational Euler Base `e_B`** (Definition 4.2(1), Equation 7):
Compounding the elementary budget step `(B + 1) / B` across `B` steps (`1` at `B = 0`). -/
def dE (B : ℕ) : ℚ :=
  if B = 0 then 1 else (((B : ℚ) + 1) / (B : ℚ)) ^ B

theorem dE_of_pos {B : ℕ} (hB : 0 < B) :
    dE B = (((B : ℚ) + 1) / (B : ℚ)) ^ B := by
  unfold dE
  split
  · next h0 => omega
  · rfl

/-- `dE B` is strictly positive for every `B : ℕ`. -/
theorem dE_pos (B : ℕ) : 0 < dE B := by
  by_cases hB : B = 0
  · subst hB
    exact zero_lt_one
  · have hpos : 0 < B := by omega
    rw [dE_of_pos hpos]
    have hb : (0 : ℚ) < (B : ℚ) := natCast_rat_pos hpos
    have hb1 : (0 : ℚ) < (B : ℚ) + 1 := add_pos hb zero_lt_one
    exact rat_pow_pos (rat_div_pos hb1 hb) B

/-- Sampled Cayley rotor vertex `Q_k = R₁(k / B)` along the first quadrant. -/
def rotorNode (B k : ℕ) : RatPoint :=
  cayleyRotor ((k : ℚ) / (B : ℚ))

/-- Explicit rational summand in Equation 9:
`B * (B² + k(k + 1)) / ((B² + k²)(B² + (k + 1)²))`. -/
def piSummand (B k : ℕ) : ℚ :=
  (B : ℚ) * ((B : ℚ) ^ 2 + (k : ℚ) * ((k : ℚ) + 1)) /
    (((B : ℚ) ^ 2 + (k : ℚ) ^ 2) * ((B : ℚ) ^ 2 + ((k : ℚ) + 1) ^ 2))

/-- **Geometric Definition of `π_B`**: `4` times the first-quadrant Shoelace area swept by
`rotorNode B` from `k = 0` to `B`. -/
def dPiGeom (B : ℕ) : ℚ :=
  4 * shoelaceRange (rotorNode B) 0 B

/-- **Explicit Rational Sum Definition of `π_B`** (Definition 4.2(2), Equation 9). -/
def dPi (B : ℕ) : ℚ :=
  4 * (Finset.range B).sum (fun k => piSummand B k)

/-- Elementary step equivalence: the Shoelace triangle area between `R₁(k/B)` and `R₁((k+1)/B)`
equals `piSummand B k` identically for `B > 0` (proved strictly without `Classical.choice`). -/
theorem sectorStep_rotorNode_eq_piSummand {B : ℕ} (hB : 0 < B) (k : ℕ) :
    sectorStep (rotorNode B k) (rotorNode B (k + 1)) = piSummand B k := by
  unfold sectorStep rotorNode piSummand
  rw [wedge_cayleyRotor, Nat.cast_add, Nat.cast_one]
  set b : ℚ := (B : ℚ)
  set a : ℚ := (k : ℚ)
  set u₁ : ℚ := a / b
  set u₂ : ℚ := (a + 1) / b
  have hb_pos : 0 < b := natCast_rat_pos hB
  have hb : b ≠ 0 := ne_of_gt hb_pos
  have hb2 : b ^ 2 ≠ 0 := rat_sq_ne_zero hb
  have hb4 : b ^ 2 * b ^ 2 ≠ 0 := rat_mul_ne_zero hb2 hb2
  have hu₁ : u₁ * b = a := rat_div_mul_cancel hb
  have hu₂ : u₂ * b = a + 1 := rat_div_mul_cancel hb
  have hdL : (1 + u₁ ^ 2) * (1 + u₂ ^ 2) ≠ 0 :=
    rat_mul_ne_zero (one_add_sq_ne_zero u₁) (one_add_sq_ne_zero u₂)
  have hdR1 : 0 < b ^ 2 + a ^ 2 :=
    add_pos_of_pos_of_nonneg (rat_pow_pos hb_pos 2) (rat_sq_nonneg a)
  have hdR2 : 0 < b ^ 2 + (a + 1) ^ 2 :=
    add_pos_of_pos_of_nonneg (rat_pow_pos hb_pos 2) (rat_sq_nonneg (a + 1))
  have hdR : (b ^ 2 + a ^ 2) * (b ^ 2 + (a + 1) ^ 2) ≠ 0 :=
    rat_mul_ne_zero (ne_of_gt hdR1) (ne_of_gt hdR2)
  rw [mul_assoc (2 : ℚ) (u₂ - u₁) (1 + u₁ * u₂), half_mul_two_mul_div hdL]
  apply rat_div_eq_div hdL hdR
  apply rat_mul_right_cancel hb4
  have hpolyL : ((u₂ - u₁) * (1 + u₁ * u₂)) *
        ((b ^ 2 + a ^ 2) * (b ^ 2 + (a + 1) ^ 2)) * (b ^ 2 * b ^ 2) =
      b * ((u₂ * b - u₁ * b) * (b ^ 2 + (u₁ * b) * (u₂ * b))) *
        ((b ^ 2 + a ^ 2) * (b ^ 2 + (a + 1) ^ 2)) := by ring
  have hpolyR : (b * (b ^ 2 + a * (a + 1))) *
        ((1 + u₁ ^ 2) * (1 + u₂ ^ 2)) * (b ^ 2 * b ^ 2) =
      (b * (b ^ 2 + a * (a + 1))) *
        ((b ^ 2 + (u₁ * b) ^ 2) * (b ^ 2 + (u₂ * b) ^ 2)) := by ring
  rw [hpolyL, hpolyR, hu₁, hu₂]
  ring

/-- **Equivalence Theorem**: Geometric Shoelace `dPiGeom B` and explicit rational series `dPi B`
coincide identically for all `B : ℕ`. -/
theorem dPiGeom_eq_dPi (B : ℕ) : dPiGeom B = dPi B := by
  by_cases hB : B = 0
  · subst hB
    unfold dPiGeom dPi shoelaceRange
    rw [Finset.sum_range_zero, Finset.sum_range_zero, mul_zero]
  · have hpos : 0 < B := by omega
    unfold dPiGeom dPi shoelaceRange
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.zero_add]
    exact sectorStep_rotorNode_eq_piSummand hpos k

theorem piSummand_pos {B : ℕ} (hB : 0 < B) (k : ℕ) : 0 < piSummand B k := by
  unfold piSummand
  have hb : (0 : ℚ) < (B : ℚ) := natCast_rat_pos hB
  have hb2 : (0 : ℚ) < (B : ℚ) ^ 2 := rat_pow_pos hb 2
  have hk : (0 : ℚ) ≤ (k : ℚ) := natCast_rat_nonneg k
  have hk1 : (0 : ℚ) ≤ (k : ℚ) + 1 := add_nonneg hk (le_of_lt zero_lt_one)
  have hnum : 0 < (B : ℚ) * ((B : ℚ) ^ 2 + (k : ℚ) * ((k : ℚ) + 1)) :=
    mul_pos hb (add_pos_of_pos_of_nonneg hb2 (mul_nonneg hk hk1))
  have hden1 : 0 < (B : ℚ) ^ 2 + (k : ℚ) ^ 2 :=
    add_pos_of_pos_of_nonneg hb2 (rat_sq_nonneg (k : ℚ))
  have hden2 : 0 < (B : ℚ) ^ 2 + ((k : ℚ) + 1) ^ 2 :=
    add_pos_of_pos_of_nonneg hb2 (rat_sq_nonneg ((k : ℚ) + 1))
  exact rat_div_pos hnum (mul_pos hden1 hden2)

/-- Choice-free positivity of a non-empty `Finset.range` sum of positive rationals. -/
theorem sum_range_pos_of_pos {n : ℕ} (hn : 0 < n) {f : ℕ → ℚ}
    (hf : ∀ k, 0 < f k) : 0 < (Finset.range n).sum f := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    by_cases hm : m = 0
    · subst hm
      rw [Finset.sum_range_zero, zero_add]
      exact hf 0
    · exact add_pos (ih (by omega)) (hf m)

/-- `dPi B` is strictly positive for every budget `B ≥ 1`. -/
theorem dPi_pos {B : ℕ} (hB : 0 < B) : 0 < dPi B := by
  unfold dPi
  have h4 : (0 : ℚ) < 4 := by norm_num
  exact mul_pos h4 (sum_range_pos_of_pos hB (piSummand_pos hB))

/-! ### Exact Benchmarks (Example 4.3 of the Manuscript) -/

theorem dE_one : dE 1 = 2 := by
  norm_num [dE]

theorem dPi_one : dPi 1 = 2 := by
  norm_num [dPi, piSummand, Finset.sum_range_succ, Finset.sum_range_zero]

theorem dE_two : dE 2 = 9 / 4 := by
  norm_num [dE]

theorem dPi_two : dPi 2 = 14 / 5 := by
  norm_num [dPi, piSummand, Finset.sum_range_succ, Finset.sum_range_zero]

end Valuation

end ConstructiveContinuum
