/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Valuation.Shoelace
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.NormNum

/-!
# Twin Budget-Driven Rational Constants (`e_B` and `π_B`)

File path: `ConstructiveContinuum/Valuation/TwinConstants.lean`

This file formalizes Definition 4.2 and Example 4.3 of the manuscript:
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

/-- **Rational Euler Base `e_B`** (Definition 4.2(1), Equation 7):
Compounding the elementary budget step `(B + 1) / B` across `B` steps (`1` at `B = 0`). -/
def dE (B : ℕ) : ℚ :=
  if B = 0 then 1 else (((B : ℚ) + 1) / (B : ℚ)) ^ B

theorem dE_of_pos {B : ℕ} (hB : 0 < B) :
    dE B = (((B : ℚ) + 1) / (B : ℚ)) ^ B := by
  unfold dE
  have hne : B ≠ 0 := Nat.ne_of_gt hB
  simp [hne]

/-- `dE B` is strictly positive for every `B : ℕ`. -/
theorem dE_pos (B : ℕ) : 0 < dE B := by
  by_cases hB : B = 0
  · simp [dE, hB]
  · have hpos : 0 < B := Nat.pos_of_ne_zero hB
    rw [dE_of_pos hpos]
    positivity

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
equals `piSummand B k` identically for `B > 0`. -/
theorem sectorStep_rotorNode_eq_piSummand {B : ℕ} (hB : 0 < B) (k : ℕ) :
    sectorStep (rotorNode B k) (rotorNode B (k + 1)) = piSummand B k := by
  unfold sectorStep rotorNode piSummand
  rw [wedge_cayleyRotor]
  have hb0 : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB)
  have hd1 : (B : ℚ) ^ 2 + (k : ℚ) ^ 2 ≠ 0 := by positivity
  have hd2 : (B : ℚ) ^ 2 + ((k : ℚ) + 1) ^ 2 ≠ 0 := by positivity
  have hc1 : 1 + ((k : ℚ) / (B : ℚ)) ^ 2 ≠ 0 := one_add_sq_ne_zero _
  have hc2 : 1 + (((k + 1 : ℕ) : ℚ) / (B : ℚ)) ^ 2 ≠ 0 := one_add_sq_ne_zero _
  field_simp [hb0, hd1, hd2, hc1, hc2]
  push_cast
  ring

/-- **Equivalence Theorem**: Geometric Shoelace `dPiGeom B` and explicit rational series `dPi B`
coincide identically for all `B : ℕ`. -/
theorem dPiGeom_eq_dPi (B : ℕ) : dPiGeom B = dPi B := by
  by_cases hB : B = 0
  · subst hB
    simp [dPiGeom, dPi, shoelaceRange]
  · have hpos : 0 < B := Nat.pos_of_ne_zero hB
    unfold dPiGeom dPi shoelaceRange
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    simp only [Nat.zero_add]
    exact sectorStep_rotorNode_eq_piSummand hpos k

theorem piSummand_pos {B : ℕ} (hB : 0 < B) (k : ℕ) : 0 < piSummand B k := by
  unfold piSummand
  have hb : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr hB
  positivity

/-- Choice-free positivity of a non-empty `Finset.range` sum of positive rationals. -/
theorem sum_range_pos_of_pos {n : ℕ} (hn : 0 < n) {f : ℕ → ℚ}
    (hf : ∀ k, 0 < f k) : 0 < (Finset.range n).sum f := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    by_cases hm : m = 0
    · subst hm
      simp [hf 0]
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      exact add_pos (ih hm_pos) (hf m)

/-- `dPi B` is strictly positive for every budget `B ≥ 1`. -/
theorem dPi_pos {B : ℕ} (hB : 0 < B) : 0 < dPi B := by
  unfold dPi
  have hsum : 0 < (Finset.range B).sum (fun k => piSummand B k) :=
    sum_range_pos_of_pos hB (piSummand_pos hB)
  exact mul_pos (by norm_num) hsum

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
