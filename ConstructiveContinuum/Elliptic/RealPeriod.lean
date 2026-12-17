/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Elliptic.RationalAGM
public import ConstructiveContinuum.Elliptic.WeierstrassModel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2-Division Cubic Isolation and Unified `i`-Free Real Period Engine (`RealPeriod`)

File path: `ConstructiveContinuum/Elliptic/RealPeriod.lean`

Constructs the purely rational (`ℚ`-valued, `Real`-free, `i`-free, `noncomputable`-free)
real period engine `Ω_{E, B} = [lo, hi] ⊂ ℚ_{>0}` for integral Weierstrass elliptic curves:
1. **2-Division Cubic & Discriminant Syzygy**: Proves `(2y + a₁x + a₃)² = P_E(x)` on `E`,
   `disc(P_E) = 16 Δ`, and `Δ > 0 → c₄ > 0`.
2. **Root Isolation**: Explicit Cauchy bound `cauchyBound` and fuel-driven rational bisection
   for both one-component (`Δ < 0`) and two-component (`Δ > 0`) curves.
3. **Unified `i`-Free Real Period Kernels**: `periodOneRoot`, `periodThreeRoots`,
   `realPeriodBox` (Track 1), and `realPeriodBoxFast` (Track 2) with `PosValid` certificates.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Elliptic

/-! ### 1. 2-Division Cubic and Discriminant Identities -/

namespace WeierstrassModel

/-- The completed 2-division cubic `P_E(x) = 4 x³ + b₂ x² + 2 b₄ x + b₆` over `ℚ`
satisfying `(2y + a₁ x + a₃)² = P_E(x)` on `E`. -/
def twoDivPoly (E : WeierstrassModel) (x : ℚ) : ℚ :=
  4 * x ^ 3 + (E.b₂ : ℚ) * x ^ 2 + 2 * (E.b₄ : ℚ) * x + (E.b₆ : ℚ)

/-- Derivative `P_E'(x) = 12 x² + 2 b₂ x + 2 b₄`. -/
def twoDivDeriv (E : WeierstrassModel) (x : ℚ) : ℚ :=
  12 * x ^ 2 + 2 * (E.b₂ : ℚ) * x + 2 * (E.b₄ : ℚ)

/-- **Exact Completion of the Square**:
Along `E(ℚ)` (`evalPoly x y = 0`), `(2 y + a₁ x + a₃)² = twoDivPoly x` holds identically. -/
theorem sq_two_mul_y_eq_twoDivPoly (E : WeierstrassModel) (x y : ℚ) :
    (2 * y + (E.a₁ : ℚ) * x + (E.a₃ : ℚ)) ^ 2 - E.twoDivPoly x =
      4 * E.evalPoly x y := by
  unfold twoDivPoly evalPoly b₂ b₄ b₆
  push_cast
  ring

/-- **Cubic Discriminant Identity**:
The polynomial discriminant of `4 x³ + b₂ x² + 2 b₄ x + b₆` equals `16 * E.disc` in `ℤ`. -/
theorem twoDivPoly_disc_eq (E : WeierstrassModel) :
    E.b₂ ^ 2 * (2 * E.b₄) ^ 2 - 4 * 4 * (2 * E.b₄) ^ 3 -
      4 * E.b₂ ^ 3 * E.b₆ - 27 * 4 ^ 2 * E.b₆ ^ 2 +
      18 * 4 * E.b₂ * (2 * E.b₄) * E.b₆ = 16 * E.disc := by
  unfold disc
  linear_combination 4 * E.b₂ ^ 2 * E.four_mul_b₈

/-- **Positive `c₄` Theorem for Two-Component Curves (`Δ > 0`)**:
Whenever `0 < E.disc`, the syzygy `c₄³ - c₆² = 1728 Δ` forces `0 < E.c₄`, guaranteeing two
distinct real critical points `(-b₂ ± √c₄) / 12` separating the three real roots `e₁ < e₂ < e₃`. -/
theorem c₄_pos_of_disc_pos {E : WeierstrassModel} (hΔ : 0 < E.disc) :
    0 < E.c₄ := by
  have hsyz := E.c₄_cube_sub_c₆_sq
  have hsq : 0 ≤ E.c₆ ^ 2 := sq_nonneg E.c₆
  have hcube_pos : 0 < E.c₄ ^ 3 := by linarith
  by_contra hle
  have hle' : E.c₄ ≤ 0 := le_of_not_gt hle
  have hc4_sq : 0 ≤ E.c₄ ^ 2 := sq_nonneg E.c₄
  have hcube_nonpos : E.c₄ ^ 3 ≤ 0 := by
    have h3 : E.c₄ ^ 3 = E.c₄ * E.c₄ ^ 2 := by ring
    rw [h3]
    exact mul_nonpos_of_nonpos_of_nonneg hle' hc4_sq
  linarith

/-- Number of real connected components `c_∞(E) ∈ {1, 2}`
(`2` when `Δ > 0`, `1` when `Δ < 0`). -/
def realComponents (E : WeierstrassModel) : ℕ :=
  if 0 < E.disc then 2 else 1

/-- Explicit rational Cauchy root bound `R_E > 0`: every real root of `twoDivPoly` lies
strictly inside `(-R_E, R_E)`. -/
def cauchyBound (E : WeierstrassModel) : ℚ :=
  1 + ((E.b₂.natAbs : ℚ) + 2 * (E.b₄.natAbs : ℚ) + (E.b₆.natAbs : ℚ)) / 4

theorem cauchyBound_pos (E : WeierstrassModel) : 0 < E.cauchyBound := by
  unfold cauchyBound
  positivity

end WeierstrassModel

/-! ### 2. Rational Root Isolation and Unified `i`-Free Real Period Kernels -/

/-- Isolate the unique real root `e₁` when `E.disc < 0` on `[-R_E, R_E]`. -/
def isolateUniqueRoot (E : WeierstrassModel) (steps : ℕ) : RatInterval :=
  let R := E.cauchyBound
  bisectIncreasing E.twoDivPoly steps ⟨-R, R⟩

/-- Isolate all three real roots `(e₁, e₂, e₃)` (`e₁ < e₂ < e₃`) when `0 < E.disc`, separated by
the exact rational critical barriers `x_± = (-b₂ ± √c₄_lower) / 12`. -/
def isolateThreeRoots (E : WeierstrassModel) (m steps : ℕ) :
    RatInterval × RatInterval × RatInterval :=
  let R := E.cauchyBound
  let s_lo := heronLower m (max (E.c₄ : ℚ) 1)
  let x_crit1 := (-(E.b₂ : ℚ) - s_lo) / 12
  let x_crit2 := (-(E.b₂ : ℚ) + s_lo) / 12
  let e₁ := bisectIncreasing E.twoDivPoly steps ⟨-R, x_crit1⟩
  let e₂ := bisectDecreasing E.twoDivPoly steps ⟨x_crit1, x_crit2⟩
  let e₃ := bisectIncreasing E.twoDivPoly steps ⟨x_crit2, R⟩
  (e₁, e₂, e₃)

/-- **Model-Aware `i`-Free Real Period Kernel for `Δ < 0` (`c_∞ = 1`, single real root `e₁`)**:
Computes `M = √(3 e₁² + (b₂/2) e₁ + b₄/2)` and evaluates
`Ω_E = (2 * piI) / AGM(2 √M, √(2 M + 3 e₁ + b₂ / 4))`. -/
def periodOneRoot (E : WeierstrassModel) (piI e₁ : RatInterval) (m agmSteps : ℕ) :
    RatInterval :=
  let floor : ℚ := (1 / 2 : ℚ) ^ (4 * m + 32)
  let b2_half : ℚ := (E.b₂ : ℚ) / 2
  let b4_half : ℚ := (E.b₄ : ℚ) / 2
  let b2_quarter : ℚ := (E.b₂ : ℚ) / 4
  let M_sq := clampPos floor
    (((e₁.sq.scale 3).add (e₁.scale b2_half)).add (RatInterval.point b4_half))
  let M := M_sq.sqrtBox m
  let A₀ := (M.sqrtBox m).scalePos 2
  let B₀_sq := clampPos floor
    (((M.scalePos 2).add (e₁.scale 3)).add (RatInterval.point b2_quarter))
  let B₀ := B₀_sq.sqrtBox m
  (piI.scalePos 2).divPos (agmBox m agmSteps A₀ B₀)

/-- **Two-Component Real Period Kernel for `Δ > 0` (`c_∞ = 2`, roots `e₁ < e₂ < e₃`)**:
Evaluates `Ω_E = (2 * piI) / AGM(√(e₃ - e₁), √(e₃ - e₂))`. -/
def periodThreeRoots (piI e₁ e₂ e₃ : RatInterval) (m agmSteps : ℕ) : RatInterval :=
  let floor : ℚ := (1 / 2 : ℚ) ^ (4 * m + 32)
  let d₃₁ := clampPos floor (e₃.sub e₁)
  let d₃₂ := clampPos floor (e₃.sub e₂)
  let A₀ := d₃₁.sqrtBox m
  let B₀ := d₃₂.sqrtBox m
  (piI.scalePos 2).divPos (agmBox m agmSteps A₀ B₀)

theorem periodOneRoot_posValid (E : WeierstrassModel) {piI : RatInterval}
    (hpi : piI.PosValid) (e₁ : RatInterval) (m agmSteps : ℕ) :
    (periodOneRoot E piI e₁ m agmSteps).PosValid := by
  unfold periodOneRoot
  dsimp only
  have hf : (0 : ℚ) < (1 / 2 : ℚ) ^ (4 * m + 32) := by positivity
  refine (hpi.scalePos (by norm_num)).divPos ?_
  refine agmBox_posValid m agmSteps ?_ ?_
  · exact (((clampPos_posValid hf _).sqrtBox m).sqrtBox m).scalePos (by norm_num)
  · exact (clampPos_posValid hf _).sqrtBox m

theorem periodThreeRoots_posValid {piI : RatInterval}
    (hpi : piI.PosValid) (e₁ e₂ e₃ : RatInterval) (m agmSteps : ℕ) :
    (periodThreeRoots piI e₁ e₂ e₃ m agmSteps).PosValid := by
  unfold periodThreeRoots
  dsimp only
  have hf : (0 : ℚ) < (1 / 2 : ℚ) ^ (4 * m + 32) := by positivity
  exact (hpi.scalePos (by norm_num)).divPos
    (agmBox_posValid m agmSteps
      ((clampPos_posValid hf _).sqrtBox m)
      ((clampPos_posValid hf _).sqrtBox m))

/-- **Track 1 Canonical Budget-Driven Real Period `realPeriodBox E B`**:
Uses `piBox B` (`TwinConstants.dPi B`), `6 * B + 18` rational bisection steps, `4` Heron
refinements, and `4` Gauss AGM iterations. -/
def realPeriodBox (E : WeierstrassModel) (B : ℕ) : RatInterval :=
  let B' := max B 1
  let piI := piBox B'
  let bisSteps := 6 * B' + 18
  if 0 < E.disc then
    let r := isolateThreeRoots E 4 bisSteps
    periodThreeRoots piI r.1 r.2.1 r.2.2 4 4
  else
    let e₁ := isolateUniqueRoot E bisSteps
    periodOneRoot E piI e₁ 4 4

/-- **Track 2 High-Precision Fast Real Period `realPeriodBoxFast E B`**:
Uses `piBoxFast B` (`O(16^{-B})` Cayley-Gregory `π`), `8 * B + 28` rational bisection steps,
`5` Heron refinements, and `5` Gauss AGM iterations. -/
def realPeriodBoxFast (E : WeierstrassModel) (B : ℕ) : RatInterval :=
  let B' := max B 1
  let piI := piBoxFast B'
  let bisSteps := 8 * B' + 28
  if 0 < E.disc then
    let r := isolateThreeRoots E 5 bisSteps
    periodThreeRoots piI r.1 r.2.1 r.2.2 5 5
  else
    let e₁ := isolateUniqueRoot E bisSteps
    periodOneRoot E piI e₁ 5 5

theorem realPeriodBox_posValid (E : WeierstrassModel) (B : ℕ) :
    (realPeriodBox E B).PosValid := by
  unfold realPeriodBox
  dsimp only
  split
  · exact periodThreeRoots_posValid (piBox_posValid _) _ _ _ 4 4
  · exact periodOneRoot_posValid E (piBox_posValid _) _ 4 4

theorem realPeriodBoxFast_posValid (E : WeierstrassModel) (B : ℕ) :
    (realPeriodBoxFast E B).PosValid := by
  unfold realPeriodBoxFast
  dsimp only
  split
  · exact periodThreeRoots_posValid (piBoxFast_posValid _) _ _ _ 5 5
  · exact periodOneRoot_posValid E (piBoxFast_posValid _) _ 5 5

end Elliptic

end ConstructiveContinuum
