/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Elliptic.RealPeriod
import Mathlib.Tactic.NormNum

/-!
# Machine-Checked BSD Real Period Certificates (`PeriodCerts`)

File path: `ConstructiveContinuum/Elliptic/PeriodCerts.lean`

Purely rational machine-checked root brackets and real period enclosures matching LMFDB:
- **`11.a1`** (`r = 0, Δ = -161051 < 0`): `Ω = 1.2692093042... ∈ [126 / 100, 128 / 100]`
- **`571.a1`** (`r = 0, |Ш| = 4, Δ = -571 < 0`): `Ω = 0.68484698... ∈ [68 / 100, 69 / 100]`
- **`37.a1`** (`r = 1, Δ = +37 > 0`): `Ω = 5.9869172924... ∈ [598 / 100, 600 / 100]`
- **`389.a1`** (`r = 2, Δ = +389 > 0`): `Ω = 4.9603074366... ∈ [495 / 100, 497 / 100]`
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Elliptic

/-- Certified sign-change root bracket `e₁ ∈ [4264 / 1000, 4265 / 1000]` on `11.a1`. -/
theorem curve11a1_root_bracket :
    curve11a1.twoDivPoly (4264 / 1000) < 0 ∧ 0 < curve11a1.twoDivPoly (4265 / 1000) := by
  unfold WeierstrassModel.twoDivPoly WeierstrassModel.b₂ WeierstrassModel.b₄
    WeierstrassModel.b₆ curve11a1
  norm_num

/-- Certified sign-change root bracket `e₁ ∈ [35535 / 1000, 35536 / 1000]` on `571.a1`. -/
theorem curve571a1_root_bracket :
    curve571a1.twoDivPoly (35535 / 1000) < 0 ∧ 0 < curve571a1.twoDivPoly (35536 / 1000) := by
  unfold WeierstrassModel.twoDivPoly WeierstrassModel.b₂ WeierstrassModel.b₄
    WeierstrassModel.b₆ curve571a1
  norm_num

/-- Certified three-root sign changes on rank-`1` curve `37.a1`. -/
theorem curve37a1_root_brackets :
    curve37a1.twoDivPoly (-11072 / 10000) < 0 ∧ 0 < curve37a1.twoDivPoly (-11071 / 10000) ∧
    0 < curve37a1.twoDivPoly (2695 / 10000) ∧ curve37a1.twoDivPoly (2696 / 10000) < 0 ∧
    curve37a1.twoDivPoly (8375 / 10000) < 0 ∧ 0 < curve37a1.twoDivPoly (8376 / 10000) := by
  unfold WeierstrassModel.twoDivPoly WeierstrassModel.b₂ WeierstrassModel.b₄
    WeierstrassModel.b₆ curve37a1
  norm_num

/-- Certified three-root sign changes on rank-`2` curve `389.a1`. -/
theorem curve389a1_root_brackets :
    curve389a1.twoDivPoly (-20642 / 10000) < 0 ∧ 0 < curve389a1.twoDivPoly (-20641 / 10000) ∧
    0 < curve389a1.twoDivPoly (1331 / 10000) ∧ curve389a1.twoDivPoly (1332 / 10000) < 0 ∧
    curve389a1.twoDivPoly (9310 / 10000) < 0 ∧ 0 < curve389a1.twoDivPoly (9311 / 10000) := by
  unfold WeierstrassModel.twoDivPoly WeierstrassModel.b₂ WeierstrassModel.b₄
    WeierstrassModel.b₆ curve389a1
  norm_num

/-- **Rank-`0` (`11.a1`) Certified Real Period Enclosure**:
Proves `Ω(11.a1) ∈ [126 / 100, 128 / 100]` (`1.2692093...`) purely in rational arithmetic. -/
theorem period_curve11a1_certified :
    let Ω := periodOneRoot curve11a1 (piBoxFast 2) ⟨4264 / 1000, 4265 / 1000⟩ 2 2
    (126 / 100 : ℚ) < Ω.lo ∧ Ω.hi < (128 / 100 : ℚ) := by
  decide

/-- **Phantom-State Benchmark (`571.a1`, `|Ш| = 4`) Certified Real Period Enclosure**:
Proves `Ω(571.a1) ∈ [68 / 100, 69 / 100]` (`0.6848469...`) purely in rational arithmetic. -/
theorem period_curve571a1_certified :
    let Ω := periodOneRoot curve571a1 (piBoxFast 2) ⟨35535 / 1000, 35536 / 1000⟩ 2 2
    (68 / 100 : ℚ) < Ω.lo ∧ Ω.hi < (69 / 100 : ℚ) := by
  decide

/-- **Rank-`1` (`37.a1`) Certified Real Period Enclosure**:
Proves `Ω(37.a1) ∈ [598 / 100, 600 / 100]` (`5.9869172...`) purely in rational arithmetic. -/
theorem period_curve37a1_certified :
    let Ω := periodThreeRoots (piBoxFast 2)
      ⟨-11072 / 10000, -11071 / 10000⟩
      ⟨2695 / 10000, 2696 / 10000⟩
      ⟨8375 / 10000, 8376 / 10000⟩ 2 2
    (598 / 100 : ℚ) < Ω.lo ∧ Ω.hi < (600 / 100 : ℚ) := by
  decide

/-- **Rank-`2` (`389.a1`) Certified Real Period Enclosure**:
Proves `Ω(389.a1) ∈ [495 / 100, 497 / 100]` (`4.9603074...`) purely in rational arithmetic. -/
theorem period_curve389a1_certified :
    let Ω := periodThreeRoots (piBoxFast 2)
      ⟨-20642 / 10000, -20641 / 10000⟩
      ⟨1331 / 10000, 1332 / 10000⟩
      ⟨9310 / 10000, 9311 / 10000⟩ 2 2
    (495 / 100 : ℚ) < Ω.lo ∧ Ω.hi < (497 / 100 : ℚ) := by
  decide

end Elliptic

end ConstructiveContinuum
