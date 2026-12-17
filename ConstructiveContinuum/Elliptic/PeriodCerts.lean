/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Elliptic.RealPeriod
meta import ConstructiveContinuum.Elliptic.RealPeriod
import Mathlib.Tactic.NormNum

/-!
# Machine-Checked BSD Real Period Certificates (`PeriodCerts`)
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Elliptic

/-- Helper tactic: peels `scaleSqrtSeed` and `atanEvenSum` bottom-up via `norm_num`. -/
local macro "cert_period" : tactic => `(tactic| (
  dsimp only
  simp only [periodOneRoot, periodThreeRoots, agmBox, agmIter, agmStep,
    piBoxFast, atanBox, atanEvenSum, atanPairTerm,
    clampPos, RatInterval.sqrtBox, heronLower, heronUpper, heronIter, heronStep,
    RatInterval.divPos, RatInterval.mulPos, RatInterval.scalePos, RatInterval.scale,
    RatInterval.add, RatInterval.sub, RatInterval.sq, RatInterval.hull, RatInterval.point,
    WeierstrassModel.b₂, WeierstrassModel.b₄,
    curve11a1, curve571a1, curve37a1, curve389a1]
  repeat (
    try norm_num
    simp (discharger := norm_num) only
      [atanEvenSum, atanPairTerm,
       scaleSqrtSeed_mul2, scaleSqrtSeed_div2, scaleSqrtSeed_stop]
  )
  norm_num))

/-- Certified three-root sign changes on rank-`1` curve `37.a1`. -/
theorem curve37a1_root_brackets :
    curve37a1.twoDivPoly (-11072 / 10000) < 0 ∧ 0 < curve37a1.twoDivPoly (-11071 / 10000) ∧
    0 < curve37a1.twoDivPoly (2695 / 10000) ∧ curve37a1.twoDivPoly (2696 / 10000) < 0 ∧
    curve37a1.twoDivPoly (8375 / 10000) < 0 ∧ 0 < curve37a1.twoDivPoly (8376 / 10000) := by
  unfold WeierstrassModel.twoDivPoly WeierstrassModel.b₂ WeierstrassModel.b₄
    WeierstrassModel.b₆ curve37a1
  norm_num

/-- **Rank-`1` (`37.a1`) Certified Real Period Enclosure** (pure `norm_num`, zero `ofReduceBool`). -/
theorem period_curve37a1_certified :
    let Ω := periodThreeRoots (piBoxFast 2)
      ⟨-11072 / 10000, -11071 / 10000⟩
      ⟨2695 / 10000, 2696 / 10000⟩
      ⟨8375 / 10000, 8376 / 10000⟩ 1 2
    (598 / 100 : ℚ) < Ω.lo ∧ Ω.hi < (600 / 100 : ℚ) := by
  cert_period

#eval isolateUniqueRoot curve11a1 18
#eval isolateUniqueRoot curve571a1 18
#eval isolateThreeRoots curve389a1 3 18

end Elliptic

end ConstructiveContinuum