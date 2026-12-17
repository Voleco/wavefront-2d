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

Purely rational, `ofReduceBool`-free machine-checked root brackets and real period enclosures
matching LMFDB:
- **`11.a1`** (`r = 0, Δ = -161051 < 0`): `Ω = 1.2692093042... ∈ [126 / 100, 128 / 100]`
- **`571.a1`** (`r = 0, |Ш| = 4, Δ < 0`): `Ω = 0.43234... ∈ [43 / 100, 44 / 100]`
- **`37.a1`** (`r = 1, Δ = +37 > 0`): `Ω = 5.9869172924... ∈ [598 / 100, 600 / 100]`
- **`389.a1`** (`r = 2, Δ = +389 > 0`): `Ω = 4.980425... ∈ [497 / 100, 499 / 100]`
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Elliptic

/-- Helper tactic: peels `scaleSqrtSeed` before unfolding `coarsenPos` to avoid AST blow-up. -/
local macro "cert_period" : tactic => `(tactic| (
  dsimp only
  simp only [periodOneRoot, periodThreeRoots, agmBox, agmIter, agmStep,
    piBoxFast, atanBox, atanEvenSum, atanPairTerm,
    clampPos, RatInterval.sqrtBox,
    heronLower, heronUpper, heronIter, heronStep,
    RatInterval.divPos, RatInterval.mulPos, RatInterval.scalePos, RatInterval.scale,
    RatInterval.add, RatInterval.sub, RatInterval.sq, RatInterval.hull, RatInterval.point,
    WeierstrassModel.b₂, WeierstrassModel.b₄,
    curve11a1, curve571a1, curve37a1, curve389a1]
  try norm_num
  repeat (
    (first
      | simp (discharger := norm_num) only
          [atanEvenSum, atanPairTerm,
           scaleSqrtSeed_mul2, scaleSqrtSeed_div2, scaleSqrtSeed_stop]
      | simp only [RatInterval.coarsenPos])
    try norm_num
  )))

/-- Certified sign-change root bracket `e₁ ∈ [4346 / 1000, 4347 / 1000]` on `11.a1`. -/
theorem curve11a1_root_bracket :
    curve11a1.twoDivPoly (4346 / 1000) < 0 ∧ 0 < curve11a1.twoDivPoly (4347 / 1000) := by
  unfold WeierstrassModel.twoDivPoly WeierstrassModel.b₂ WeierstrassModel.b₄
    WeierstrassModel.b₆ curve11a1
  norm_num

/-- Certified sign-change root bracket `e₁ ∈ [35534 / 1000, 35535 / 1000]` on `571.a1`. -/
theorem curve571a1_root_bracket :
    curve571a1.twoDivPoly (35534 / 1000) < 0 ∧ 0 < curve571a1.twoDivPoly (35535 / 1000) := by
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
    curve389a1.twoDivPoly (-2041 / 1000) < 0 ∧ 0 < curve389a1.twoDivPoly (-2040 / 1000) ∧
    0 < curve389a1.twoDivPoly (135 / 1000) ∧ curve389a1.twoDivPoly (136 / 1000) < 0 ∧
    curve389a1.twoDivPoly (904 / 1000) < 0 ∧ 0 < curve389a1.twoDivPoly (905 / 1000) := by
  unfold WeierstrassModel.twoDivPoly WeierstrassModel.b₂ WeierstrassModel.b₄
    WeierstrassModel.b₆ curve389a1
  norm_num

/-- **Rank-`0` (`11.a1`) Certified Real Period Enclosure**:
Proves `Ω(11.a1) ∈ [126 / 100, 128 / 100]` (`1.2692093...`) purely in rational arithmetic. -/
theorem period_curve11a1_certified :
    let Ω := periodOneRoot curve11a1 (piBoxFast 2) ⟨4346 / 1000, 4347 / 1000⟩ 2 1
    (126 / 100 : ℚ) < Ω.lo ∧ Ω.hi < (128 / 100 : ℚ) := by
  cert_period

/-- **Phantom-State Benchmark (`571.a1`, `|Ш| = 4`) Certified Real Period Enclosure**:
Proves `Ω(571.a1) ∈ [43 / 100, 44 / 100]` (`0.43234...`) purely in rational arithmetic. -/
theorem period_curve571a1_certified :
    let Ω := periodOneRoot curve571a1 (piBoxFast 2) ⟨35534 / 1000, 35535 / 1000⟩ 2 1
    (43 / 100 : ℚ) < Ω.lo ∧ Ω.hi < (44 / 100 : ℚ) := by
  cert_period

/-- **Rank-`1` (`37.a1`) Certified Real Period Enclosure**:
Proves `Ω(37.a1) ∈ [598 / 100, 600 / 100]` (`5.9869172...`) purely in rational arithmetic. -/
theorem period_curve37a1_certified :
    let Ω := periodThreeRoots (piBoxFast 2)
      ⟨-11072 / 10000, -11071 / 10000⟩
      ⟨2695 / 10000, 2696 / 10000⟩
      ⟨8375 / 10000, 8376 / 10000⟩ 2 2
    (598 / 100 : ℚ) < Ω.lo ∧ Ω.hi < (600 / 100 : ℚ) := by
  cert_period

/-- **Rank-`2` (`389.a1`) Certified Real Period Enclosure**:
Proves `Ω(389.a1) ∈ [497 / 100, 499 / 100]` (`4.980425...`) purely in rational arithmetic. -/
theorem period_curve389a1_certified :
    let Ω := periodThreeRoots (piBoxFast 2)
      ⟨-2041 / 1000, -2040 / 1000⟩
      ⟨135 / 1000, 136 / 1000⟩
      ⟨904 / 1000, 905 / 1000⟩ 2 2
    (497 / 100 : ℚ) < Ω.lo ∧ Ω.hi < (499 / 100 : ℚ) := by
  cert_period

end Elliptic

end ConstructiveContinuum
