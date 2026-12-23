/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Core.PrimeVec
public import ConstructiveContinuum.Core.WordMetric
public import ConstructiveContinuum.Valuation.JustIntonationOctave
public import ConstructiveContinuum.Horizon.PrimePoleUnwinding
public import ConstructiveContinuum.Horizon.BernoulliFaulhaber
public import ConstructiveContinuum.Horizon.BesselStokesBarrier
public import ConstructiveContinuum.Horizon.HomomorphismBoundary
public import ConstructiveContinuum.Holant.BarrierBreakCert
public meta import ConstructiveContinuum.Holant.BarrierBreakCert
public meta import ConstructiveContinuum.Core.PrimeVec
public meta import ConstructiveContinuum.Core.WordMetric
public meta import ConstructiveContinuum.Valuation.JustIntonationOctave
public meta import ConstructiveContinuum.Horizon.PrimePoleUnwinding
public meta import ConstructiveContinuum.Horizon.BernoulliFaulhaber
public meta import ConstructiveContinuum.Horizon.BesselStokesBarrier
public meta import ConstructiveContinuum.Horizon.HomomorphismBoundary
import ConstructiveContinuum.Valuation.TwinConstants
import ConstructiveContinuum.Valuation.Shoelace

/-!
# Evaluation Benchmark and Octave Regression Suite (`EvalBench`)

File path: `ConstructiveContinuum/Compute/EvalBench.lean`

Interactive computation tests (`#eval`) covering:
1. Core `PrimeVec` arithmetic and Gromov cancellation;
2. Pure-octave (`m = 2, 3, 4`, i.e. `N = 4, 8, 16`) Catalan--Clifford regressions, Cayley
   folding, and carry drift `Δ₂^{oct}`;
3. Constructive Bernoulli calculus, Bessel--Stokes Wronskian invariance, and primitive
   cross-true touchstone checks.
-/

@[expose] public section

namespace ConstructiveContinuum.Compute

open ConstructiveContinuum PrimeVec Valuation Horizon Clifford Holant

set_option linter.hashCommand false

/-! ### 1. Core `PrimeVec` & Gromov Cancellation -/

/-- Sample branch `x = 2³ · 3⁻¹ = 8/3`. -/
meta def sampleX : PrimeVec := single Primes.p2 3 + single Primes.p3 (-1)

/-- Sample branch `w = 2⁻² · 5¹ = 5/4`. -/
meta def sampleW : PrimeVec := single Primes.p2 (-2) + single Primes.p5 1

#eval sampleX.toRat                  -- 8 / 3
#eval sampleW.toRat                  -- 5 / 4
#eval (sampleX + sampleW).toRat      -- 10 / 3
#eval wordLen sampleX                -- 4
#eval wordLen sampleW                -- 3
#eval cancelFactor sampleX sampleW   -- 2
#eval wordLen (sampleX + sampleW)    -- 3

/-! ### 2. Pure-Octave (`m = 2, 3, 4`) Regressions -/

/-- Octave regression bundle at `N = 2^m`:
`(N, A_N = 2 Cat(N - 1), E_{2N}(W_step) = 1 / C(N, 2), ∏_{2^m}^{2^{m+1}-1} 𝒞_k = 2)`. -/
meta def octaveBench (m : ℕ) : ℕ × ℤ × ℚ × ℚ :=
  let N := 2 ^ m
  (N,
   gammaCharge (stepStateW N) N (2 * N),
   cutFlux (stepStateW N) N (2 * N) (2 * N),
   intervalProd cayleyStep N (2 * N))

/-- info: (4, 10, 1 / 6, 2) -/
#guard_msgs in
#eval octaveBench 2

/-- info: (8, 858, 1 / 28, 2) -/
#guard_msgs in
#eval octaveBench 3

/-- info: (16, 19389690, 1 / 120, 2) -/
#guard_msgs in
#eval octaveBench 4

/-- info: (5 / 4, 1 / 6) -/
#guard_msgs in
#eval (justGen Primes.p5, octaveDelta2 (stepStateW 4) 2)

/-! ### 3. Bernoulli, Bessel--Stokes, and Cross-True Touchstone Checks -/

/-- info: [1, -1 / 2, 1 / 6, 0, -1 / 30, 0, 1 / 42] -/
#guard_msgs in
#eval bernoulliList 6

/-- info: [-1 / 2, 0, 0, 0] -/
#guard_msgs in
#eval [0, 1, 2, 3].map (wronskianSeries besselCoeffI (besselCoeffK (577 / 1000)))

/-- info: (0, 277 / 105) -/
#guard_msgs in
#eval (gammaCharge (primitiveCrossKernel 2) 4 8, addSlot (primitiveCrossKernel 2) 4 8)

-- 检查所有核心定理仅依赖 Lean 标准公理（无 sorryAx / 无 ofReduceBool）：
#print axioms Valuation.dPiGeom_eq_dPi
#print axioms Valuation.normSq_cayleyRotor

/-! ### 4. Stage 2 Bipartite Holant, Open-Port Schur & Barrier-Breaking Regressions -/

/-- info: (57 / 20, 57 / 20, -1) -/
#guard_msgs in
#eval (holantEval (K22WaistNet (3 / 2) (5 / 3) (7 / 5) (-1 / 2)),
       holantEval (K22CycleNet (3 / 2) (5 / 3) (7 / 5) (-1 / 2)),
       det2x2 puncturedK22Weight)

/-- info: (2 / 3, 2 / 9) -/
#guard_msgs in
#eval (cmatReTable (schurInv (1 - demoCyclicOpenNet.effBoundaryOp)) 0 0,
       cmatReTable (schurInv (1 - demoCyclicOpenNet.effBoundaryOp)) 0 1)

meta def barrierBreakBench : ℚ × ℚ × ℚ × ℚ :=
  let gCross2 := liftDualRegisterState (crossTrueKernel 2) 2 4
  let N_577 := concreteBarrierN2 (-577 / 1000)
  (N_577 gCross2,
   N_577 (candidateGroupElem 577 1000),
   N_577 (candidateGroupElem 578 1000),
   N_577 (gCross2.1, gCross2.2) - N_577 (gCross2.1, 0) -
     N_577 ((0, 0), gCross2.2) + N_577 ((0, 0), 0))

/-- info: (0, 0, 1, -8 / 3) -/
#guard_msgs in
#eval barrierBreakBench

end ConstructiveContinuum.Compute
