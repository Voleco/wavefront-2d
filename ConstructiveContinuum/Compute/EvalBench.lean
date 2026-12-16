/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Core.PrimeVec
public import ConstructiveContinuum.Core.WordMetric
public meta import ConstructiveContinuum.Core.PrimeVec
public meta import ConstructiveContinuum.Core.WordMetric
import ConstructiveContinuum.Valuation.TwinConstants
import ConstructiveContinuum.Valuation.Shoelace

/-!
# Evaluation Benchmark and Axiom Audit

File path: `ConstructiveContinuum/Compute/EvalBench.lean`

Interactive computation tests (`#eval`) and constructive axiom verification (`#print axioms`).
-/

@[expose] public section

namespace ConstructiveContinuum.Compute

open ConstructiveContinuum PrimeVec

set_option linter.hashCommand false

/-- Sample branch `x = 2³ · 3⁻¹ = 8/3`. -/
meta def sampleX : PrimeVec := single Primes.p2 3 + single Primes.p3 (-1)

/-- Sample branch `w = 2⁻² · 5¹ = 5/4`. -/
meta def sampleW : PrimeVec := single Primes.p2 (-2) + single Primes.p5 1

#eval sampleX.toRat                  -- (8 : ℚ)/3
#eval sampleW.toRat                  -- (5 : ℚ)/4
#eval (sampleX + sampleW).toRat      -- (10 : ℚ)/3
#eval wordLen sampleX                -- 4
#eval wordLen sampleW                -- 3
#eval cancelFactor sampleX sampleW   -- 2
#eval wordLen (sampleX + sampleW)    -- 3

-- 验证核心定理只依赖 [propext, Quot.sound]，彻底无 Classical.choice：
#print axioms wordLen_add_eq
#print axioms cancelFactor_le_min

#print axioms Valuation.dPiGeom_eq_dPi
#print axioms Valuation.normSq_cayleyRotor

end ConstructiveContinuum.Compute
