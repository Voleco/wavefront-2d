# 1. 编译 Stage 1 收官模块（确认 0 error, 0 warning, 0 sorry）
lake build ConstructiveContinuum.Core.CubicalBochner

# 2. #eval 抽检：查看 (12, 5) 势垒复形的每条边及其精确整数曲率 κ_F^(2)(e)，以及数值 LHS vs RHS
lake env lean --stdin << 'EOF'
import ConstructiveContinuum.Core.CubicalBochner

open ConstructiveContinuum CubicalExamples

-- 查看 barrier12_5ComplexB2 的每条有向边、正方形屏蔽数 s(e) 与精确 Forman 曲率 κ_F^(2)(e)
#eval (List.range barrier12_5ComplexB2.numEdges).map fun e =>
  (e, barrier12_5ComplexB2.edgeAt e,
   barrier12_5ComplexB2.edgeSquareCount e,
   barrier12_5ComplexB2.formanCurv2D e)

-- 具体有理数上链 ω(e) = (e+1)/3 下的 Bochner SOS 左右两端精确值对比
def testOmega (e : ℕ) : ℚ := ((e + 1 : ℕ) : ℚ) / 3
#eval (barrier12_5ComplexB2.normSq0 (barrier12_5ComplexB2.d0Adj testOmega) +
         barrier12_5ComplexB2.normSq2 (barrier12_5ComplexB2.d1 testOmega),
       barrier12_5ComplexB2.bochnerForm testOmega +
         barrier12_5ComplexB2.formanQuadForm testOmega)
EOF