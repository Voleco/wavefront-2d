# 1. 编译检查（确认 0 error, 0 warning, 0 sorry）
lake build ConstructiveContinuum.Core.CubicalComplex

# 2. #eval 抽检：查看 (12, 5) 势垒复形的存活顶点、去重边、存活正方形与空心立方体秩数据
lake env lean --stdin << 'EOF'
import ConstructiveContinuum.Core.CubicalComplex

open ConstructiveContinuum CubicalExamples

-- (a) 空心三维立方体 ∂[0,1]³：rank(∂₁) = 7, rank(∂₂) = 5, (β₀, β₁, β₂) = (1, 0, 1)
#eval (CubicalComplex2D.ratMatrixRank hollowCubeComplex.boundary1Mat,
       CubicalComplex2D.ratMatrixRank hollowCubeComplex.boundary2Mat,
       hollowCubeComplex.betti0, hollowCubeComplex.betti1, hollowCubeComplex.betti2)

-- (b) 共享预算 B=2 下绕过 (12, 5) 势垒的双结构复形（2 个乘性对易正方形 + 1 条加性剪切桥）
#eval barrier12_5ComplexB2.vertices
#eval barrier12_5ComplexB2.edges
#eval barrier12_5ComplexB2.squares
#eval (barrier12_5ComplexB2.betti0, barrier12_5ComplexB2.betti1,
       (List.range barrier12_5ComplexB2.numEdges).map barrier12_5ComplexB2.edgeSquareCount)
EOF