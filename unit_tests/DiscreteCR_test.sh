lake build ConstructiveContinuum.Valuation.DiscreteCR
lake env lean --stdin << 'EOF'
import ConstructiveContinuum.Valuation.DiscreteCR

open ConstructiveContinuum Valuation

def Z (i j : ℕ) : RatPoint := (((i + j : ℕ) : ℚ) / 2, ((i : ℚ) - (j : ℚ)) / 2)
def Z2 (i j : ℕ) : RatPoint := planarMul (Z i j) (Z i j)

-- (1) Z² 在面元 (3, 1) 上的 ∂̄ 缺陷（应为 (0, 0)）与对角拉普拉斯（应为 (0, 0)）
#eval (dbar (· + 1) Z2 3 1, diagLaplacian (· + 1) Z2 3 1)

-- (2) 3×3 网格刺穿中心面元 (1, 1) 后的 Green-鞋带左右两端精确核对
def K := (rectPlaquettes 3 3).filter fun p => decide (p ∉ [(1, 1)])
#eval ((K.map fun p => normSq (angDiff (· + 1) Z2 p.1 p.2) + normSq (radDiff (· + 1) Z2 p.1 p.2)).sum,
       4 * rectBoundaryArea (· + 1) Z2 0 0 3 3 - 4 * shoelaceArea (plaquetteBoundary (· + 1) Z2 1 1))
EOF