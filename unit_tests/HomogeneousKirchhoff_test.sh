# 1. 编译模块确认 0 error, 0 warning, 0 sorry
lake build ConstructiveContinuum.Core.HomogeneousKirchhoff

# 2. #eval 冒烟测试：查看共享预算 B=2 自适应前沿节点、偶/奇通道通量与离散高斯散度律
lake env lean --stdin << 'EOF'
import ConstructiveContinuum.Core.HomogeneousKirchhoff

open ConstructiveContinuum HomogeneousKirchhoff

-- (a) 共享预算 B=2 (fuel=6) 从 (1,1) 出发的自适应剪枝前沿（含合数势垒点 (12,5)、(5,12) 等）
def cutB2 : CutTree := CutTree.bySharedBudget 6 2 (1, 1)
#eval (cutB2.frontierNodes (1, 1)).length
#eval cutB2.frontierNodes (1, 1)

-- (b) 混合奇偶流 Ψ = 3 * hypDensity + 5 * chiralKirchhoff 在对称切口 vs 右半子树上的精确总荷
def mixedFlow (p : ℕ × ℕ) : ℚ := 3 * hypDensity p + 5 * chiralKirchhoff p
#eval ((cutB2.frontierNodes (1, 1)).map mixedFlow).sum
#eval (((CutTree.bySharedBudget 5 2 (2, 1)).frontierNodes (2, 1)).map mixedFlow).sum

-- (c) 带破缺源的非守恒测试函数 f(x,w) = 1/(x + w)：检验离散高斯散度律 root - frontier = internalDefects
def testBroken (p : ℕ × ℕ) : ℚ := 1 / ((p.1 + p.2 : ℕ) : ℚ)
#eval (testBroken (1, 1) - ((cutB2.frontierNodes (1, 1)).map testBroken).sum,
       ((cutB2.internalNodes (1, 1)).map (kirchhoffDefect testBroken)).sum)
EOF