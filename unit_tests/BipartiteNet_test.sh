# 1. 编译 Stage 2 第一个模块
lake build ConstructiveContinuum.Holant.BipartiteNet

# 2. #eval 冒烟验证：K_{2,2} 分配律重连、4阶张量星图收缩、(3,4,5) 有理规范不变性与穿孔交叉项
lake env lean --stdin << 'EOF'
import ConstructiveContinuum.Holant.BipartiteNet

open ConstructiveContinuum Holant

-- (a) K_{2,2} 单腰瓶颈 vs 四元闭环展开
#eval (holantEval (K22WaistNet (3/2) (5/3) (7/5) (-1/2)),
       holantEval (K22CycleNet (3/2) (5/3) (7/5) (-1/2)))

-- (b) 4 阶 CP 张量直接求值 vs 二维二分 Levi 星图求值
def demoFactor (m α s : ℕ) : ℚ := ((m + 1 + 2 * α + s : ℕ) : ℚ) / 3
def demoBW (α : ℕ) : ℚ := if α = 0 then 2 else -1 / 2
#eval (cpTensorEval 4 2 demoBW demoFactor [1, 2, 0, 1],
       openHolantEval (leviStarOpenNet [3, 3, 3, 3] 2 demoBW demoFactor) [1, 2, 0, 1])

-- (c) (3, 4, 5) 凯莱有理旋子规范变换前后的二分网络求值恒等对比
def L0 (i α : ℕ) : ℚ := ((i + α + 1 : ℕ) : ℚ)
def R0 (α j : ℕ) : ℚ := ((2 * α + j + 1 : ℕ) : ℚ) / 2
def vecA (i : ℕ) : ℚ := if i = 0 then 3 else -2
def vecB (j : ℕ) : ℚ := if j = 0 then 5 / 2 else 1
#eval (holantEval (leviBilinearNet 2 2 2 L0 R0 vecA vecB),
       holantEval (leviBilinearNet 2 2 2
         (gaugeLeftFactor 2 L0 pythagGauge)
         (gaugeRightFactor 2 pythagGaugeInv R0) vecA vecB))
EOF