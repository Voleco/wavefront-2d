# 1. 编译检查（确认 0 error, 0 warning, 0 sorry）
lake build ConstructiveContinuum.Holant.OpenSchurHolant

# 2. #eval 抽检：对比 5×5 含 β₁=1 三元闭环全局求逆左上块 vs 2×2 舒尔消元边界有效算子求逆
lake env lean --stdin << 'EOF'
import ConstructiveContinuum.Holant.OpenSchurHolant

open ConstructiveContinuum Holant Clifford

-- (a) 查看压缩后的 2×2 边界有效算子 H_eff(∂)
#eval demoCyclicOpenNet.effBoundaryOp

-- (b) 对比 5×5 全局 schurInv 左上角 2×2 块 vs 2×2 边界 schurInv(1 - H_eff(∂))
def globalTopLeft : CMat 2 :=
  CMat.mk fun i j => schurInv (1 - demoCyclicOpenNet.fullMat) (inlPort i) (inlPort j)
#eval globalTopLeft
#eval schurInv (1 - demoCyclicOpenNet.effBoundaryOp)
#eval decide (globalTopLeft = schurInv (1 - demoCyclicOpenNet.effBoundaryOp))
EOF