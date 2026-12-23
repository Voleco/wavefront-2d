# 1. 编译决战模块（确认 0 error, 0 warning, 0 sorry）
lake build ConstructiveContinuum.Holant.BarrierBreakCert

# 2. #eval 实测抽检：规范核 = 0、交叉真态 = 0、纯乘性槽 = 0、候选值严格分离、二阶混合差分 = -8/3 ≠ 0
lake env lean --stdin << 'EOF'
import ConstructiveContinuum.Holant.BarrierBreakCert

open ConstructiveContinuum Horizon Holant

def gCross2 : DualRegisterGroup := liftDualRegisterState (crossTrueKernel 2) 2 4
-- 针对有理候选 γ ?= 577 / 1000 调谐斜率 c_A = -577 / 1000
def N_577 : DualRegisterGroup → ℚ := concreteBarrierN2 (-577 / 1000)

-- (a) 查看 gCross2 = ((0, 8/3), Υ_cross) 及 Υ_cross 在 p=2, p=3 处的指数 (8, -4)
#eval (gCross2.1, gCross2.2 Primes.p2, gCross2.2 Primes.p3)

-- (b) 规范偶极基 G_{3,4}、交叉真态 gCross2 与任意纯乘性态 inrMultSlot 全部精确输出 0
def gGauge : DualRegisterGroup := liftDualRegisterState (gaugeBasisElem 2 3 4) 2 4
#eval (N_577 gGauge, N_577 gCross2, N_577 (inrMultSlot (PrimeVec.ofPosNat 120)))

-- (c) 有理候选态分离：577/1000 精确归零，而偏离 578/1000 输出 1/1000 ≠ 0！
#eval (N_577 (candidateGroupElem 577 1000), N_577 (candidateGroupElem 578 1000))

-- (d) 二阶混合差分 = -8/3 (< 0) 与 k = ±1 陪集平移破缺 (-577, -16/3)
#eval (N_577 (gCross2.1, gCross2.2) - N_577 (gCross2.1, 0) -
         N_577 ((0, 0), gCross2.2) + N_577 ((0, 0), 0),
       N_577 (((1000, 577 + gCross2.1.2), (1 : ℤ) • gCross2.2)),
       N_577 (((1000, 577 - gCross2.1.2), (-1 : ℤ) • gCross2.2)))
EOF