# 1. 编译新模块与全库回归验证
lake build ConstructiveContinuum.Core.SternBrocot ConstructiveContinuum.Valuation.HarmonicLog
lake build

# 2. #eval 冒烟检验：极分解双射、大素数/丢番图伪核的 (L_×, d_SB) 撕裂、以及 (17, 7) 合数势垒
lake env lean --stdin << 'EOF'
import ConstructiveContinuum.Core.SternBrocot

open ConstructiveContinuum SternBrocot

-- (a) 含负指数分数的全空间极分解往返验证: (6/5, 15/10) = (6/5, 3/2)
def testState : PrimeVec.State := ⟨PrimeVec.ofPosRatParts 6 5, PrimeVec.ofPosRatParts 15 10⟩
#eval (toPolar testState).1.toRat
#eval (toPolar testState).2
#eval (fromPolar (toPolar testState)).toRatPair

-- (b) 猎杀两类阿基米德伪核：(L_×, d_SB) 双时钟对比
-- 大素数相邻比 103/101: L_× 永远卡在 2，但 d_SB 暴涨至 51！
def uLargePrime : PrimeVec := PrimeVec.ofPosRatParts 103 101
#eval (uLargePrime.wordLen, sbClock uLargePrime, |uLargePrime.toRat - 1|)

-- 丢番图伪核 3^5 / 2^8 = 243 / 256: L_× = 13，d_SB = 28
def uDioph : PrimeVec := PrimeVec.ofPosRatParts 243 256
#eval (uDioph.wordLen, sbClock uDioph, |uDioph.toRat - 1|)

-- (c) (17, 7) 沿 Stern–Brocot 树的路径及其共享乘性预算 [0, 1, 1, 2, 2, 4, 2]
#eval (sbPath (pairToWord 17 7)).map (fun p => (p, natPairBudget p.1 p.2))
EOF