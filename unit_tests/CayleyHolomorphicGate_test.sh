lake build ConstructiveContinuum.Valuation.CayleyHolomorphicGate
#  #eval 冒烟检验：临界线 σ=1/2 模方恒为 1，偏离临界线严格正负偏离，网格波 ∂̄ = (0, 0)
lake env lean --stdin << 'EOF'
import ConstructiveContinuum.Valuation.CayleyHolomorphicGate

open ConstructiveContinuum Valuation

-- (1) 检验 σ = 1/2 (幺正 = 1), σ = 3/4 (扩张 > 1), σ = 1/4 (耗散 < 1) 在 τ = 2/3 处的模方
#eval (normSq (gateRad (spectralParam (1/2) (2/3))),
       normSq (gateRad (spectralParam (3/4) (2/3))),
       normSq (gateRad (spectralParam (1/4) (2/3))))

-- (2) 检验 cayleyGridWave 在非对称参数 (σ=3/4, τ=2/3) 下面元 (2, 1) 的 ∂̄ 与对角拉普拉斯（均应为 (0, 0)）
def zTest := spectralParam (3/4) (2/3)
#eval (dbar (· + 1) (cayleyGridWave zTest) 2 1,
       diagLaplacian (· + 1) (cayleyGridWave zTest) 2 1)
EOF