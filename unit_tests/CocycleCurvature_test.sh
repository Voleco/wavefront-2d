lake build ConstructiveContinuum.Valuation.CocycleCurvature
# #eval 冒烟验证：B=2,3 上 bdLog 零缺陷 vs trapHPotential 残差与 cocycleCurvature 逐点精确相等
lake env lean --stdin << 'EOF'
import ConstructiveContinuum.Valuation.CocycleCurvature

open ConstructiveContinuum Valuation

def stTest : PrimeVec.State := ⟨PrimeVec.single Primes.p2 2, PrimeVec.single Primes.p3 1⟩

-- (1) 验证 B = 2, 3 上 bdLog 的 ∂̄_2 缺陷与 (bdLog)² 的 ∂̄_3 缺陷（全部恒为 (0, 0)）
#eval (dbarState Primes.p2 (bdLog 2) stTest,
       dbarState Primes.p3 (bdLog 3) stTest,
       dbar (primeStep Primes.p2) (fun a b => planarMul (bdLog2D 3 a b) (bdLog2D 3 a b)) stTest.x stTest.w)

-- (2) 验证 trapHPotential 在素数 p=2, (x,w)=(3,5) 上的 ∂̄_2 与 cocycleCurvature 完全一致
#eval (dbar (natMulStep 2) trapHPotential 3 5,
       cocycleCurvature 2 3 5)

-- (3) 验证对角线 x = w = 4 处实部残差恒为 0，虚部严格 > 0
#eval dbar (natMulStep 3) trapHPotential 4 4
EOF