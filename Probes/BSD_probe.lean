import ConstructiveContinuum.Elliptic.HigherWeightKernels

open ConstructiveContinuum.Elliptic

def ratToDec (q : ℚ) (digits : ℕ := 6) : String :=
  let neg := q.num < 0
  let scale : ℕ := 10 ^ digits
  let scaled : ℕ := (q.num.natAbs * scale) / q.den
  let intPart := scaled / scale
  let fracPart := scaled % scale
  let fracStr := toString fracPart
  let pad := String.ofList (List.replicate (digits - fracStr.length) '0')
  (if neg then "-" else "") ++ toString intPart ++ "." ++ pad ++ fracStr

def fmtBox (I : RatInterval) (digits : ℕ := 6) : String :=
  s!"[{ratToDec I.lo digits}, {ratToDec I.hi digits}]  (width ≈ {ratToDec I.width digits})"

/-- 轻量实周期（用 m=2, agm=2 避免无 coarsen 时的分母爆炸）。 -/
def fastPeriodLight (E : WeierstrassModel) : RatInterval :=
  let piI := piBoxFast 3
  if 0 < E.disc then
    let r := isolateThreeRoots E 2 18
    periodThreeRoots piI r.1 r.2.1 r.2.2 2 2
  else
    let e₁ := isolateUniqueRoot E 18
    periodOneRoot E piI e₁ 2 2

def main : IO Unit := do
  IO.println "=== 1. Rank-0 BSD 全链路闭环验证 (11.a1 & 571.a1) ==="

  let l11 := lValueRank0Box spec11a1 12
  let om11 := fastPeriodLight curve11a1
  let sha11 := (l11.scalePos 25).divPos (om11.scalePos (curve11a1.tamagawaProduct : ℚ))
  IO.println s!"11.a1  L(E, 1)  ∈ {fmtBox l11}   (LMFDB ≈ 0.253842)"
  IO.println s!"11.a1  Ω_E      ∈ {fmtBox om11}   (LMFDB ≈ 1.269209)"
  IO.println s!"11.a1  |Ш|_an   ∈ {fmtBox sha11}   (预期严格锁死 1)"

  let l571 := lValueRank0Box spec571a1 55
  let om571 := fastPeriodLight curve571a1
  let sha571 := l571.divPos (om571.scalePos (curve571a1.tamagawaProduct : ℚ))
  IO.println s!"571.a1 L(E, 1)  ∈ {fmtBox l571}   (LMFDB ≈ 1.729368)"
  IO.println s!"571.a1 Ω_E      ∈ {fmtBox om571}   (LMFDB ≈ 0.432342)"
  IO.println s!"571.a1 |Ш|_an   ∈ {fmtBox sha571}   (预期严格锁死 4)"

  IO.println "\n=== 2. 高秩几何网格核验证 (37.a1 & 389.a1) ==="

  let l37 := lStarSymmBox oracleRank1 spec37a1 16
  IO.println s!"37.a1  L'(E, 1) ∈ {fmtBox l37}   (LMFDB ≈ 0.306000)"

  let l389 := lStarSymmBox oracleRank2 spec389a1 20
  IO.println s!"389.a1 L''/2!   ∈ {fmtBox l389}   (LMFDB ≈ 0.759317)"

  IO.println "\n=== 3. 模性 λ-不变性自检 (scaleResonanceGapRank2) ==="
  let gap389 := scaleResonanceGapRank2 spec389a1 8 15 1 2
  let gap571 := scaleResonanceGapRank2 spec571a1 8 25 1 2
  IO.println s!"389.a1 gap(λ=1 vs 2) = {ratToDec gap389}   (预期 = 0)"
  IO.println s!"571.a1 gap(λ=1 vs 2) = {ratToDec gap571}   (预期 = 0)"
