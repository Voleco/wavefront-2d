import ConstructiveContinuum.Elliptic.HigherWeightKernels

open ConstructiveContinuum

/-- 纯整数十进制截断格式化（零 Float），避免打印数百位有理数分母。 -/
def ratToDec (q : ℚ) (digits : ℕ := 6) : String :=
  let neg := q.num < 0
  let scale : ℕ := 10 ^ digits
  let scaled : ℕ := (q.num.natAbs * scale) / q.den
  let intPart := scaled / scale
  let fracPart := scaled % scale
  let fracStr := toString fracPart
  let pad := String.ofList (List.replicate (digits - fracStr.length) '0')
  (if neg then "-" else "") ++ toString intPart ++ "." ++ pad ++ fracStr

def fmtBox (I : Elliptic.RatInterval) (digits : ℕ := 6) : String :=
  s!"[{ratToDec I.lo digits}, {ratToDec I.hi digits}]  (width ≈ {ratToDec I.width digits})"

def enclosesInt (I : Elliptic.RatInterval) (target : ℤ) : String :=
  let t : ℚ := (target : ℚ)
  if I.lo ≤ t ∧ t ≤ I.hi then s!"✅ 严格包含 {target}"
  else s!"❌ 未包含 {target}"

def runBox (label : String) (target : ℤ) (comp : Unit → Elliptic.RatInterval) : IO Unit := do
  IO.print s!"▶ {label} ... "
  (← IO.getStdout).flush
  let t0 ← IO.monoMsNow
  let box := comp ()
  let t1 ← IO.monoMsNow
  IO.println s!"done ({t1 - t0} ms)"
  IO.println s!"    |Ш|_an ∈ {fmtBox box}  | {enclosesInt box target}"
  (← IO.getStdout).flush

def main : IO Unit := do
  IO.println "=================================================================="
  IO.println "  Constructive Continuum — End-to-End Rational BSD Probe (ℚ only)"
  IO.println "==================================================================\n"

  IO.println "--- 1. 秩 0 基准 (11.a1 & 571.a1) ---"
  runBox "11.a1  (B_L=25, B_per=6)" 1 fun () =>
    Elliptic.bsdShaQuotientRank0Box Elliptic.spec11a1 5 25 6

  runBox "571.a1 (B_L=80, B_per=6)" 4 fun () =>
    Elliptic.bsdShaQuotientRank0Box Elliptic.spec571a1 1 80 6

  IO.println "\n--- 2. 秩 1 基准 (37.a1) ---"
  runBox "37.a1  (B_L=30, B_per=6, B_ht=6, k_ht=5)" 1 fun () =>
    Elliptic.bsdShaQuotientBox Elliptic.oracleRank1 Elliptic.spec37a1
      (fun _ => Elliptic.pt37a1_gen) 1 30 6 6 5

  IO.println "\n--- 3. 王牌秩 2 基准 (389.a1) 与模尺度自检 ---"
  runBox "389.a1 (B_L=60, B_per=6, B_ht=6, k_ht=5)" 1 fun () =>
    Elliptic.bsdShaQuotientBox Elliptic.oracleRank2 Elliptic.spec389a1
      (Horizon.vec2 Elliptic.pt389a1_gen1 Elliptic.pt389a1_gen2) 1 60 6 6 5

  IO.print "▶ 389.a1 scaleResonanceGapRank2 (B=16, M=40, λ=1 vs 3/2) ... "
  (← IO.getStdout).flush
  let t0 ← IO.monoMsNow
  let gap := Elliptic.scaleResonanceGapRank2 Elliptic.spec389a1 16 40 1 (3 / 2)
  let t1 ← IO.monoMsNow
  IO.println s!"done ({t1 - t0} ms)"
  IO.println s!"    gap = {ratToDec gap}  | {if gap == 0 then "✅ 严格为 0" else "❌ 非零"}"
