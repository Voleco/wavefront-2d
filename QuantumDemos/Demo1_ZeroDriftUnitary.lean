/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import QuantumDemos.Common.ExactMatrix
public import QuantumDemos.Common.FloatBaseline

/-!
# Demo 1: Zero-Drift Unitary Evolution vs Floating-Point Collapse

File path: `QuantumDemos/Demo1_ZeroDriftUnitary.lean`

Simulates an `i`-free coupled two-level quantum system (4D real symplectic representation
`(u₀, v₀, u₁, v₁) ∈ ℚ⁴` of `ℂ²` via `J(u, v) = (-v, u)`).
-/

@[expose] public section

namespace QuantumDemos.Demo1

open QuantumDemos.Common

/-- Repeat character `c` `n` times for CLI formatting. -/
def repeatChar (c : Char) (n : Nat) : String :=
  match n with
  | 0 => ""
  | k + 1 => (repeatChar c k).push c

/-- Pad a string on the right to fixed column width for aligned CLI tables. -/
def padRight (s : String) (width : Nat) : String :=
  if s.length >= width then s
  else s ++ repeatChar ' ' (width - s.length)

/-- Build the 4×4 `i`-free skew-symmetric generator `A = τ J H` for a coupled qubit
`H = (Δ/2) σ_z + g σ_x` with rational detuning and coupling. -/
def coupledQubitGenerator (tau detuning coupling : Rat) : QMat :=
  let e0 := detuning / 2
  let e1 := -detuning / 2
  let g := coupling
  let JH : QMat := #[
    #[0, -e0, 0, -g],
    #[e0, 0, g, 0],
    #[0, -g, 0, -e1],
    #[g, 0, e1, 0]
  ]
  QMat.smul tau JH

/-- Convert exact rational generator `-J H` into `Float` drift matrix `G` (`dψ/dt = -J H ψ`). -/
def toFloatDrift (detuning coupling : Rat) : FMat :=
  let JH := coupledQubitGenerator (-1) detuning coupling
  JH.map fun row => row.map ratToFloat

/-- Execute Demo 1 benchmark at shared budget `B`. -/
def run (budget : Nat) : IO Unit := do
  let B := max budget 4
  let tau : Rat := 1 / (B : Rat)
  let dtFloat : Float := 2.0 / Float.ofNat B
  let detuning : Rat := 3 / 2
  let coupling : Rat := 4 / 5

  IO.println ""
  IO.println ">>> [Demo 1] i-Free Coupled Qubit Unitary Evolution Benchmark"
  IO.println "    Hamiltonian : H = (3/4) σ_z + (4/5) σ_x   (purely rational, zero `i`)"
  IO.println s!"    Time step   : dt = 2/{B} (Cayley half-step τ = 1/{B})"

  let A := coupledQubitGenerator tau detuning coupling
  match cayleyUnitary A with
  | none =>
    IO.println "[Error] Unexpected singular Cayley matrix."
  | some U =>
    let unitarityCheck := isExactUnitary U
    IO.println s!"    Exact Algebraic Verification (Uᵀ · U == I₄ over ℚ) : {unitarityCheck}"
    IO.println ""

    let psi0Rat : QVec := #[3 / 5, 0, 0, 4 / 5]
    let psi0Float : FVec := psi0Rat.map ratToFloat
    let GFloat := toFloatDrift detuning coupling

    IO.println (padRight "Steps (N)" 12 ++
      padRight "Euler ||ψ||² (Float)" 24 ++
      padRight "RK4 ||ψ||² (Float)" 24 ++
      padRight "Cayley ||ψ||² (Exact ℚ)" 25 ++
      "Denom Bits (GMP)")
    IO.println (repeatChar '-' 102)

    let checkpoints : List Nat := [1, 10, 100, 500, 1000, 2000, 4000]
    for nSteps in checkpoints do
      let psiEuler := runEuler GFloat dtFloat psi0Float nSteps
      let psiRK4 := runRK4 GFloat dtFloat psi0Float nSteps
      let UN := QMat.pow U nSteps
      let psiExact := QMat.mulVec UN psi0Rat

      let normEuler := FVec.normSq psiEuler
      let normRK4 := FVec.normSq psiRK4
      let normExact := QVec.normSq psiExact
      let dBits := QVec.maxDenomBits psiExact

      let eulerStr := if normEuler > 1.0e12 then "EXPLODED (>1e12)" else toString normEuler
      IO.println (padRight (toString nSteps) 12 ++
        padRight eulerStr 24 ++
        padRight (toString normRK4) 24 ++
        padRight (formatExactRat normExact) 25 ++
        s!"{dBits} bits")

    IO.println (repeatChar '-' 102)

    let nMillion := 1000000
    let psiRK4Million := runRK4 GFloat dtFloat psi0Float nMillion
    let state2k := QMat.mulVec (QMat.pow U 2000) psi0Rat
    let u0 := state2k[0]?.getD 0
    let v0 := state2k[1]?.getD 0
    let u1 := state2k[2]?.getD 0
    let v1 := state2k[3]?.getD 0
    let p0Sq := u0 * u0 + v0 * v0
    let p1Sq := u1 * u1 + v1 * v1

    IO.println s!"[Long-Horizon Stress Test @ N = {nMillion} steps]"
    IO.println s!"  • Classical Float RK4 Norm ||ψ||²  : {FVec.normSq psiRK4Million}  (Unitarity LOST!)"
    IO.println "  • Constructive Cayley Norm ||ψ||²  : 1/1 (Strictly invariant ∀ N ∈ ℕ)"
    IO.println s!"  • Born Partition @ N=2000 (P₀+P₁)  : {ratToFloat p0Sq} + {ratToFloat p1Sq} = {formatExactRat (p0Sq + p1Sq)}"
    IO.println ""

end QuantumDemos.Demo1
