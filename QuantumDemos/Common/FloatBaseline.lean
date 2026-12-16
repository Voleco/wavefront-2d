/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

/-!
# IEEE-754 Floating-Point Baseline Propagators

File path: `QuantumDemos/Common/FloatBaseline.lean`

Implements standard numerical quantum integrators (1st-order Forward Euler / Taylor and
4th-order Runge--Kutta RK4) over IEEE-754 `Float` to serve as a control group demonstrating
unitarity violation and norm drift against our exact rational Cayley propagator.
-/

@[expose] public section

namespace QuantumDemos.Common

/-- Dense `Float` matrix. -/
abbrev FMat := Array (Array Float)

/-- Dense `Float` vector. -/
abbrev FVec := Array Float

/-- Vector addition `u + v`. -/
def FVec.add (u v : FVec) : FVec :=
  u.zipWith (· + ·) v

/-- Scalar-vector multiplication `c • v`. -/
def FVec.smul (c : Float) (v : FVec) : FVec :=
  v.map (c * ·)

/-- Squared Euclidean norm `∑ v_i²` in IEEE-754 `Float`. -/
def FVec.normSq (v : FVec) : Float :=
  v.foldl (fun acc x => acc + x * x) 0.0

/-- Matrix-vector product `A · v` in `Float`. -/
def FMat.mulVec (A : FMat) (v : FVec) : FVec :=
  A.map fun row =>
    (row.zipWith (· * ·) v).foldl (· + ·) 0.0

/-- Single step of explicit Forward Euler (`ψ_{n+1} = (I - dt · J H) ψ_n`),
given skew-symmetric drift generator `G = -J H` (`dψ/dt = G ψ`). -/
def stepEuler (G : FMat) (dt : Float) (psi : FVec) : FVec :=
  FVec.add psi (FVec.smul dt (FMat.mulVec G psi))

/-- Tail-recursive Forward Euler loop (compiles to a zero-allocation C `while` loop). -/
def runEuler (G : FMat) (dt : Float) (psi0 : FVec) (steps : Nat) : FVec :=
  match steps with
  | 0 => psi0
  | k + 1 => runEuler G dt (stepEuler G dt psi0) k

/-- Single step of classical 4th-order Runge--Kutta (RK4) for `dψ/dt = G ψ`. -/
def stepRK4 (G : FMat) (dt : Float) (psi : FVec) : FVec :=
  let k1 := FMat.mulVec G psi
  let k2 := FMat.mulVec G (FVec.add psi (FVec.smul (0.5 * dt) k1))
  let k3 := FMat.mulVec G (FVec.add psi (FVec.smul (0.5 * dt) k2))
  let k4 := FMat.mulVec G (FVec.add psi (FVec.smul dt k3))
  let sumK := FVec.add (FVec.add k1 (FVec.smul 2.0 k2)) (FVec.add (FVec.smul 2.0 k3) k4)
  FVec.add psi (FVec.smul (dt / 6.0) sumK)

/-- Tail-recursive classical RK4 loop (compiles to a zero-allocation C `while` loop). -/
def runRK4 (G : FMat) (dt : Float) (psi0 : FVec) (steps : Nat) : FVec :=
  match steps with
  | 0 => psi0
  | k + 1 => runRK4 G dt (stepRK4 G dt psi0) k

end QuantumDemos.Common
