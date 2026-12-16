/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

import ConstructiveContinuum

/-!
# Constructive Quantum Mechanics Laboratory (CLI)

Command-line runner for exact, `i`-free rational quantum dynamics and
anti-renormalization scattering benchmarks.

## Usage
* `lake exe qm-lab`
* `lake exe qm-lab --demo=1 --budget=50`
* `lake exe qm-lab --help`
-/

namespace QuantumLab

/-- Parsed command-line configuration for the laboratory runner. -/
structure Config where
  /-- Selected demo index (`0` runs all demos, `1..4` runs a specific demo). -/
  demo : Nat := 0
  /-- Shared computational word-length budget `B`. -/
  budget : Nat := 20
  /-- Show help message and exit. -/
  showHelp : Bool := false
  deriving Repr

/-- Parse a single CLI argument into `Config`. -/
def parseArg (cfg : Config) (arg : String) : Config :=
  if arg == "--help" || arg == "-h" then
    { cfg with showHelp := true }
  else if arg.startsWith "--demo=" then
    match (arg.drop 7).toNat? with
    | some d => { cfg with demo := d }
    | none => cfg
  else if arg.startsWith "--budget=" then
    match (arg.drop 9).toNat? with
    | some b => { cfg with budget := b }
    | none => cfg
  else
    cfg

/-- Parse a list of CLI arguments. -/
def parseArgs (args : List String) : Config :=
  args.foldl parseArg {}

/-- Print CLI usage guide. -/
def printHelp : IO Unit := do
  IO.println "Constructive Continuum — Exact Quantum Mechanics Lab"
  IO.println "Usage: lake exe qm-lab [OPTIONS]"
  IO.println ""
  IO.println "Options:"
  IO.println "  --demo=<0|1|2|3|4>   Select demo to run (0 = run summary, default: 0)"
  IO.println "  --budget=<N>         Set shared computational budget B (default: 20)"
  IO.println "  -h, --help           Display this help message"
  IO.println ""
  IO.println "Available Demos:"
  IO.println "  1 : Zero-Drift Unitary Evolution (Exact Cayley Rotor vs Float RK4)"
  IO.println "  2 : i-Free Mobius Spinor & 4π Interferometer on Z_{2B+1}"
  IO.println "  3 : 2D Delta-Potential Scattering without UV Counterterms"
  IO.println "  4 : Rational Bloch Trajectory & Exact Rabi Oscillations"

/-- Dispatch and execute the requested quantum benchmark. -/
def runDemo (cfg : Config) : IO UInt32 := do
  IO.println "================================================================"
  IO.println "  Constructive Continuum : Exact Rational Quantum Lab (v0.1.0)"
  IO.println s!"  Shared Computational Budget B = {cfg.budget}"
  IO.println "================================================================"
  match cfg.demo with
  | 0 =>
    IO.println "[Status] Core library linked successfully."
    IO.println "[Ready]  Pass --demo=1..4 as QuantumDemos modules come online."
    return 0
  | 1 =>
    IO.println s!"[Demo 1] Zero-Drift Unitary Evolution (B = {cfg.budget}) — TODO: wire Demo1"
    return 0
  | 2 =>
    IO.println s!"[Demo 2] Mobius 4π Spinor Interferometer (B = {cfg.budget}) — TODO: wire Demo2"
    return 0
  | 3 =>
    IO.println s!"[Demo 3] Anti-Renormalization 2D Delta Scattering (B = {cfg.budget}) — TODO: wire Demo3"
    return 0
  | 4 =>
    IO.println s!"[Demo 4] Rational Rabi & Bloch Trajectory (B = {cfg.budget}) — TODO: wire Demo4"
    return 0
  | other =>
    IO.eprintln s!"[Error] Unknown demo index: {other}. Run with --help for options."
    return 1

end QuantumLab

/-- Native binary entry point exported for `lake exe qm-lab`. -/
public def main (args : List String) : IO UInt32 := do
  let cfg := QuantumLab.parseArgs args
  if cfg.showHelp then
    QuantumLab.printHelp
    return 0
  else
    QuantumLab.runDemo cfg
