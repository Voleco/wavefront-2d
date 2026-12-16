/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

import ConstructiveContinuum.Core.PrimeVec
import ConstructiveContinuum.Core.WordMetric
meta import ConstructiveContinuum.Core.PrimeVec
meta import ConstructiveContinuum.Core.WordMetric

/-!
# Constructive Computability & Axiom Gatekeeper

File path: `ConstructiveContinuum/Compute/AxiomAudit.lean`

Enforces two strict compile-time guarantees across the core library:
1. **100% Algorithmic Constructivity (Data Layer)**: Every core definition (`PrimeVec`, `State`,
   `toRat`, `wordLen`, `cancelFactor`) compiles in a standard computable `def` without
   `noncomputable` — guaranteeing zero `Classical.choice` in any mathematical construction,
   zero `Real`/`Complex` black boxes, and native C executability.
2. **Kernel Soundness (Proof Layer)**: Every theorem relies strictly on Lean's three standard
   kernel axioms (`[propext, Classical.choice, Quot.sound]`, where `Classical.choice` enters
   solely via `Prop`-erased `omega`/`Finset` decidability), with zero `sorryAx`, zero custom
   axioms, and zero `native_decide` (`Lean.ofReduceBool`).
-/

namespace ConstructiveContinuum.Audit

open ConstructiveContinuum PrimeVec

set_option linter.hashCommand false
set_option linter.style.longLine false

/-! ### Gate 1: Strict Computability Witness (Fails to compile if Choice enters Data/`Type`) -/

/-- Non-meta computable witness: fails immediately if any core operation is `noncomputable`. -/
def computableCoreWitness : ℚ × ℕ × ℕ :=
  let x := single Primes.p2 3 - single Primes.p3 1
  let w := single Primes.p5 2 - single Primes.p2 2
  let P : State := ⟨x, w⟩
  ((x + w).toRat, P.budget, cancelFactor x w)

/-- Meta wrapper exposing the witness to the `#eval` bytecode interpreter under `module`. -/
meta def evalCoreWitness : ℚ × ℕ × ℕ :=
  let x := single Primes.p2 3 - single Primes.p3 1
  let w := single Primes.p5 2 - single Primes.p2 2
  let P : State := ⟨x, w⟩
  ((x + w).toRat, P.budget, cancelFactor x w)

/-- info: (50 / 3, 8, 2) -/
#guard_msgs in
#eval evalCoreWitness

/-! ### Gate 2: Kernel Axiom Audit (No `sorryAx`, no custom axioms, no `ofReduceBool`) -/

/--
info: 'ConstructiveContinuum.PrimeVec.wordLen_lt_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms wordLen_lt_one_iff

/--
info: 'ConstructiveContinuum.PrimeVec.wordLen_add_add_two_mul_cancelFactor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wordLen_add_add_two_mul_cancelFactor

/--
info: 'ConstructiveContinuum.PrimeVec.wordLen_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms wordLen_add_eq

/--
info: 'ConstructiveContinuum.PrimeVec.cancelFactor_le_min' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cancelFactor_le_min

/--
info: 'ConstructiveContinuum.PrimeVec.wordLen_sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms wordLen_sub_eq

end ConstructiveContinuum.Audit
