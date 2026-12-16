/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

import ConstructiveContinuum.Core.PrimeVec
import ConstructiveContinuum.Core.WordMetric

/-!
# Automated Constructive Axiom Purity Gatekeeper

File path: `ConstructiveContinuum/Compute/AxiomAudit.lean`

Uses `#guard_msgs` to enforce at **compile time** that core theorems depend strictly on
constructive kernel foundations (`propext`, `Quot.sound`), with **zero** reliance on
`Classical.choice`, `Real`, or `sorryAx`. If `Classical.choice` ever leaks in,
`lake build` will immediately fail with an error here.
-/

namespace ConstructiveContinuum.Audit

open ConstructiveContinuum PrimeVec

set_option linter.hashCommand false

/-- info: 'ConstructiveContinuum.PrimeVec.wordLen_lt_one_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms wordLen_lt_one_iff

/-- info: 'ConstructiveContinuum.PrimeVec.wordLen_add_add_two_mul_cancelFactor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms wordLen_add_add_two_mul_cancelFactor

/-- info: 'ConstructiveContinuum.PrimeVec.wordLen_add_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms wordLen_add_eq

/-- info: 'ConstructiveContinuum.PrimeVec.cancelFactor_le_min' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cancelFactor_le_min

/-- info: 'ConstructiveContinuum.PrimeVec.wordLen_sub_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms wordLen_sub_eq

end ConstructiveContinuum.Audit
