/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Elliptic.HigherWeightKernels
meta import ConstructiveContinuum.Elliptic.HigherWeightKernels
import Mathlib.Tactic.Linarith

/-!
# End-to-End Rational BSD Isolation Certificates and Rank-2 Duality (`BSDCerts`)

File path: `ConstructiveContinuum/Elliptic/BSDCerts.lean`

Finale certificate layer for the `Elliptic/` constructive BSD pipeline:
1. **Discrete Gap Rigidity (`unique_int_of_open_bracket`, `unique_pos_sq_*`)** (pure kernel):
   Any rational interval strictly inside `(n - 1, n + 1)` isolates the unique integer `n`;
   any interval strictly inside `(0, 4)` (resp. `(1, 9)`) isolates the unique positive square
   `1` (resp. `4`), matching the Cassels–Tate squareness of `|Ш(E / ℚ)|`.
2. **Rank-2 Parity & Exterior-Flux Duality (`rank2_parity_duality_389a1`)** (pure kernel):
   Combines exact root-number parity vanishing of `L'(389.a1, 1)` with strict positivity of
   the `2 × 2` Néron–Tate exterior regulator on `P₁ = (0, 0), P₂ = (-1, 1)`.
3. **Machine-Checked Four-Curve Isolation (`11.a1`, `571.a1`, `37.a1`, `389.a1`)**:
   Uses `native_decide` strictly at this leaf file (leaving all upstream libraries free of
   `Lean.ofReduceBool`) to certify that the rational `|Ш|_an` brackets isolate the unique
   integer/square `1` on `11.a1, 37.a1, 389.a1` and `4` on `571.a1`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Elliptic

/-! ### 1. Discrete Integer & Square Gap Rigidity (Pure Kernel) -/

/-- **Unique Integer Isolation**: If `(n - 1, n + 1)` strictly encloses `I`, then `n` is the
unique integer contained in `I`. -/
theorem unique_int_of_open_bracket {I : RatInterval} {n m : ℤ}
    (hlo : ((n - 1 : ℤ) : ℚ) < I.lo) (hhi : I.hi < ((n + 1 : ℤ) : ℚ))
    (hm : I.Contains (m : ℚ)) : m = n := by
  have h1 : ((n - 1 : ℤ) : ℚ) < (m : ℚ) := lt_of_lt_of_le hlo hm.1
  have h2 : (m : ℚ) < ((n + 1 : ℤ) : ℚ) := lt_of_le_of_lt hm.2 hhi
  have h1z : n - 1 < m := by exact_mod_cast h1
  have h2z : m < n + 1 := by exact_mod_cast h2
  omega

/-- **Unique Positive Square `1` Isolation**:
Any positive square `k² ∈ I ⊂ (0, 4)` must equal `1`. -/
theorem unique_pos_sq_one_of_bracket {I : RatInterval} {k : ℕ}
    (hlo : (0 : ℚ) < I.lo) (hhi : I.hi < (4 : ℚ))
    (hk : I.Contains (((k ^ 2 : ℕ) : ℚ))) : k ^ 2 = 1 := by
  have h1 : (0 : ℚ) < ((k ^ 2 : ℕ) : ℚ) := lt_of_lt_of_le hlo hk.1
  have h2 : ((k ^ 2 : ℕ) : ℚ) < (4 : ℚ) := lt_of_le_of_lt hk.2 hhi
  have h1n : 0 < k ^ 2 := by exact_mod_cast h1
  have h2n : k ^ 2 < 4 := by exact_mod_cast h2
  have hk_pos : 0 < k := by nlinarith
  have hk_lt : k < 2 := by nlinarith
  have hk1 : k = 1 := by omega
  subst hk1
  rfl

/-- **Unique Positive Square `4` Isolation**:
Any positive square `k² ∈ I ⊂ (1, 9)` must equal `4`. -/
theorem unique_pos_sq_four_of_bracket {I : RatInterval} {k : ℕ}
    (hlo : (1 : ℚ) < I.lo) (hhi : I.hi < (9 : ℚ))
    (hk : I.Contains (((k ^ 2 : ℕ) : ℚ))) : k ^ 2 = 4 := by
  have h1 : (1 : ℚ) < ((k ^ 2 : ℕ) : ℚ) := lt_of_lt_of_le hlo hk.1
  have h2 : ((k ^ 2 : ℕ) : ℚ) < (9 : ℚ) := lt_of_le_of_lt hk.2 hhi
  have h1n : 1 < k ^ 2 := by exact_mod_cast h1
  have h2n : k ^ 2 < 9 := by exact_mod_cast h2
  have hk_gt : 1 < k := by nlinarith
  have hk_lt : k < 3 := by nlinarith
  have hk2 : k = 2 := by omega
  subst hk2
  rfl

/-! ### 2. Rank-2 Parity & Exterior-Flux Duality on `389.a1` (Pure Kernel) -/

/-- **Rank-2 Duality Package on `389.a1`**:
Analytic parity kills the first derivative identically at every budget `B`, while the
geometric `2 × 2` exterior height flux on `P₁ = (0, 0), P₂ = (-1, 1)` is strictly positive. -/
theorem rank2_parity_duality_389a1 (B : ℕ) :
    lStarSymmBox oracleRank1 spec389a1 B = RatInterval.point 0 ∧
    0 < regulatorFast curve389a1 2 1 (Horizon.vec2 pt389a1_gen1 pt389a1_gen2) :=
  ⟨spec389a1_first_deriv_zero oracleRank1 B, regulatorFast_curve389a1_pos⟩

/-! ### 3. End-to-End Rational BSD Isolation Certificates (`native_decide`) -/

set_option linter.style.native false in
/-- **`11.a1` (`r = 0, |Ш| = 1`)**: `|Ш|_an` bracket lies strictly inside `(0, 2)`. -/
theorem bsd_11a1_bracket :
    let I := bsdShaQuotientRank0Box spec11a1 5 15 3
    (0 : ℚ) < I.lo ∧ I.hi < (2 : ℚ) := by
  native_decide

theorem bsd_11a1_unique_sha {m : ℤ}
    (hm : (bsdShaQuotientRank0Box spec11a1 5 15 3).Contains (m : ℚ)) : m = 1 :=
  unique_int_of_open_bracket bsd_11a1_bracket.1 bsd_11a1_bracket.2 hm

set_option linter.style.native false in
/-- **`571.a1` (`r = 0, |Ш| = 4`)**: `|Ш|_an` bracket lies strictly inside `(3, 5)`. -/
theorem bsd_571a1_bracket :
    let I := bsdShaQuotientRank0Box spec571a1 1 60 3
    (3 : ℚ) < I.lo ∧ I.hi < (5 : ℚ) := by
  native_decide

theorem bsd_571a1_unique_sha {m : ℤ}
    (hm : (bsdShaQuotientRank0Box spec571a1 1 60 3).Contains (m : ℚ)) : m = 4 :=
  unique_int_of_open_bracket bsd_571a1_bracket.1 bsd_571a1_bracket.2 hm

set_option linter.style.native false in
/-- **`37.a1` (`r = 1, |Ш| = 1`)**: `|Ш|_an` bracket lies strictly inside `(0, 2)`. -/
theorem bsd_37a1_bracket :
    let I := bsdShaQuotientBox oracleRank1 spec37a1 (fun _ => pt37a1_gen) 1 20 3 4 5
    (0 : ℚ) < I.lo ∧ I.hi < (2 : ℚ) := by
  native_decide

theorem bsd_37a1_unique_sha {m : ℤ}
    (hm : (bsdShaQuotientBox oracleRank1 spec37a1
      (fun _ => pt37a1_gen) 1 20 3 4 5).Contains (m : ℚ)) : m = 1 :=
  unique_int_of_open_bracket bsd_37a1_bracket.1 bsd_37a1_bracket.2 hm

set_option linter.style.native false in
/-- **`389.a1` (`r = 2, |Ш| = 1`)**: `|Ш|_an` bracket lies strictly inside `(0, 2)`. -/
theorem bsd_389a1_bracket :
    let I := bsdShaQuotientBox oracleRank2 spec389a1
      (Horizon.vec2 pt389a1_gen1 pt389a1_gen2) 1 35 3 4 5
    (0 : ℚ) < I.lo ∧ I.hi < (2 : ℚ) := by
  native_decide

theorem bsd_389a1_unique_sha {m : ℤ}
    (hm : (bsdShaQuotientBox oracleRank2 spec389a1
      (Horizon.vec2 pt389a1_gen1 pt389a1_gen2) 1 35 3 4 5).Contains (m : ℚ)) : m = 1 :=
  unique_int_of_open_bracket bsd_389a1_bracket.1 bsd_389a1_bracket.2 hm

set_option linter.style.native false in
/-- **Modularity `λ`-Invariance Self-Check on `389.a1`**:
`scaleResonanceGapRank2` vanishes identically between `λ = 1` and `λ = 3 / 2`. -/
theorem bsd_389a1_scale_gap_zero :
    scaleResonanceGapRank2 spec389a1 12 30 1 (3 / 2) = 0 := by
  native_decide

end Elliptic

end ConstructiveContinuum
