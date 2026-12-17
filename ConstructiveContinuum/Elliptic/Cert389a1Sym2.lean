/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Elliptic.Cert389a1
public import ConstructiveContinuum.Elliptic.Sym2Tomography

/-!
# Pure-Kernel `Sym²` Tomography Certificates on Rank-2 `389.a1` (`Cert389a1Sym2`)

File path: `ConstructiveContinuum/Elliptic/Cert389a1Sym2.lean`

Per-pair split pure-kernel certificates (`decide`, zero `native_decide`, zero `Real`)
so the Lean 4 kernel frees its WHNF cache between prime pairs:
1. **`ℓ = 3` Collinearity Detector (`[19, 79, 109]`)**:
   `S(19, 79) = 1`, `S(19, 109) = 0`, `S(79, 109) = 1` in `𝔽₃`.
2. **`ℓ = 5` Reference Frame (`[41, 61, 131]`)**:
   `S(41, 61) = 1`, `S(41, 131) = 4`, `S(61, 131) = 3` in `𝔽₅`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Elliptic

/-! ### 1. `ℓ = 3` Collinearity Detector (`[19, 79, 109]`) -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- pure-kernel CRT evaluation for (19, 79) mod 3
theorem cert_389a1_sym2_mod3_19_79 :
    twoPrimeSymEntry 389 cocycle389a1PlusArr 3 19 79 = 1 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- pure-kernel CRT evaluation for (19, 109) mod 3
theorem cert_389a1_sym2_mod3_19_109 :
    twoPrimeSymEntry 389 cocycle389a1PlusArr 3 19 109 = 0 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- pure-kernel CRT evaluation for (79, 109) mod 3
theorem cert_389a1_sym2_mod3_79_109 :
    twoPrimeSymEntry 389 cocycle389a1PlusArr 3 79 109 = 1 := by decide

/-- **Certificate 1 (`ℓ = 3`, Primes `[19, 79, 109]`)**:
- `S(19, 79) ≡ 1 (mod 3)` (non-collinear generators);
- `S(19, 109) ≡ 0 (mod 3)` (exact collinearity detector: `P₁` vanishes locally at `19, 109`). -/
theorem cert_389a1_sym2_mod3_collinearity :
    twoPrimeSymEntry 389 cocycle389a1PlusArr 3 19 79 = 1 ∧
    twoPrimeSymEntry 389 cocycle389a1PlusArr 3 19 109 = 0 ∧
    twoPrimeSymEntry 389 cocycle389a1PlusArr 3 79 109 = 1 :=
  ⟨cert_389a1_sym2_mod3_19_79, cert_389a1_sym2_mod3_19_109, cert_389a1_sym2_mod3_79_109⟩

/-! ### 2. `ℓ = 5` Non-Degenerate Reference Frame (`[41, 61, 131]`) -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- pure-kernel CRT evaluation for (41, 61) mod 5
theorem cert_389a1_sym2_mod5_41_61 :
    twoPrimeSymEntry 389 cocycle389a1PlusArr 5 41 61 = 1 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- pure-kernel CRT evaluation for (41, 131) mod 5
theorem cert_389a1_sym2_mod5_41_131 :
    twoPrimeSymEntry 389 cocycle389a1PlusArr 5 41 131 = 4 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- pure-kernel CRT evaluation for (61, 131) mod 5
theorem cert_389a1_sym2_mod5_61_131 :
    twoPrimeSymEntry 389 cocycle389a1PlusArr 5 61 131 = 3 := by decide

/-- **Certificate 2 (`ℓ = 5`, Non-Degenerate Reference Frame `[41, 61, 131]`)**:
Verifies `S(41, 61) = 1`, `S(41, 131) = 4`, `S(61, 131) = 3` in `𝔽₅`. -/
theorem cert_389a1_sym2_mod5_frame :
    twoPrimeSymEntry 389 cocycle389a1PlusArr 5 41 61 = 1 ∧
    twoPrimeSymEntry 389 cocycle389a1PlusArr 5 41 131 = 4 ∧
    twoPrimeSymEntry 389 cocycle389a1PlusArr 5 61 131 = 3 :=
  ⟨cert_389a1_sym2_mod5_41_61, cert_389a1_sym2_mod5_41_131, cert_389a1_sym2_mod5_61_131⟩

end Elliptic

end ConstructiveContinuum
