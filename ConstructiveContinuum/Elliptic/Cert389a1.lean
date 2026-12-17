/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Elliptic.ModularSymbols
import Mathlib.Tactic.NormNum

/-!
# Exact Clifford Bi-Cocycle & Vanishing Certificate for Rank-2 `389.a1` (`Cert389a1`)

File path: `ConstructiveContinuum/Elliptic/Cert389a1.lean`

Establishes the exact discrete cohomological foundation for the smallest-conductor rank-`2`
elliptic curve `389.a1` (`y² + y = x³ + x² - 2x`, `N = 389`, genus `32`) purely inside `ℤ`/`ℚ`:

1. **Manin `-`-Cohomology Checker (`isManinMinusCocycleArr`)**:
   Complements `isManinPlusCocycleArr` with the anti-involution condition `ψ⁻(ι x) + ψ⁻(x) = 0`,
   completing the `2`-dimensional `i`-free Clifford lattice `(ψ⁺, ψ⁻) : ℙ¹(𝔽_N) → ℤ²`.
2. **Pure-Kernel Hecke Eigen-Bi-Cocycle Verification
   (`hHeckePlus_389_all`, `hHeckeMinus_389_all`)**:
   Verifies `(T_ℓ^* - a_ℓ) ψ^± = 0` across `ℓ ∈ {2, 3, 5, 7, 11}` (`a_ℓ = -2, -2, -3, -5, -4`)
   100% via kernel `decide` (`FastTree` `O(log N)` reduction).
3. **Exact Zero-Order Annihilation (`lOverOmega_389a1_zero`)**:
   Proves `ψ⁺(∞) = 0` (`L(389.a1, 1) / Ω⁺ = 0` identically in `ℚ` without intervals or `ℝ`),
   which together with `W_{389.a1} = +1` (`L'(389.a1, 1) = 0`) locks analytic rank `r_an ≥ 2`.
4. **Unit Clifford Shoelace Bivector (`cliffordWedge_389a1_unit`)**:
   Proves `det [[ψ⁺(7), ψ⁺(8)], [ψ⁻(7), ψ⁻(8)]] = 1`, certifying that `(ψ⁺, ψ⁻)` spans a
   saturated, non-degenerate rank-`2` symplectic lattice over `ℤ`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Elliptic

/-! ### 1. Odd Manin `-`-Cohomology Checker & 2D Clifford Shoelace Wedge -/

/-- Kernel-fast check that `arr` lies in the odd Manin `-`-cohomology `H¹(X₀(N), ℤ)^-`:
`ψ⁻(ι x) + ψ⁻(x) = 0`, `ψ⁻(x) + ψ⁻(σ x) = 0`, and `ψ⁻(x) + ψ⁻(τ x) + ψ⁻(τ² x) = 0`. -/
def isManinMinusCocycleArr (N : ℕ) (arr : Array ℤ) : Bool :=
  let invTree := mkInvTree N
  let psiTree := FastTree.ofList 0 arr.toList
  let getPsi := fun x => psiTree.2.get psiTree.1 x
  checkAllRange (fun x =>
    let px := getPsi x
    let tx := actTNat N invTree x
    let t2x := actTNat N invTree tx
    (getPsi (actINat N x) + px == 0) &&
    (px + getPsi (actSNat N invTree x) == 0) &&
    (px + getPsi tx + getPsi t2x == 0)) (N + 1)

/-- `2 × 2` Shoelace exterior wedge `ψ⁺(x) ψ⁻(y) - ψ⁻(x) ψ⁺(y) ∈ ℤ` of a Clifford bi-cocycle
evaluated at modular symbol indices `(x, y) ∈ ℙ¹(𝔽_N)²` via `List.getD` (`O(max x y)`). -/
def cocycleWedgeAt (arrPlus arrMinus : Array ℤ) (x y : ℕ) : ℤ :=
  let px := arrPlus.toList.getD x 0
  let py := arrPlus.toList.getD y 0
  let mx := arrMinus.toList.getD x 0
  let my := arrMinus.toList.getD y 0
  px * my - mx * py

/-! ### 2. Primitive Clifford Bi-Cocycle `(ψ⁺_{389}, ψ⁻_{389})` on `X₀(389)` (Genus `32`) -/

/-- Unique primitive `390`-element even Manin `+`-cocycle `ψ⁺_{389} ∈ H¹(X₀(389), ℤ)^+`
(`entries ∈ [-2, 2]`, `ψ⁺(0) = ψ⁺(∞) = 0`, `cusp_gcd = 1`). -/
def cocycle389a1PlusArr : Array ℤ :=
  #[0, 0, 0, 0, 0, 2, 0, 1, 0, -1, 0, 1, 0, 0, -1, 0, 1, 0, 1, 0,
    -1, 0, 0, 0, 1, -1, 0, 1, 1, 0, 0, -1, -2, -2, -1, -1, 0, 0, -1, 0,
    1, 0, -1, 1, -1, 0, -1, -2, -2, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -2,
    0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, -2, -2, -2,
    -2, -1, -1, 0, 0, -1, -2, 0, 0, -1, -1, -2, -1, 1, 1, 2, 2, 0, 0, 1,
    1, 0, -1, 1, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 0, 1, 0, 1, 1,
    -1, 0, -1, 0, -1, -1, 0, 0, -2, 0, 0, 0, 1, 0, 1, -1, 0, -1, 1, 1,
    1, 2, 0, 0, 0, 1, 0, -1, 1, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 1,
    1, 0, 0, 1, 1, 2, 0, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 2, 1,
    0, 0, 1, 0, 1, 1, 0, 0, 0, -2, -1, -2, -2, 0, 0, 0, 0, -2, -2, -1,
    -2, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 2, 2, 1, 1, 1, 1, 1, 2, 1,
    1, 1, 2, 0, 2, 1, 1, 0, 0, 1, 1, 2, 0, 2, 2, 2, 0, 0, 0, 0,
    2, 1, -1, 0, 1, 0, 0, 0, 2, 1, 1, 1, -1, 0, -1, 1, 0, 1, 0, 0,
    0, -2, 0, 0, -1, -1, 0, -1, 0, -1, 1, 1, 0, 1, 0, 1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, 0, 1, -1, 0, 1, 1, 0, 0, 2, 2, 1, 1, -1, -2, -1,
    -1, 0, 0, -2, -1, 0, 0, -1, -1, -2, -2, -2, -2, 0, 0, -1, -1, -1, 0, 0,
    0, 0, 0, 1, 0, 2, 0, 0, 0, 0, -2, -1, -1, -1, -1, 0, 0, 0, 0, 0,
    0, -2, -2, -1, 0, -1, 1, -1, 0, 1, 0, -1, 0, 0, -1, -1, -2, -2, -1, 0,
    0, 1, 1, 0, -1, 1, 0, 0, 0, -1, 0, 1, 0, 1, 0, -1, 0, 0, 1, 0,
    -1, 0, 1, 0, 2, 0, 0, 0, 0, 0]

/-- Unique primitive `390`-element odd Manin `-`-cocycle `ψ⁻_{389} ∈ H¹(X₀(389), ℤ)^-`
(`entries ∈ [-4, 4]`, `ψ⁻(0) = ψ⁻(∞) = 0`, `content_gcd = 1`). -/
def cocycle389a1MinusArr : Array ℤ :=
  #[0, 0, 0, 2, 0, 0, 0, -1, 1, -1, 0, 0, -1, -2, 1, 0, -1, 1, -1, -1,
    0, -1, 0, 1, -1, -1, 0, 1, -1, -1, -2, -3, -1, -1, 0, 0, 1, 1, 1, 0,
    0, -1, -1, -1, -1, -2, -3, 1, 1, -1, 1, -1, 1, 0, -1, -1, 1, -1, -1, 2,
    2, 1, 2, 0, 0, 0, 1, -2, -2, -2, -1, -2, -1, -1, -2, 0, -2, 0, 0, 0,
    0, 1, 2, 0, 2, 1, 2, 2, 2, 1, 3, 2, 4, 3, 1, 2, 0, 0, 2, 1,
    0, 0, 1, 0, 0, -1, 0, 0, 1, 2, 2, 1, 1, 3, 1, 0, 1, 2, -1, 1,
    -1, 2, 1, 2, 0, 1, 2, 1, 2, 2, 2, 2, 1, 2, 3, 1, 2, 2, 3, 1,
    1, 0, 0, 2, 0, 2, 1, 2, 4, 1, 0, 2, 2, 0, 1, 2, 0, 0, 1, -2,
    0, -1, 1, 1, 1, 1, 0, 0, -1, 1, -1, 2, -2, -1, -1, 0, -1, 0, -2, -3,
    -2, 0, -2, -1, -2, -2, -1, -1, -2, 0, -1, 0, 0, 2, 0, 0, -2, 0, 0, 1,
    0, 2, 1, 1, 2, 2, 1, 2, 0, 2, 3, 2, 0, 1, 0, 1, 1, 2, -2, 1,
    -1, 1, 0, 0, -1, -1, -1, -1, 1, 0, 2, -1, 0, 0, -2, -1, 0, -2, -2, 0,
    -1, -4, -2, -1, -2, 0, -2, 0, 0, -1, -1, -3, -2, -2, -1, -3, -2, -1, -2, -2,
    -2, -2, -1, -2, -1, 0, -2, -1, -2, 1, -1, 1, -2, -1, 0, -1, -3, -1, -1, -2,
    -2, -1, 0, 0, 1, 0, 0, -1, 0, 0, -1, -2, 0, 0, -2, -1, -3, -4, -2, -3,
    -1, -2, -2, -2, -1, -2, 0, -2, -1, 0, 0, 0, 0, 2, 0, 2, 1, 1, 2, 1,
    2, 2, 2, -1, 0, 0, 0, -2, -1, -2, -2, 1, 1, -1, 1, 1, 0, -1, 1, -1,
    1, -1, -1, 3, 2, 1, 1, 1, 1, 0, 0, -1, -1, -1, 0, 0, 1, 1, 3, 2,
    1, 1, -1, 0, 1, 1, -1, 0, 1, 0, 1, 1, -1, 1, 0, -1, 2, 1, 0, 0,
    1, -1, 1, 0, 0, 0, -2, 0, 0, 0]

/-! ### 3. Pure-Kernel Cohomology & Per-Prime Hecke Eigenform Certificates -/

set_option maxRecDepth 4096 in
theorem hCocyclePlus_389 :
    isManinPlusCocycleArr 389 cocycle389a1PlusArr = true := by decide

set_option maxRecDepth 4096 in
theorem hCocycleMinus_389 :
    isManinMinusCocycleArr 389 cocycle389a1MinusArr = true := by decide

set_option maxRecDepth 4096 in
theorem hHeckePlus_389_2 :
    isNonEisensteinHeckeEigenArr curve389a1 389 2 cocycle389a1PlusArr = true := by decide

set_option maxRecDepth 4096 in
theorem hHeckePlus_389_3 :
    isNonEisensteinHeckeEigenArr curve389a1 389 3 cocycle389a1PlusArr = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
-- pure-kernel Hecke verification across 390 M-symbols at ℓ = 5
theorem hHeckePlus_389_5 :
    isNonEisensteinHeckeEigenArr curve389a1 389 5 cocycle389a1PlusArr = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
-- pure-kernel Hecke verification across 390 M-symbols at ℓ = 7
theorem hHeckePlus_389_7 :
    isNonEisensteinHeckeEigenArr curve389a1 389 7 cocycle389a1PlusArr = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- pure-kernel Hecke verification across 390 M-symbols at ℓ = 11
theorem hHeckePlus_389_11 :
    isNonEisensteinHeckeEigenArr curve389a1 389 11 cocycle389a1PlusArr = true := by decide

theorem hHeckePlus_389_all :
    ([2, 3, 5, 7, 11] : List ℕ).all (fun ℓ =>
      isNonEisensteinHeckeEigenArr curve389a1 389 ℓ cocycle389a1PlusArr) = true := by
  simp [hHeckePlus_389_2, hHeckePlus_389_3, hHeckePlus_389_5,
    hHeckePlus_389_7, hHeckePlus_389_11]

set_option maxRecDepth 4096 in
theorem hHeckeMinus_389_2 :
    isNonEisensteinHeckeEigenArr curve389a1 389 2 cocycle389a1MinusArr = true := by decide

set_option maxRecDepth 4096 in
theorem hHeckeMinus_389_3 :
    isNonEisensteinHeckeEigenArr curve389a1 389 3 cocycle389a1MinusArr = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
-- pure-kernel Hecke verification across 390 M-symbols at ℓ = 5
theorem hHeckeMinus_389_5 :
    isNonEisensteinHeckeEigenArr curve389a1 389 5 cocycle389a1MinusArr = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
-- pure-kernel Hecke verification across 390 M-symbols at ℓ = 7
theorem hHeckeMinus_389_7 :
    isNonEisensteinHeckeEigenArr curve389a1 389 7 cocycle389a1MinusArr = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- pure-kernel Hecke verification across 390 M-symbols at ℓ = 11
theorem hHeckeMinus_389_11 :
    isNonEisensteinHeckeEigenArr curve389a1 389 11 cocycle389a1MinusArr = true := by decide

theorem hHeckeMinus_389_all :
    ([2, 3, 5, 7, 11] : List ℕ).all (fun ℓ =>
      isNonEisensteinHeckeEigenArr curve389a1 389 ℓ cocycle389a1MinusArr) = true := by
  simp [hHeckeMinus_389_2, hHeckeMinus_389_3, hHeckeMinus_389_5,
    hHeckeMinus_389_7, hHeckeMinus_389_11]

set_option maxRecDepth 4096 in
/-- **Certified Even Modular Package for `389.a1` (`r = 2`, Genus `32`)**. -/
def cert389a1PlusModular : ExactRank0Cert spec389a1 where
  cocycleArr := cocycle389a1PlusArr
  heckePrimes := [2, 3, 5, 7, 11]
  hPrimesNonEmpty := by decide
  hCocycleSize := by decide
  hCocycle := hCocyclePlus_389
  hPrimitive := by decide
  hHeckeEigen := hHeckePlus_389_all
  hCuspidalGcdPos := by decide

/-! ### 4. Exact Rank ≥ 2 Vanishing & Unit Clifford Shoelace Bivector Certificates -/

/-- **Exact Zero-Order Winding Annihilation on `389.a1` (Zero Intervals, Pure Kernel)**:
`L(389.a1, 1) / Ω_{389.a1} = 0` holds identically in `ℚ`. Combined with root-number parity
`W_{389.a1} = +1` (`spec389a1_first_deriv_zero`), both `0`-th and `1`-st orders vanish
algebraically, locking analytic rank `r_an(389.a1) ≥ 2`. -/
theorem lOverOmega_389a1_zero :
    cert389a1PlusModular.lOverOmega = (0 : ℚ) := by
  have hnum : (arrayWindingVal cert389a1PlusModular.cocycleArr).natAbs = 0 := by decide
  unfold ExactRank0Cert.lOverOmega
  rw [hnum]
  norm_num

/-- **Unit Clifford Shoelace Bivector Certificate (`ψ⁺ ∧ ψ⁻ = 1`)**:
Evaluated at modular symbols `x = 7` and `y = 8`, `(ψ⁺, ψ⁻)` takes values `(1, -1)` and `(0, 1)`,
spanning an exact unit-area fundamental parallelogram `det = 1 * 1 - (-1) * 0 = 1` in `ℤ²`. -/
theorem cliffordWedge_389a1_unit :
    cocycleWedgeAt cocycle389a1PlusArr cocycle389a1MinusArr 7 8 = 1 := by
  decide

end Elliptic

end ConstructiveContinuum
