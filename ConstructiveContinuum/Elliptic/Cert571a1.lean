/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Elliptic.ModularSymbols
import Mathlib.Tactic.NormNum

/-!
# Pure-Kernel Exact Rank-0 BSD Certificate for `571.a1` (`|Ш| = 4`)

File path: `ConstructiveContinuum/Elliptic/Cert571a1.lean`

Self-contained, Python-free, interval-free, `native_decide`-free Lean 4 kernel certificate
proving `L(571.a1, 1) / Ω_{571.a1} = 4` and `|Ш(571.a1)|_alg = 4` identically in `ℚ`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Elliptic

/-- Exact `572`-element primitive Manin `+`-eigen-cocycle for optimal curve `571.a1`
(`N = 571`, `gcd = 1`, `|ψ(∞)| = 8`, `cuspidalPeriodGcd = 1`), uniquely cut out by
`T_2^*, T_3^*, T_5^*, T_7^*` with eigenvalues `(0, 2, -2, 2)`. -/
def cocycle571a1Arr : Array ℤ :=
  #[
    -8, 0, -24, -8, -12, -14, -8, -3, 0, -11, 12, 8, -8, -4, -3, 4,
    -5, -2, -3, 0, -5, -4, 0, -8, -7, -4, 0, -8, -7, -5, 0, -3,
    -15, 6, -1, -7, -9, -9, -4, -7, -3, -5, 5, -4, 4, 1, -1, -10,
    -10, -17, -5, 4, -8, -16, -3, -9, -4, -12, -23, -22, -14, -15, 6, -1,
    -3, -7, -2, -10, -5, -9, -6, -8, -18, -6, 3, -13, -12, 0, -2, 1,
    -3, -9, -5, 7, 1, -6, 3, 0, -12, 0, -2, -1, 2, -4, 5, 8,
    -6, -4, -3, -5, 6, -1, 7, 2, -12, 0, 3, 5, 9, 0, 0, 9,
    2, 6, 14, 2, 3, -4, -1, 7, 3, 3, 4, 7, 5, 13, 11, 11,
    23, 1, 8, 9, -3, -2, 3, -1, 4, 4, -3, 0, 6, 9, 4, 12,
    -2, 1, 7, 1, 8, 8, 1, -3, 0, 6, -3, 6, -2, 3, -4, -1,
    -3, -9, 3, 3, -5, -9, -3, -3, 2, -1, -9, -12, -7, -6, -21, -6,
    -7, -6, -11, -3, -2, -6, 3, 2, 2, 1, 3, 12, 5, -4, 8, -16,
    -10, 8, 2, 5, 10, 8, -5, 2, -8, -13, -2, -1, 3, 7, 4, 3,
    -6, -6, -9, 1, 2, -11, 0, -3, -12, 5, 9, 6, -12, 3, 3, 1,
    -8, -7, 10, 0, -6, 10, 18, 12, 15, 21, 15, 1, 13, 16, 8, 4,
    9, 3, 9, 10, 0, -6, 8, 11, 5, 2, -1, 1, 3, -8, -14, -2,
    5, 5, 1, 4, -2, 7, 6, 9, 4, 6, 9, 12, 17, 7, -1, 22,
    8, 4, -4, -8, 14, -1, 12, 12, 12, 14, 6, 6, 16, 24, 24, 16,
    6, 6, 14, 12, 12, 12, -1, 14, -8, -4, 4, 8, 22, -1, 7, 17,
    12, 9, 6, 4, 9, 6, 7, -2, 4, 1, 5, 5, -2, -14, -8, 3,
    1, -1, 2, 5, 11, 8, -6, 0, 10, 9, 3, 9, 4, 8, 16, 13,
    1, 15, 21, 15, 12, 18, 10, -6, 0, 10, -7, -8, 1, 3, 3, -12,
    6, 9, 5, -12, -3, 0, -11, 2, 1, -9, -6, -6, 3, 4, 7, 3,
    -1, -2, -13, -8, 2, -5, 8, 10, 5, 2, 8, -10, -16, 8, -4, 5,
    12, 3, 1, 2, 2, 3, -6, -2, -3, -11, -6, -7, -6, -21, -6, -7,
    -12, -9, -1, 2, -3, -3, -9, -5, 3, 3, -9, -3, -1, -4, 3, -2,
    6, -3, 6, 0, -3, 1, 8, 8, 1, 7, 1, -2, 12, 4, 9, 6,
    0, -3, 4, 4, -1, 3, -2, -3, 9, 8, 1, 23, 11, 11, 13, 5,
    7, 4, 3, 3, 7, -1, -4, 3, 2, 14, 6, 2, 9, 0, 0, 9,
    5, 3, 0, -12, 2, 7, -1, 6, -5, -3, -4, -6, 8, 5, -4, 2,
    -1, -2, 0, -12, 0, 3, -6, 1, 7, -5, -9, -3, 1, -2, 0, -12,
    -13, 3, -6, -18, -8, -6, -9, -5, -10, -2, -7, -3, -1, 6, -15, -14,
    -22, -23, -12, -4, -9, -3, -16, -8, 4, -5, -17, -10, -10, -1, 1, 4,
    -4, 5, -5, -3, -7, -4, -9, -9, -7, -1, 6, -15, -3, 0, -5, -7,
    -8, 0, -4, -7, -8, 0, -4, -5, 0, -3, -2, -5, 4, -3, -4, -8,
    8, 12, -11, 0, -3, -8, -14, -12, -8, -24, 0, 8
  ]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- **Pure-Kernel Certified Modular Package for `571.a1`**:
Every Manin relation, primitivity, Hecke-eigenform (`ℓ ∈ {2, 3, 5, 7}`), and cuspidal-period
condition is independently verified by the Lean 4 kernel (`decide`). -/
def cert571a1Modular : ExactRank0Cert spec571a1 where
  cocycleArr := cocycle571a1Arr
  heckePrimes := [2, 3, 5, 7]
  hPrimesNonEmpty := by decide
  hCocycleSize := by decide
  hCocycle := by decide
  hPrimitive := by decide
  hHeckeEigen := by decide
  hCuspidalGcdPos := by decide

set_option maxRecDepth 4096 in
/-- **Exact Rational Period Ratio Theorem on `571.a1`**:
`L(571.a1, 1) / Ω_{571.a1} = 4` holds as an exact rational equality in `ℚ`. -/
theorem lOverOmega_571a1_exact :
    cert571a1Modular.lOverOmega = (4 : ℚ) := by
  have hnum : (cert571a1Modular.ψ (windingSymbol spec571a1.conductor)).natAbs = 8 := by decide
  have hden : cuspidalPeriodGcd spec571a1.conductor cert571a1Modular.ψ = 1 := by decide
  unfold ExactRank0Cert.lOverOmega
  rw [hnum, hden]
  norm_num

/-- **Exact Algebraic BSD Sha Theorem on `571.a1` (Zero Intervals, Pure Kernel)**:
With `#E(ℚ)_tors = 1` and `c₅₇₁ = 1`, `(1² / 1) * 4 = 4` identically in `ℚ`. -/
theorem exactSha_571a1_eq_four :
    cert571a1Modular.exactSha 1 = (4 : ℚ) := by
  unfold ExactRank0Cert.exactSha
  rw [lOverOmega_571a1_exact]
  dsimp only [spec571a1]
  rw [curve571a1_tamagawa]
  norm_num

end Elliptic

end ConstructiveContinuum