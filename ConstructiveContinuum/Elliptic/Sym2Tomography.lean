/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Elliptic.MazurTateMoments
public import ConstructiveContinuum.Horizon.ExteriorFlux
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `Sym²` Modular-Symbol Tomography, Veronese Rank-3 Collapse, and Anharmonic Inversion

File path: `ConstructiveContinuum/Elliptic/Sym2Tomography.lean`

Pure theory and kernel-strict CRT operators connecting `1`-dimensional integer modular symbols
`ψ⁺` to `2`-dimensional Mordell--Weil local projections (`Real`-free, `i`-free, radical-free,
`sorry`-free, `native_decide`-free):

1. **Universal `Sym²` Veronese Rank-`3` Collapse (`veronese4x4_det_eq_zero`)**:
   Over ANY commutative ring `R`, `S_{ij} = C · α_i · α_j · (u_i v_j - v_i u_j)²` has exact
   `4 × 4` determinant `0` (`Horizon.ringDet = 0`).
2. **Universal Radical-Free Anharmonic Tomography Theorem (`anharmonic_slope_recovery`)**:
   Over ANY field `F` with `2 ≠ 0`, four-prime cross-ratios cancel `C` and all unknown local
   scalings `(α_a, α_b, α_c, α_k)`, recovering `X_k = (1 + A_k - B_k) / 2` linearly.
3. **Kernel-Strict CRT Two-Prime Operator (`twoPrimeSymEntry`, `blindProjectiveDir`)**:
   Uses `forceNat` strict evaluation and exposes `twoPrimeOuterRun_add` for chunked proofs.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Elliptic

/-! ### 1. Universal Algebraic Theorems: Veronese Rank-3 Collapse & Anharmonic Inversion -/

/-- Scaled squared `2 × 2` Shoelace determinant `C * α_i * α_j * (u_i v_j - v_i u_j)²`
modeling the two-prime Mazur--Tate--Kurihara symmetric tensor over any commutative ring `R`. -/
def sym2DetSqEntry {R : Type*} [CommRing R] (C : R)
    (α u v : Fin 4 → R) (i j : Fin 4) : R :=
  C * α i * α j * (u i * v j - v i * u j) ^ 2

private theorem finSum_three {R : Type*} [AddCommMonoid R] (f : Fin 3 → R) :
    Horizon.finSum f = f 0 + (f 1 + f 2) := by
  unfold Horizon.finSum
  rw [Horizon.finSum_two]
  rfl

private theorem finSum_four {R : Type*} [AddCommMonoid R] (f : Fin 4 → R) :
    Horizon.finSum f = f 0 + (f 1 + (f 2 + f 3)) := by
  unfold Horizon.finSum
  rw [finSum_three]
  rfl

private theorem ringDet_three {R : Type*} [CommRing R] (A : Fin 3 → Fin 3 → R) :
    Horizon.ringDet A =
      A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
      A 1 0 * (A 0 1 * A 2 2 - A 0 2 * A 2 1) +
      A 2 0 * (A 0 1 * A 1 2 - A 0 2 * A 1 1) := by
  unfold Horizon.ringDet
  rw [finSum_three]
  rw [ringDet_two, ringDet_two, ringDet_two]
  change (-1 : R) ^ 0 * A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) +
    ((-1 : R) ^ 1 * A 1 0 * (A 0 1 * A 2 2 - A 0 2 * A 2 1) +
      (-1 : R) ^ 2 * A 2 0 * (A 0 1 * A 1 2 - A 0 2 * A 1 1)) = _
  ring

private theorem ringDet_four {R : Type*} [CommRing R] (A : Fin 4 → Fin 4 → R) :
    Horizon.ringDet A =
      A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
               A 2 1 * (A 1 2 * A 3 3 - A 1 3 * A 3 2) +
               A 3 1 * (A 1 2 * A 2 3 - A 1 3 * A 2 2)) -
      A 1 0 * (A 0 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
               A 2 1 * (A 0 2 * A 3 3 - A 0 3 * A 3 2) +
               A 3 1 * (A 0 2 * A 2 3 - A 0 3 * A 2 2)) +
      A 2 0 * (A 0 1 * (A 1 2 * A 3 3 - A 1 3 * A 3 2) -
               A 1 1 * (A 0 2 * A 3 3 - A 0 3 * A 3 2) +
               A 3 1 * (A 0 2 * A 1 3 - A 0 3 * A 1 2)) -
      A 3 0 * (A 0 1 * (A 1 2 * A 2 3 - A 1 3 * A 2 2) -
               A 1 1 * (A 0 2 * A 2 3 - A 0 3 * A 2 2) +
               A 2 1 * (A 0 2 * A 1 3 - A 0 3 * A 1 2)) := by
  unfold Horizon.ringDet
  rw [finSum_four]
  rw [ringDet_three, ringDet_three, ringDet_three, ringDet_three]
  change (-1 : R) ^ 0 * A 0 0 *
      (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
       A 2 1 * (A 1 2 * A 3 3 - A 1 3 * A 3 2) +
       A 3 1 * (A 1 2 * A 2 3 - A 1 3 * A 2 2)) +
    ((-1 : R) ^ 1 * A 1 0 *
      (A 0 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
       A 2 1 * (A 0 2 * A 3 3 - A 0 3 * A 3 2) +
       A 3 1 * (A 0 2 * A 2 3 - A 0 3 * A 2 2)) +
    ((-1 : R) ^ 2 * A 2 0 *
      (A 0 1 * (A 1 2 * A 3 3 - A 1 3 * A 3 2) -
       A 1 1 * (A 0 2 * A 3 3 - A 0 3 * A 3 2) +
       A 3 1 * (A 0 2 * A 1 3 - A 0 3 * A 1 2)) +
    (-1 : R) ^ 3 * A 3 0 *
      (A 0 1 * (A 1 2 * A 2 3 - A 1 3 * A 2 2) -
       A 1 1 * (A 0 2 * A 2 3 - A 0 3 * A 2 2) +
       A 2 1 * (A 0 2 * A 1 3 - A 0 3 * A 1 2)))) = _
  ring

/-- **Universal `Sym²` Veronese Rank-`3` Collapse Theorem**:
Over any commutative ring `R`, for ANY global constant `C`, ANY local scalings `α : Fin 4 → R`,
and ANY `2D` vectors `(u i, v i) ∈ R²`, the `4 × 4` symmetric matrix
`S_{ij} = C α_i α_j (u_i v_j - v_i u_j)²` satisfies `ringDet S = 0` identically. -/
theorem veronese4x4_det_eq_zero {R : Type*} [CommRing R] (C : R)
    (α u v : Fin 4 → R) :
    Horizon.ringDet (sym2DetSqEntry C α u v) = 0 := by
  rw [ringDet_four]
  simp only [sym2DetSqEntry]
  ring

/-- **Universal Radical-Free Anharmonic Slope Recovery Theorem**:
Over any field `F` of characteristic `≠ 2`, four-point cross-ratios `(A, B)` cancel `C` and
all unknown local scalings `(α_a, α_b, α_c, α_k)`, recovering `X = (1 + A - B) / 2`. -/
theorem anharmonic_slope_recovery {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {C α_a α_b α_c α_k X : F}
    (hC : C ≠ 0) (ha : α_a ≠ 0) (hb : α_b ≠ 0) (hc : α_c ≠ 0) (hk : α_k ≠ 0) :
    let s_ab : F := C * α_a * α_b * (1 * 1 - 0 * 0) ^ 2
    let s_ac : F := C * α_a * α_c * (1 * 1 - 0 * 1) ^ 2
    let s_bc : F := C * α_b * α_c * (0 * 1 - 1 * 1) ^ 2
    let s_ak : F := C * α_a * α_k * (1 * X - 0 * 1) ^ 2
    let s_bk : F := C * α_b * α_k * (0 * X - 1 * 1) ^ 2
    let s_ck : F := C * α_c * α_k * (1 * X - 1 * 1) ^ 2
    let A : F := (s_ak * s_bc) / (s_bk * s_ac)
    let B : F := (s_ck * s_ab) / (s_bk * s_ac)
    (1 + A - B) / 2 = X := by
  intro s_ab s_ac s_bc s_ak s_bk s_ck A B
  have h_sac : s_ac ≠ 0 := by
    dsimp only [s_ac]
    simp only [mul_one, sub_zero, one_pow]
    exact mul_ne_zero (mul_ne_zero hC ha) hc
  have h_sbk : s_bk ≠ 0 := by
    dsimp only [s_bk]
    have h1 : (0 * X - 1 * 1) ^ 2 = (1 : F) := by ring
    rw [h1, mul_one]
    exact mul_ne_zero (mul_ne_zero hC hb) hk
  have hden : s_bk * s_ac ≠ 0 := mul_ne_zero h_sbk h_sac
  dsimp only [A, B, s_ab, s_ac, s_bc, s_ak, s_bk, s_ck]
  field_simp [hC, ha, hb, hc, hk, h2]
  ring

/-! ### 2. Kernel-Strict CRT Two-Prime Modular Symbol Operator & Blind Slope Solver -/

/-- Forces a `ℕ` expression to WHNF inside the Lean 4 kernel to prevent lazy accumulator thunks. -/
def forceNat {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem forceNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceNat n k = k n := by
  cases n <;> rfl

/-- Inner `b`-loop accumulating `∑_{k_b = 0}^{p₂ - 2} (k_b mod ℓ) * ψ⁺(c(a, g₂^{k_b}) / (p₁ p₂))`
modulo `ℓ` with strict per-step forcing. -/
def twoPrimeInnerLoop (N : ℕ) (invTree : ℕ × FastTree ℕ) (psiTree : ℕ × FastTree ℤ)
    (ell p₂ g₂ den term1 coeff2 ka : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | rem + 1, kb, b, acc =>
    forceNat ((b * g₂) % p₂) fun bNext =>
      let kbMod : ℕ := kb % ell
      if kbMod == 0 then
        twoPrimeInnerLoop N invTree psiTree ell p₂ g₂ den term1 coeff2 ka rem (kb + 1) bNext acc
      else
        let c : ℕ := (term1 + b * coeff2) % den
        let psiVal : ℤ := evalModSymWithTrees N invTree psiTree (c : ℤ) den
        let psiMod : ℕ := zmodNat psiVal ell
        forceNat ((acc + ka * kbMod * psiMod) % ell) fun acc' =>
          twoPrimeInnerLoop N invTree psiTree ell p₂ g₂ den term1 coeff2 ka rem (kb + 1) bNext acc'

/-- Single outer step advancing `(a, acc) ↦ (a · g₁ mod p₁, acc')`. -/
def twoPrimeOuterStep (N : ℕ) (invTree : ℕ × FastTree ℕ) (psiTree : ℕ × FastTree ℤ)
    (ell p₁ g₁ p₂ g₂ den coeff1 coeff2 ka : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  let a := st.1
  let acc := st.2
  let aNext := (a * g₁) % p₁
  let kaMod := ka % ell
  if kaMod == 0 then (aNext, acc)
  else
    let term1 := (a * coeff1) % den
    let acc' :=
      twoPrimeInnerLoop N invTree psiTree ell p₂ g₂ den term1 coeff2 kaMod (p₂ - 1) 0 1 acc
    (aNext, acc')

/-- Outer `a`-loop returning `(a_end, acc_end)` so large prime pairs can be split into chunks. -/
def twoPrimeOuterRun (N : ℕ) (invTree : ℕ × FastTree ℕ) (psiTree : ℕ × FastTree ℤ)
    (ell p₁ g₁ p₂ g₂ den coeff1 coeff2 : ℕ) : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, st => st
  | rem + 1, ka, st =>
    let st' := twoPrimeOuterStep N invTree psiTree ell p₁ g₁ p₂ g₂ den coeff1 coeff2 ka st
    forceNat st'.1 fun a' =>
      forceNat st'.2 fun acc' =>
        twoPrimeOuterRun N invTree psiTree ell p₁ g₁ p₂ g₂ den coeff1 coeff2
          rem (ka + 1) (a', acc')

/-- **Chunk-Splitting Lemma**: decomposes `r₁ + r₂` outer rows into two independent kernel runs. -/
theorem twoPrimeOuterRun_add (N : ℕ) (invTree : ℕ × FastTree ℕ) (psiTree : ℕ × FastTree ℤ)
    (ell p₁ g₁ p₂ g₂ den coeff1 coeff2 : ℕ) :
    ∀ (r₁ r₂ ka : ℕ) (st : ℕ × ℕ),
      twoPrimeOuterRun N invTree psiTree ell p₁ g₁ p₂ g₂ den coeff1 coeff2 (r₁ + r₂) ka st =
        twoPrimeOuterRun N invTree psiTree ell p₁ g₁ p₂ g₂ den coeff1 coeff2 r₂ (ka + r₁)
          (twoPrimeOuterRun N invTree psiTree ell p₁ g₁ p₂ g₂ den coeff1 coeff2 r₁ ka st)
  | 0, _, _, _ => by
    simp [twoPrimeOuterRun]
  | r₁ + 1, r₂, ka, st => by
      rw [Nat.succ_add]
      simp only [twoPrimeOuterRun, forceNat_eq]
      rw [twoPrimeOuterRun_add N invTree psiTree ell p₁ g₁ p₂ g₂ den coeff1 coeff2 r₁ r₂ (ka + 1)]
      have hka : ka + 1 + r₁ = ka + (r₁ + 1) := by omega
      rw [hka]

/-- **Exact CRT Two-Prime Symmetric Tensor Entry `twoPrimeSymEntryWithTrees`**:
Evaluates `S(p₁, p₂) mod ℓ` purely from the integer modular symbol trees (`0` if `p₁ = p₂`). -/
def twoPrimeSymEntryWithTrees (N : ℕ) (invTree : ℕ × FastTree ℕ) (psiTree : ℕ × FastTree ℤ)
    (ell p₁ p₂ : ℕ) : ℕ :=
  if ell < 3 ∨ p₁ < 3 ∨ p₂ < 3 ∨ p₁ == p₂ then 0
  else
    let g₁ : ℕ := primitiveRoot p₁
    let g₂ : ℕ := primitiveRoot p₂
    let den : ℕ := p₁ * p₂
    let inv_p₂ : ℕ := invModPrime (p₂ % p₁) p₁
    let inv_p₁ : ℕ := invModPrime (p₁ % p₂) p₂
    let coeff1 : ℕ := p₂ * inv_p₂
    let coeff2 : ℕ := p₁ * inv_p₁
    (twoPrimeOuterRun N invTree psiTree ell p₁ g₁ p₂ g₂ den coeff1 coeff2 (p₁ - 1) 0 (1, 0)).2

def twoPrimeSymEntry (N : ℕ) (arr : Array ℤ) (ell p₁ p₂ : ℕ) : ℕ :=
  twoPrimeSymEntryWithTrees N (mkInvTree N) (FastTree.ofList 0 arr.toList) ell p₁ p₂

/-- **Blind Four-Prime Anharmonic Projective Reconstruction `blindProjectiveDir`**:
Given reference Kolyvagin primes `(p_a, p_b, p_c)` and target prime `p_k`, recovers the canonical
projective direction `(u_k, v_k) ∈ {0, 1} × [0, ℓ)` in `ℙ¹(𝔽_ℓ)` purely from `ψ⁺`, without
knowing any rational points on `E(ℚ)` and without extracting square roots. -/
def blindProjectiveDir (N : ℕ) (arr : Array ℤ) (ell p_a p_b p_c p_k : ℕ) : ℕ × ℕ :=
  if p_k == p_a then (1, 0)
  else if p_k == p_b then (0, 1)
  else if p_k == p_c then (1, 1)
  else
    let evalS := twoPrimeSymEntry N arr ell
    let s_bk := evalS p_b p_k
    if s_bk == 0 then (1, 0)
    else
      let s_ab := evalS p_a p_b
      let s_ac := evalS p_a p_c
      let s_bc := evalS p_b p_c
      let s_ak := evalS p_a p_k
      let s_ck := evalS p_c p_k
      let denInv := invModPrime ((s_bk * s_ac) % ell) ell
      let A := (s_ak * s_bc * denInv) % ell
      let B := (s_ck * s_ab * denInv) % ell
      let inv2 := invModPrime 2 ell
      let X := ((1 + A + ell - B) * inv2) % ell
      (1, X)

end Elliptic

end ConstructiveContinuum
