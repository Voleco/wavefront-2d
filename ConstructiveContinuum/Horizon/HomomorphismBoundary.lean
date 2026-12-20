/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Horizon.CatalanSpinorWavefront
public import ConstructiveContinuum.Horizon.ChiralDenominator
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.GroupWithZero.Action.Defs

/-!
# Cross-True Touchstone and the `(𝔾_a, +) ↔ (𝔾_m, ×)` Homomorphism Boundary (`HomomorphismBoundary`)

File path: `ConstructiveContinuum/Horizon/HomomorphismBoundary.lean`

This module formalizes the final boundary theorem of the stage (Main Result 4.4) strictly within
computable integer and rational arithmetic (zero `Real`, zero `noncomputable`):

1. **Primitive Cross-True State & Merged-Slot Falsification (`primitiveCrossKernel`)**:
   Extracts the halved integer kernel `W_cross^{prim}(H) = H W_step(2H) - W_+(2H)` at even scales
   `N = 2H` (including pure dyadic octaves `N = 2^m`), proving `A = 0`, `totalMass = 0`,
   half-horizon multiplicative denominator lock, and `P ≥ 2 / (2H + 1) > 0`. Consequently, for
   *every* rational candidate `u / v` (`v ≥ 1`), the merged additive combination `v P - u A` is
   strictly positive on `W_cross`, falsifying single-slot additive tests.
2. **Orthogonal Splitting on `DualRegisterGroup` (`hom_dualRegister_split`)**:
   Constructs the exact abelian product group `(ℤ × ℚ) × PrimeVec` together with the denominator-
   cleared state lift `liftDualRegisterState`, and proves that every `AddMonoidHom` out of the
   product splits into independent additive-slot and multiplicative-slot homomorphisms.
3. **Homomorphism Indistinguishability Theorem (`no_homomorphism_separates_candidate_from_cross`)**:
   Proves that in *every* abelian group `H`, any homomorphism `Φ` vanishing on both a candidate
   generator `(v, u, 0)` and the genuine `A = 0` cross-true state `g_cross = (0, p_cross, Υ_cross)`
   automatically vanishes on the infinite shifted lattice `(v, u + k p_cross, k Υ_cross)` (`k ∈ ℤ`);
   furthermore, for any torsion-free / `ℚ`-valued homomorphism that annihilates the multiplicative
   slot (`Φ ∘ inrMultSlot = 0`), vanishing on `g_cross` forces `Φ((0, q), 0) = 0` for *all* `q ∈ ℚ`,
   making all rational candidates `(v, u', 0)` (`u' ∈ ℚ`)
   completely indistinguishable from `(v, u, 0)`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Horizon

open Valuation

/-! ### 1. Primitive Cross-True Kernel & Falsification of Merged Additive Tests -/

/-- **Primitive Cross-True Integer Kernel** at even horizon `N = 2H`:
`W_cross^{prim}(H) = H * W_step(2H) - W_+(2H)` (removing the common factor `2` from
`crossTrueKernel (2H)`). -/
def primitiveCrossKernel (H : ℕ) : Kernel2D :=
  fun x w => (H : ℤ) * stepStateW (2 * H) x w - commStateWPlus (2 * H) x w

theorem crossTrueKernel_two_mul_eq (H : ℕ) (x w : ℕ) :
    crossTrueKernel (2 * H) x w = 2 * primitiveCrossKernel H x w := by
  unfold crossTrueKernel primitiveCrossKernel
  push_cast
  ring

theorem isSymmetric_primitiveCrossKernel (H : ℕ) :
    IsSymmetric (primitiveCrossKernel H) := by
  intro x w
  unfold primitiveCrossKernel
  rw [isSymmetric_stepStateW (2 * H) x w, isSymmetric_commStateWPlus (2 * H) x w]

theorem gammaCharge_primitiveCrossKernel_eq_zero {H : ℕ} (hH : 1 ≤ H) :
    gammaCharge (primitiveCrossKernel H) (2 * H) (4 * H) = 0 := by
  have hzero := gammaCharge_crossTrueKernel_eq_zero (N := 2 * H) (by omega)
  have h2N : 2 * (2 * H) = 4 * H := by omega
  rw [h2N] at hzero
  have hdouble :
      gammaCharge (crossTrueKernel (2 * H)) (2 * H) (4 * H) =
        2 * gammaCharge (primitiveCrossKernel H) (2 * H) (4 * H) := by
    unfold gammaCharge diagCharge
    have hcongr :
        intIntervalSum (fun x => crossTrueKernel (2 * H) x x) (2 * H) (4 * H + 1) =
          intIntervalSum (fun x => 2 * primitiveCrossKernel H x x) (2 * H) (4 * H + 1) :=
      intIntervalSum_congr_local fun x _ _ => crossTrueKernel_two_mul_eq H x x
    rw [hcongr]
    unfold intIntervalSum
    rw [Finset.mul_sum]
  omega

theorem totalMass_primitiveCrossKernel_eq_zero {H : ℕ} (hH : 1 ≤ H) :
    totalMass (primitiveCrossKernel H) (2 * H) (4 * H) = 0 := by
  have hzero := totalMass_crossTrueKernel_eq_zero (N := 2 * H) (by omega)
  have h2N : 2 * (2 * H) = 4 * H := by omega
  rw [h2N] at hzero
  have hdouble :
      totalMass (crossTrueKernel (2 * H)) (2 * H) (4 * H) =
        2 * totalMass (primitiveCrossKernel H) (2 * H) (4 * H) := by
    unfold totalMass
    have hinner : ∀ x : ℕ,
        intIntervalSum (fun w => crossTrueKernel (2 * H) x w) (2 * H) (4 * H + 1) =
          2 * intIntervalSum (fun w => primitiveCrossKernel H x w) (2 * H) (4 * H + 1) := by
      intro x
      have hc :
          intIntervalSum (fun w => crossTrueKernel (2 * H) x w) (2 * H) (4 * H + 1) =
            intIntervalSum (fun w => 2 * primitiveCrossKernel H x w) (2 * H) (4 * H + 1) :=
        intIntervalSum_congr_local fun w _ _ => crossTrueKernel_two_mul_eq H x w
      rw [hc]
      unfold intIntervalSum
      rw [Finset.mul_sum]
    rw [intIntervalSum_congr_local fun x _ _ => hinner x]
    unfold intIntervalSum
    rw [Finset.mul_sum]
  omega

theorem addSlot_crossTrueKernel_eq_two_mul_primitive (H : ℕ) :
    addSlot (crossTrueKernel (2 * H)) (2 * H) (4 * H) =
      2 * addSlot (primitiveCrossKernel H) (2 * H) (4 * H) := by
  unfold addSlot diagCharge
  rw [← intervalSum_mul_const]
  apply intervalSum_congr_local
  intro x _ _
  rw [crossTrueKernel_two_mul_eq H x x]
  push_cast
  ring

/-- **Strict Positivity of `addSlot` on `primitiveCrossKernel`**:
For every `H ≥ 1`, `2 / (2H + 1) ≤ addSlot (primitiveCrossKernel H) (2H) (4H)`, hence `P ≠ 0`. -/
theorem addSlot_primitiveCrossKernel_ge {H : ℕ} (hH : 1 ≤ H) :
    2 / (((2 * H + 1 : ℕ) : ℚ)) ≤ addSlot (primitiveCrossKernel H) (2 * H) (4 * H) ∧
      addSlot (primitiveCrossKernel H) (2 * H) (4 * H) ≠ 0 := by
  have hge := addSlot_crossTrueKernel_ge (N := 2 * H) (by omega)
  have h2N : 2 * (2 * H) = 4 * H := by omega
  rw [h2N, addSlot_crossTrueKernel_eq_two_mul_primitive H] at hge
  have hhalf :
      2 / (((2 * H + 1 : ℕ) : ℚ)) ≤ addSlot (primitiveCrossKernel H) (2 * H) (4 * H) := by
    have h4 : (4 : ℚ) / (((2 * H + 1 : ℕ) : ℚ)) =
        2 * (2 / (((2 * H + 1 : ℕ) : ℚ))) := by ring
    linarith [hge, h4]
  have hpos : (0 : ℚ) < 2 / (((2 * H + 1 : ℕ) : ℚ)) := by positivity
  exact ⟨hhalf, ne_of_gt (lt_of_lt_of_le hpos hhalf)⟩

/-- Half-horizon multiplicative denominator lock for `primitiveCrossKernel H`:
every `(primeExp (primitiveCrossKernel H) (2H) (4H) p).den` divides `lcmUpto (2H)`. -/
theorem primeExp_primitiveCrossKernel_den_dvd (H : ℕ) (p : Primes) :
    (primeExp (primitiveCrossKernel H) (2 * H) (4 * H) p).den ∣ lcmUpto (2 * H) := by
  have h4 : 4 * H = 2 * (2 * H) := by omega
  rw [h4]
  exact primeExp_octave_den_dvd (primitiveCrossKernel H) (2 * H) p

/-- Naive merged additive observable `M(u, v; W) = v * P(W) - u * A(W)` testing a rational
candidate `γ ?= u / v` while ignoring the multiplicative slot. -/
def mergedAdditiveObs (u : ℤ) (v : ℕ) (W : Kernel2D) (lo hi : ℕ) : ℚ :=
  (v : ℚ) * addSlot W lo hi - (u : ℚ) * (gammaCharge W lo hi : ℚ)

/-- **Falsification of Single-Slot Merged Additive Tests (Touchstone Theorem)**:
For *every* `N ≥ 2` and *every* rational candidate `u / v` (`u ∈ ℤ, v ≥ 1`), the true `A = 0`
state `crossTrueKernel N` forces `mergedAdditiveObs u v ≥ 4v / (N + 1) > 0` (`≠ 0`), even though
no contradiction against `γ = u / v` has occurred (its value balances the multiplicative slot). -/
theorem mergedAdditiveObs_crossTrueKernel_ge {N v : ℕ} (u : ℤ)
    (hN : 2 ≤ N) (hv : 1 ≤ v) :
    (4 * (v : ℚ)) / (((N + 1 : ℕ) : ℚ)) ≤
      mergedAdditiveObs u v (crossTrueKernel N) N (2 * N) ∧
    mergedAdditiveObs u v (crossTrueKernel N) N (2 * N) ≠ 0 := by
  unfold mergedAdditiveObs
  rw [gammaCharge_crossTrueKernel_eq_zero hN, Int.cast_zero, mul_zero, sub_zero]
  have hP := addSlot_crossTrueKernel_ge hN
  have hv_nn : (0 : ℚ) ≤ (v : ℚ) := Nat.cast_nonneg v
  have hv_pos : (0 : ℚ) < (v : ℚ) := Nat.cast_pos.mpr hv
  have hmul := mul_le_mul_of_nonneg_left hP hv_nn
  have hlhs : (v : ℚ) * (4 / (((N + 1 : ℕ) : ℚ))) =
      (4 * (v : ℚ)) / (((N + 1 : ℕ) : ℚ)) := by ring
  have hlb : (4 * (v : ℚ)) / (((N + 1 : ℕ) : ℚ)) ≤
      (v : ℚ) * addSlot (crossTrueKernel N) N (2 * N) := by
    linarith [hmul, hlhs]
  have hpos : (0 : ℚ) < (4 * (v : ℚ)) / (((N + 1 : ℕ) : ℚ)) := by positivity
  exact ⟨hlb, ne_of_gt (lt_of_lt_of_le hpos hlb)⟩

/-- Pure-octave specialization `N = 2^m` (`m ≥ 1`, `H = 2^{m-1}`)
on `primitiveCrossKernel`. -/
theorem mergedAdditiveObs_primitiveCross_octave_ne_zero {m v : ℕ} (u : ℤ)
    (_hm : 1 ≤ m) (hv : 1 ≤ v) :
    let H := 2 ^ (m - 1)
    mergedAdditiveObs u v (primitiveCrossKernel H) (2 * H) (4 * H) ≠ 0 := by
  intro H
  have hH : 1 ≤ H := Nat.one_le_pow (m - 1) 2 (by decide)
  unfold mergedAdditiveObs
  rw [gammaCharge_primitiveCrossKernel_eq_zero hH, Int.cast_zero, mul_zero, sub_zero]
  have hP_pos : (0 : ℚ) < addSlot (primitiveCrossKernel H) (2 * H) (4 * H) := by
    have hge := (addSlot_primitiveCrossKernel_ge hH).1
    have hlb : (0 : ℚ) < 2 / (((2 * H + 1 : ℕ) : ℚ)) := by positivity
    exact lt_of_lt_of_le hlb hge
  have hv_pos : (0 : ℚ) < (v : ℚ) := Nat.cast_pos.mpr hv
  exact ne_of_gt (mul_pos hv_pos hP_pos)

/-! ### 2. Exact Abelian Product `DualRegisterGroup` & Denominator-Cleared State Lift -/

/-- The exact dual-register abelian group `(ℤ × ℚ, +) × (PrimeVec, +)`
(isomorphic to `(ℤ × ℚ, +) × (ℚ_{>0}, ×)` via `PrimeVec.toRat`). -/
abbrev DualRegisterGroup : Type :=
  (ℤ × ℚ) × PrimeVec

/-- Pure candidate element `(v, u, 0)` encoding the additive hypothesis `v γ - u = 0` with trivial
multiplicative factor `1 ∈ ℚ_{>0}` (`0 : PrimeVec`). -/
def candidateGroupElem (u : ℚ) (v : ℤ) : DualRegisterGroup :=
  ((v, u), 0)

/-- Denominator-cleared multiplicative `PrimeVec` of `W` on `[lo, hi]`:
since `lcmUpto (hi - lo) * E_cut(n) = cutFluxScaled W lo hi n ∈ ℤ`, raising the multiplicative
product `∏ n^{E_cut(n)}` to the integer power `L = lcmUpto (hi - lo)` lands strictly inside
`PrimeVec`. -/
def scaledMultVec (W : Kernel2D) (lo hi : ℕ) : PrimeVec :=
  (Finset.range (hi - lo)).sum fun j =>
    let n := lo + 1 + j
    (cutFluxScaled W lo hi n) • ofPosNat n

private theorem primeVec_finset_sum_apply (m : ℕ) (g : ℕ → PrimeVec) (p : Primes) :
    ((Finset.range m).sum g) p = (Finset.range m).sum (fun j => g j p) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, PrimeVec.add_apply, ih]


private theorem nsmul_apply' (n : ℕ) (v : PrimeVec) (p : Primes) :
    (n • v) p = (n : ℤ) * v p := by
  induction n with
  | zero => rw [zero_nsmul]; simp
  | succ k ih =>
    rw [succ_nsmul, PrimeVec.add_apply, ih]
    push_cast
    ring

private theorem zsmul_apply' (z : ℤ) (v : PrimeVec) (p : Primes) :
    (z • v) p = z * v p := by
  cases z with
  | ofNat n =>
    change (n • v) p = (n : ℤ) * v p
    exact nsmul_apply' n v p
  | negSucc n =>
    rw [PrimeVec.negSucc_zsmul, PrimeVec.neg_apply, nsmul_apply', Int.negSucc_eq]
    push_cast
    ring

/-- Exact alignment between `scaledMultVec` and `primeExp`: for every prime `p`,
`((scaledMultVec W lo hi) p : ℚ) = lcmUpto (hi - lo) * primeExp W lo hi p`. -/
theorem scaledMultVec_apply_eq_lcm_mul_primeExp (W : Kernel2D) {lo hi : ℕ}
    (hlo : lo ≤ hi) (p : Primes) :
    ((scaledMultVec W lo hi p : ℤ) : ℚ) =
      ((lcmUpto (hi - lo) : ℕ) : ℚ) * primeExp W lo hi p := by
  unfold scaledMultVec primeExp
  rw [primeVec_finset_sum_apply]
  have hsub : (hi + 1) - (lo + 1) = hi - lo := by omega
  unfold intervalSum
  rw [hsub, Finset.mul_sum]
  have hcast_sum : ∀ m : ℕ,
      (((Finset.range m).sum (fun j =>
        ((cutFluxScaled W lo hi (lo + 1 + j)) • ofPosNat (lo + 1 + j)) p) : ℤ) : ℚ) =
        (Finset.range m).sum (fun j =>
          (((cutFluxScaled W lo hi (lo + 1 + j)) • ofPosNat (lo + 1 + j)) p : ℚ)) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Int.cast_add, ih]
  rw [hcast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zsmul_apply']
  have hcut := mul_lcmUpto_cutFlux W lo hi (lo + 1 + j)
  push_cast
  calc
    (cutFluxScaled W lo hi (lo + 1 + j) : ℚ) * (ofPosNat (lo + 1 + j) p : ℚ)
      = (ofPosNat (lo + 1 + j) p : ℚ) * (cutFluxScaled W lo hi (lo + 1 + j) : ℚ) := by ring
    _ = (ofPosNat (lo + 1 + j) p : ℚ) *
          (((lcmUpto (hi - lo) : ℕ) : ℚ) * cutFlux W lo hi (lo + 1 + j)) := by rw [← hcut]
    _ = ((lcmUpto (hi - lo) : ℕ) : ℚ) *
          ((ofPosNat (lo + 1 + j) p : ℚ) * cutFlux W lo hi (lo + 1 + j)) := by ring

/-- Exact lift of any `Kernel2D` state on `[lo, hi]` into `DualRegisterGroup` via uniform integer
scaling by `L = lcmUpto (hi - lo) > 0`:
`(L * A(W), L * P(W), scaledMultVec W lo hi)`. -/
def liftDualRegisterState (W : Kernel2D) (lo hi : ℕ) : DualRegisterGroup :=
  let L := lcmUpto (hi - lo)
  ((((L : ℤ) * gammaCharge W lo hi), ((L : ℚ) * addSlot W lo hi)),
    scaledMultVec W lo hi)

/-- Lifting `crossTrueKernel N` (`N ≥ 2`) produces an exact `A = 0` element in `DualRegisterGroup`
whose rational `P`-component is **strictly positive** (`≠ 0`). -/
theorem liftDualRegisterState_crossTrueKernel_spec {N : ℕ} (hN : 2 ≤ N) :
    (liftDualRegisterState (crossTrueKernel N) N (2 * N)).1.1 = 0 ∧
      0 < (liftDualRegisterState (crossTrueKernel N) N (2 * N)).1.2 ∧
      (liftDualRegisterState (crossTrueKernel N) N (2 * N)).1.2 ≠ 0 := by
  unfold liftDualRegisterState
  dsimp only
  rw [gammaCharge_crossTrueKernel_eq_zero hN, mul_zero]
  have hL_pos : (0 : ℚ) < ((lcmUpto (2 * N - N) : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (lcmUpto_pos (2 * N - N))
  have hP_pos : (0 : ℚ) < addSlot (crossTrueKernel N) N (2 * N) := by
    have hge := addSlot_crossTrueKernel_ge hN
    have hlb : (0 : ℚ) < 4 / (((N + 1 : ℕ) : ℚ)) := by positivity
    exact lt_of_lt_of_le hlb hge
  have hprod_pos : (0 : ℚ) <
      ((lcmUpto (2 * N - N) : ℕ) : ℚ) * addSlot (crossTrueKernel N) N (2 * N) :=
    mul_pos hL_pos hP_pos
  exact ⟨rfl, hprod_pos, ne_of_gt hprod_pos⟩

/-! ### 3. Orthogonal Homomorphism Splitting & The `(𝔾_a, +) ↔ (𝔾_m, ×)` Boundary -/

/-- Additive-slot injection `(a, p) ↦ ((a, p), 0)` into `DualRegisterGroup`. -/
def inlAddSlot : (ℤ × ℚ) →+ DualRegisterGroup where
  toFun ap := (ap, 0)
  map_zero' := rfl
  map_add' _ _ := Prod.ext rfl (add_zero 0).symm

/-- Multiplicative-slot injection `Υ ↦ ((0, 0), Υ)` into `DualRegisterGroup`. -/
def inrMultSlot : PrimeVec →+ DualRegisterGroup where
  toFun Υ := ((0, 0), Υ)
  map_zero' := rfl
  map_add' _ _ := Prod.ext (Prod.ext (add_zero 0).symm (add_zero 0).symm) rfl

/-- **Orthogonal Splitting of Abelian Group Homomorphisms (`Hom(G_add × G_mult, H)`)**:
Every additive-monoid/group homomorphism `Φ : DualRegisterGroup →+ H` decomposes uniquely into
independent additive-slot and multiplicative-slot homomorphisms with **zero cross-slot coupling**:
`Φ ((a, p), Υ) = Φ ((a, p), 0) + Φ ((0, 0), Υ)`. -/
theorem hom_dualRegister_split {H : Type*} [AddCommGroup H]
    (Φ : DualRegisterGroup →+ H) (ap : ℤ × ℚ) (Υ : PrimeVec) :
    Φ (ap, Υ) = Φ (inlAddSlot ap) + Φ (inrMultSlot Υ) := by
  have hsum : (ap, Υ) = inlAddSlot ap + inrMultSlot Υ := by
    cases ap with
    | mk a p =>
      unfold inlAddSlot inrMultSlot
      dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      exact Prod.ext (Prod.ext (add_zero a).symm (add_zero p).symm) (zero_add Υ).symm
  rw [hsum, Φ.map_add]

/-- **Universal Coset Indistinguishability Theorem (Arbitrary Target Group `H`)**:
Let `Φ : DualRegisterGroup →+ H` be *any* group homomorphism into *any* abelian group `H`.
If `Φ` vanishes on both a rational candidate `candidateGroupElem u v` and the genuine `A = 0`
state `g_cross = liftDualRegisterState (crossTrueKernel N) N (2N)` (`N ≥ 2`), then for every
`k ∈ ℤ`, the distinct state `((v, u + k * p_cross), k • Υ_cross)` lies identically in `ker Φ`
while shifting the additive `P`-slot by `k * p_cross` (`≠ 0` for `k ≠ 0`). -/
theorem no_homomorphism_separates_candidate_from_cross {H : Type*} [AddCommGroup H]
    (Φ : DualRegisterGroup →+ H) {N : ℕ} (hN : 2 ≤ N) (u : ℚ) (v : ℤ)
    (hCand : Φ (candidateGroupElem u v) = 0)
    (hCross : Φ (liftDualRegisterState (crossTrueKernel N) N (2 * N)) = 0)
    (k : ℤ) :
    let gCross := liftDualRegisterState (crossTrueKernel N) N (2 * N)
    Φ (((v, u + (k : ℚ) * gCross.1.2), k • gCross.2)) = 0 ∧
      (k ≠ 0 → u + (k : ℚ) * gCross.1.2 ≠ u) := by
  intro gCross
  obtain ⟨hA0, _, hP_ne⟩ := liftDualRegisterState_crossTrueKernel_spec hN
  change gCross.1.1 = 0 at hA0
  change gCross.1.2 ≠ 0 at hP_ne
  have hzsmul_eq :
      candidateGroupElem u v + k • gCross =
        (((v, u + (k : ℚ) * gCross.1.2), k • gCross.2)) := by
    rcases gCross with ⟨⟨aC, pC⟩, ΥC⟩
    dsimp only at hA0 ⊢
    subst hA0
    unfold candidateGroupElem
    have hfst1 : v + k • (0 : ℤ) = v := by simp
    have hfst2 : u + k • pC = u + (k : ℚ) * pC := by
      rw [zsmul_eq_mul]
    have hsnd : (0 : PrimeVec) + k • ΥC = k • ΥC := zero_add _
    exact Prod.ext (Prod.ext hfst1 hfst2) hsnd
  refine ⟨?_, ?_⟩
  · rw [← hzsmul_eq, Φ.map_add, map_zsmul, hCand, hCross, smul_zero, add_zero]
  · intro hk hEq
    have hmul0 : (k : ℚ) * gCross.1.2 = 0 := by linarith [hEq]
    have hk_q : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk
    exact hP_ne ((mul_eq_zero.mp hmul0).resolve_left hk_q)

/-- **Total Collapse of Multiplicative-Blind Rational Homomorphisms (`(𝔾_a, +) ↔ (𝔾_m, ×)`)**:
Let `Φ : DualRegisterGroup →+ ℚ` be *any* rational-valued group homomorphism that eliminates the
multiplicative `PrimeVec` slot (`∀ Υ, Φ((0, 0), Υ) = 0`, e.g., after imposing linear log-free
constraints). If `Φ` respects the true `A = 0` relation `g_cross` (`Φ(g_cross) = 0`), then:
1. `Φ((0, q), 0) = 0` identically for **every** `q ∈ ℚ`;
2. `Φ(candidateGroupElem u₁ v) = Φ(candidateGroupElem u₂ v)` for **all** `u₁, u₂ ∈ ℚ`—meaning `Φ`
   is 100% blind to the numerator `u` of any candidate rational value `γ ?= u / v`! -/
theorem mult_blind_rat_hom_collapses_all_candidates
    (Φ : DualRegisterGroup →+ ℚ) {N : ℕ} (hN : 2 ≤ N)
    (hMultZero : ∀ Υ : PrimeVec, Φ (inrMultSlot Υ) = 0)
    (hCross : Φ (liftDualRegisterState (crossTrueKernel N) N (2 * N)) = 0) :
    (∀ q : ℚ, Φ (((0 : ℤ), q), 0) = 0) ∧
      (∀ (v : ℤ) (u₁ u₂ : ℚ),
        Φ (candidateGroupElem u₁ v) = Φ (candidateGroupElem u₂ v)) := by
  let gCross := liftDualRegisterState (crossTrueKernel N) N (2 * N)
  obtain ⟨hA0, _, hP_ne⟩ := liftDualRegisterState_crossTrueKernel_spec hN
  change gCross.1.1 = 0 at hA0
  change gCross.1.2 ≠ 0 at hP_ne
  let pC : ℚ := gCross.1.2
  have hpC_zero : Φ (((0 : ℤ), pC), 0) = 0 := by
    have hsplit := hom_dualRegister_split Φ gCross.1 gCross.2
    have hg_eq : (gCross.1, gCross.2) = gCross := Prod.mk.eta
    have hg1 : gCross.1 = (0, pC) := Prod.ext hA0 rfl
    rw [hg_eq, hCross, hg1, hMultZero gCross.2, add_zero] at hsplit
    exact hsplit.symm
  let ψ : ℚ →+ ℚ :=
    { toFun := fun q => Φ (((0 : ℤ), q), 0)
      map_zero' := Φ.map_zero
      map_add' := fun q₁ q₂ => by
        have h : (((0 : ℤ), q₁ + q₂), (0 : PrimeVec)) =
            (((0 : ℤ), q₁), (0 : PrimeVec)) + (((0 : ℤ), q₂), (0 : PrimeVec)) :=
          Prod.ext (Prod.ext (add_zero 0).symm rfl) (add_zero 0).symm
        rw [h, Φ.map_add] }
  have hψ_all : ∀ q : ℚ, ψ q = 0 := by
    intro q
    let r : ℚ := q / pC
    have hd_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hq_eq : q = r * pC := (div_mul_cancel₀ q hP_ne).symm
    have hnsmul : r.den • ψ q = r.num • ψ pC := by
      have h1 : r.den • ψ q = ψ (r.den • q) := (map_nsmul ψ r.den q).symm
      have h2 : r.num • ψ pC = ψ (r.num • pC) := (map_zsmul ψ r.num pC).symm
      have hrat : r.den • q = r.num • pC := by
        change (r.den : ℚ) * q = (r.num : ℚ) * pC
        have hr : (r.den : ℚ) * r = (r.num : ℚ) := by
          conv_lhs => arg 2; rw [← Rat.num_div_den r]
          exact mul_div_cancel₀ _ hd_ne
        rw [hq_eq, ← mul_assoc, hr]
      rw [h1, h2, hrat]
    change Φ (((0 : ℤ), pC), 0) = 0 at hpC_zero
    have hψ_pC : ψ pC = 0 := hpC_zero
    rw [hψ_pC, smul_zero] at hnsmul
    change (r.den : ℚ) * ψ q = 0 at hnsmul
    exact (mul_eq_zero.mp hnsmul).resolve_left hd_ne
  refine ⟨hψ_all, ?_⟩
  intro v u₁ u₂
  have hdiff :
      candidateGroupElem u₁ v - candidateGroupElem u₂ v =
        (((0 : ℤ), u₁ - u₂), 0) := by
    unfold candidateGroupElem
    exact Prod.ext (Prod.ext (sub_self v) rfl) (sub_self (0 : PrimeVec))
  have hsub0 : Φ (candidateGroupElem u₁ v) - Φ (candidateGroupElem u₂ v) = 0 := by
    rw [← Φ.map_sub, hdiff]
    exact hψ_all (u₁ - u₂)
  linarith [hsub0]

end Horizon

end ConstructiveContinuum
