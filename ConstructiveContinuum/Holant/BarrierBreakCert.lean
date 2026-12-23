/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Holant.OpenSchurHolant
public import ConstructiveContinuum.Horizon.GaugeRankBarrier
public import ConstructiveContinuum.Horizon.HomomorphismBoundary
public import ConstructiveContinuum.Horizon.PrimePoleUnwinding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.Defs

/-!
# Breaking the `(𝔾_a, +) ↔ (𝔾_m, ×)` Homomorphism Barrier via
`β₁ = 1` Schur–Holant (`BarrierBreakCert`)

File path: `ConstructiveContinuum/Holant/BarrierBreakCert.lean`

This file executes the Stage-2 capstone verification, coupling `OpenSchurHolant` (`schurInv` loop
elimination) and `BipartiteNet` (`K_{2,2}` ring distributivity) to break the orthogonal splitting
barriers established in `Horizon/GaugeRankBarrier.lean` and `Horizon/HomomorphismBoundary.lean`:

1. **Zero-Direct-Wire `β₁ = 1` Feedback Network (`barrierOpenPortNet : OpenPortNet 2 2`)**:
   `K_pp = 0` with skew-Hermitian internal 2-cycle `K_II`, compressing via `schurInv` to the
   rank-2 symplectic boundary operator `H_eff(∂) = -(1/2) [[1, 1], [-1, 1]]` (`det2x2 = 1/2 ≠ 0`).
2. **Slot-Isolated Chiral Contraction (`barrierHolantFunctional`)**:
   Wires additive slot `(a, p)` strictly into port `α` and multiplicative slot `Υ` strictly
   into chiral port `β = (1 + r, 1 - r)`, contracting via
   `H_eff(∂)` to `c_A * a + p * (1 - μ(Υ)/μ(Υ_ref))`.
3. **Four-Fold Strict Barrier-Breaking Verification + Coset Symmetry Breaking**:
   (i) Exact annihilation on `gaugeNullKernel`;
   (ii) Simultaneous `g_cross = 0` and multiplicative-slot blindness `inrMultSlot Υ = 0`;
   (iii) Strict separation of all rational candidates `u₁ ≠ u₂`
   (defeating `mult_blind_rat_hom_collapses_all_candidates`);
   (iv) Non-zero mixed second difference `-p_cross < 0` ruling out *any* (even non-linear!)
        splitting `Φ_add(g.1) + Φ_mult(g.2)`, plus `k = ±1` coset-lattice symmetry breaking.
4. **Zero-Hypothesis End-to-End Certificate at `N = 2` (`fourth_barrier_broken_N2`)**:
   Proves `scaledMultVec (crossTrueKernel 2) 2 4 Primes.p2 = 8` unconditionally and discharges all
   hypotheses on the concrete linear probe `prime2Hom`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Holant

open Valuation Valuation.RatComplex Horizon Clifford

/-! ### 1. Zero-Direct-Wire `β₁ = 1` Open-Port Feedback Network (`barrierOpenPortNet`) -/

/-- `OpenPortNet 2 2` with **zero direct boundary wires** (`K_pp = 0`), identity port-loop coupling,
and a skew-Hermitian `β₁ = 1` internal feedback loop `K_II = [[0, 1], [-1, 0]]`. -/
def barrierOpenPortNet : OpenPortNet 2 2 :=
  ofRatOpenPortNet
    (fun _ _ => 0)
    (fun i k => if i = k then 1 else 0)
    (fun k j => if k = j then -1 else 0)
    (fun k l => if k = 0 ∧ l = 1 then 1 else if k = 1 ∧ l = 0 then -1 else 0)

theorem isSkewHermitian_barrierOpenPortNet : IsSkewHermitian barrierOpenPortNet.fullMat := by
  unfold IsSkewHermitian
  decide

theorem isStrictlyAccretive_barrierOpenPortNet :
    IsStrictlyAccretive (1 - barrierOpenPortNet.fullMat) :=
  isStrictlyAccretive_one_sub_of_skew isSkewHermitian_barrierOpenPortNet

/-- Explicit `2 × 2` inverse `(1/2) * [[1, 1], [-1, 1]]` of the internal loop `1 - K_II`. -/
def explicitBarrierLoopInv : CMat 2 :=
  CMat.mk fun i j =>
    ofRat (if i.val = 0 ∧ j.val = 0 then 1 / 2
      else if i.val = 0 ∧ j.val = 1 then 1 / 2
      else if i.val = 1 ∧ j.val = 0 then -1 / 2
      else 1 / 2)

/-- Exact real-part table of
`barrierOpenPortNet.effBoundaryOp` (`H_eff = -(1/2)[[1, 1], [-1, 1]]`). -/
def barrierEffReTable : ℕ → ℕ → ℚ :=
  cmatReTable barrierOpenPortNet.effBoundaryOp

private theorem forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P (Fin.succ 0)) :
    ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

private theorem ofRat_zero_b : ofRat 0 = 0 := by decide
private theorem ofRat_one_b : ofRat 1 = 1 := by decide

private theorem ofRat_neg_b (q : ℚ) : ofRat (-q) = -ofRat q :=
  eq_neg_of_add_eq_zero_left (by rw [← ofRat_add, neg_add_cancel, ofRat_zero_b])

private theorem re_ofRat_b (q : ℚ) : (ofRat q).re = q := by
  have h := re_ofRat_mul q 1
  have h1 : (1 : RatComplex).re = 1 := by decide
  rw [mul_one, h1, mul_one] at h
  exact h

private theorem neg_re_b (z : RatComplex) : (-z).re = -z.re :=
  eq_neg_of_add_eq_zero_left (by rw [← add_re, neg_add_cancel, zero_re])

private theorem expl_00 : explicitBarrierLoopInv 0 0 = ofRat (1 / 2) := rfl
private theorem expl_01 : explicitBarrierLoopInv 0 (Fin.succ 0) = ofRat (1 / 2) := rfl
private theorem expl_10 : explicitBarrierLoopInv (Fin.succ 0) 0 = -ofRat (1 / 2) := by
  rw [← ofRat_neg_b]; dsimp [explicitBarrierLoopInv]; congr 1; norm_num
private theorem expl_11 : explicitBarrierLoopInv (Fin.succ 0) (Fin.succ 0) = ofRat (1 / 2) := rfl

private theorem kii_00 : (1 - barrierOpenPortNet.K_II) 0 0 = 1 := by
  rw [CMat.sub_apply, show (1 : CMat 2) 0 0 = 1 by decide,
      show barrierOpenPortNet.K_II 0 0 = 0 by decide]; ring
private theorem kii_01 : (1 - barrierOpenPortNet.K_II) 0 (Fin.succ 0) = -1 := by
  rw [CMat.sub_apply, show (1 : CMat 2) 0 (Fin.succ 0) = 0 by decide,
      show barrierOpenPortNet.K_II 0 (Fin.succ 0) = 1 by decide]; ring
private theorem kii_10 : (1 - barrierOpenPortNet.K_II) (Fin.succ 0) 0 = 1 := by
  rw [CMat.sub_apply, show (1 : CMat 2) (Fin.succ 0) 0 = 0 by decide,
      show barrierOpenPortNet.K_II (Fin.succ 0) 0 = -1 by decide]; ring
private theorem kii_11 : (1 - barrierOpenPortNet.K_II) (Fin.succ 0) (Fin.succ 0) = 1 := by
  rw [CMat.sub_apply, show (1 : CMat 2) (Fin.succ 0) (Fin.succ 0) = 1 by decide,
      show barrierOpenPortNet.K_II (Fin.succ 0) (Fin.succ 0) = 0 by decide]; ring

private theorem kpp_eq (i j : Fin 2) : barrierOpenPortNet.K_pp i j = 0 := by
  revert i j; refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;> decide

private theorem kpi_eq (i j : Fin 2) :
    barrierOpenPortNet.K_pI i j = if i = j then 1 else 0 := by
  revert i j; refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;> decide

private theorem kip_eq (i j : Fin 2) :
    barrierOpenPortNet.K_Ip i j = if i = j then -1 else 0 := by
  revert i j; refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;> decide

theorem explicitBarrierLoopInv_eq_schurInv :
    schurInv (1 - barrierOpenPortNet.K_II) = explicitBarrierLoopInv := by
  have hII := (isStrictlyAccretive_subblocks_of_full isStrictlyAccretive_barrierOpenPortNet).1
  have hhalf : ofRat (1 / 2) + ofRat (1 / 2) = 1 := by
    rw [← ofRat_add]
    norm_num [ofRat_one_b]
  have hL : explicitBarrierLoopInv * (1 - barrierOpenPortNet.K_II) = 1 := by
    apply CMat.ext
    refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_
    · rw [CMat.mul_apply, finSum_succ_left, finSum_succ_left, finSum_zero_len,
          expl_00, expl_01, kii_00, kii_10, show (1 : CMat 2) 0 0 = 1 by decide]
      calc ofRat (1 / 2) * 1 + (ofRat (1 / 2) * 1 + 0)
          = ofRat (1 / 2) + ofRat (1 / 2) := by ring
        _ = 1 := hhalf
    · rw [CMat.mul_apply, finSum_succ_left, finSum_succ_left, finSum_zero_len,
          expl_00, expl_01, kii_01, kii_11, show (1 : CMat 2) 0 (Fin.succ 0) = 0 by decide]
      ring
    · rw [CMat.mul_apply, finSum_succ_left, finSum_succ_left, finSum_zero_len,
          expl_10, expl_11, kii_00, kii_10, show (1 : CMat 2) (Fin.succ 0) 0 = 0 by decide]
      ring
    · rw [CMat.mul_apply, finSum_succ_left, finSum_succ_left, finSum_zero_len,
          expl_10, expl_11, kii_01, kii_11,
          show (1 : CMat 2) (Fin.succ 0) (Fin.succ 0) = 1 by decide]
      calc -ofRat (1 / 2) * -1 + (ofRat (1 / 2) * 1 + 0)
          = ofRat (1 / 2) + ofRat (1 / 2) := by ring
        _ = 1 := hhalf
  exact (cmat_inv_unique hL (mul_schurInv hII)).symm

private theorem barrierEff_eq_neg_explicit :
    barrierOpenPortNet.effBoundaryOp = -explicitBarrierLoopInv := by
  unfold OpenPortNet.effBoundaryOp
  rw [explicitBarrierLoopInv_eq_schurInv]
  apply CMat.ext
  intro i j
  rw [CMat.add_apply, CMat.neg_apply, kpp_eq, zero_add]
  change finSum (fun k : Fin 2 => barrierOpenPortNet.K_pI i k *
      finSum (fun l : Fin 2 => explicitBarrierLoopInv k l * barrierOpenPortNet.K_Ip l j)) = _
  simp_rw [kpi_eq, kip_eq]
  have hinner : ∀ k : Fin 2,
      finSum (fun l : Fin 2 =>
        explicitBarrierLoopInv k l * (if l = j then (-1 : RatComplex) else 0)) =
        -explicitBarrierLoopInv k j := by
    intro k
    have h1 : (fun l : Fin 2 =>
        explicitBarrierLoopInv k l * (if l = j then (-1 : RatComplex) else 0)) =
        (fun l : Fin 2 => if l = j then -explicitBarrierLoopInv k l else 0) := by
      funext l; split <;> ring
    rw [h1, finSum_ite_eq]
  simp_rw [hinner]
  have houter : (fun k : Fin 2 =>
      (if i = k then (1 : RatComplex) else 0) * -explicitBarrierLoopInv k j) =
      (fun k : Fin 2 => if k = i then -explicitBarrierLoopInv k j else 0) := by
    funext k
    by_cases h : k = i
    · subst h; simp
    · have h' : i ≠ k := Ne.symm h; simp [h, h']
  rw [houter, finSum_ite_eq]

theorem barrierEffReTable_eval :
    barrierEffReTable 0 0 = -1 / 2 ∧
      barrierEffReTable 0 1 = -1 / 2 ∧
      barrierEffReTable 1 0 = 1 / 2 ∧
      barrierEffReTable 1 1 = -1 / 2 := by
  unfold barrierEffReTable cmatReTable
  rw [barrierEff_eq_neg_explicit]
  simp only [CMat.neg_apply, explicitBarrierLoopInv, neg_re_b, re_ofRat_b]
  norm_num

/-- The Schur-compressed boundary coupling has non-zero wedge determinant `det2x2 = 1 / 2 ≠ 0`. -/
theorem det2x2_barrierEffReTable : det2x2 barrierEffReTable = 1 / 2 := by
  obtain ⟨h00, h01, h10, h11⟩ := barrierEffReTable_eval
  unfold det2x2
  rw [h00, h01, h10, h11]
  norm_num

/-- Because `det2x2 barrierEffReTable = 1/2 ≠ 0`, `barrierOpenPortNet.effBoundaryOp` cannot factor
through *any* single-waist tree product `f(α) * g(β)`. -/
theorem barrierOpenPortNet_no_waist :
    ¬ ∃ (f g : (ℕ → ℚ) → ℚ), ∀ a b : ℕ → ℚ,
        biCycleForm 2 2 barrierEffReTable a b = f a * g b :=
  no_waist_of_det2_ne_zero (by rw [det2x2_barrierEffReTable]; norm_num)

/-! ### 2. Slot-Isolated Chiral Port Contraction (`barrierHolantFunctional`) -/

/-- Purely additive left-port signal `α(a, p) = (-(c_A * a + p), -p)` (blind to `PrimeVec`). -/
def additivePortSignal (c_A : ℚ) (ap : ℤ × ℚ) (i : ℕ) : ℚ :=
  if i = 0 then -(c_A * (ap.1 : ℚ) + ap.2) else -ap.2

/-- Purely multiplicative chiral right-port signal `β(Υ) = (1 + r, 1 - r)` where
`r = μ(Υ) / μ(Υ_ref)` (blind to `(ℤ × ℚ)`). -/
def multChiralPortSignal (μ : PrimeVec → ℚ) (Υ_ref : PrimeVec) (Υ : PrimeVec) (j : ℕ) : ℚ :=
  let r := μ Υ / μ Υ_ref
  if j = 0 then 1 + r else 1 - r

/-- **Non-Linear Schur–Holant Barrier-Breaking Functional (`barrierHolantFunctional`)**:
Evaluates the slot-isolated boundary inner product across `barrierOpenPortNet.effBoundaryOp`. -/
def barrierHolantFunctional (c_A : ℚ) (μ : PrimeVec → ℚ) (Υ_ref : PrimeVec)
    (g : DualRegisterGroup) : ℚ :=
  let α := additivePortSignal c_A g.1
  let β := multChiralPortSignal μ Υ_ref g.2
  (vecDot (ofRatVec α) (matVec barrierOpenPortNet.effBoundaryOp (ofRatVec β))).re

/-- Exact equivalence with the `K_{2,2}` bipartite cycle contraction `biCycleForm 2 2`. -/
theorem barrierHolantFunctional_eq_biCycleForm (c_A : ℚ) (μ : PrimeVec → ℚ) (Υ_ref : PrimeVec)
    (g : DualRegisterGroup) :
    barrierHolantFunctional c_A μ Υ_ref g =
      biCycleForm 2 2 barrierEffReTable
        (additivePortSignal c_A g.1) (multChiralPortSignal μ Υ_ref g.2) :=
  effBoundary_rat_bilinear_eq_biCycleForm barrierOpenPortNet _ _

/-- **Exact Closed-Form Contraction Identity**:
Through `K_{2,2}` ring distributivity across the `β₁ = 1` Schur loop, chiral cross terms cancel to
`c_A * (a : ℚ) + p * (1 - μ(Υ) / μ(Υ_ref))`. -/
theorem barrierHolantFunctional_closed_form (c_A : ℚ) (μ : PrimeVec → ℚ) (Υ_ref : PrimeVec)
    (g : DualRegisterGroup) :
    barrierHolantFunctional c_A μ Υ_ref g =
      c_A * (g.1.1 : ℚ) + g.1.2 * (1 - μ g.2 / μ Υ_ref) := by
  rw [barrierHolantFunctional_eq_biCycleForm, biCycleForm_two]
  obtain ⟨h00, h01, h10, h11⟩ := barrierEffReTable_eval
  unfold additivePortSignal multChiralPortSignal
  simp only [↓reduceIte, Nat.one_ne_zero]
  rw [h00, h01, h10, h11]
  ring

/-! ### 3. Four-Fold Strict Barrier-Breaking Verification & Coset Symmetry Breaking -/

/-- Every 2D difference-quotient `gaugeNullKernel` lifts to the exact zero element `0` inside
`DualRegisterGroup`. -/
theorem liftDualRegisterState_gaugeNullKernel_eq_zero {a b : ℕ → ℤ} {lo hi : ℕ}
    (ha : HasZeroWindowSum a lo hi) (hb : HasZeroWindowSum b lo hi) :
    liftDualRegisterState (gaugeNullKernel a b) lo hi = 0 := by
  unfold liftDualRegisterState
  dsimp only
  rw [gammaCharge_gaugeNullKernel, addSlot_gaugeNullKernel, mul_zero, mul_zero]
  refine Prod.ext rfl ?_
  ext p
  change scaledMultVec (gaugeNullKernel a b) lo hi p = (0 : PrimeVec) p
  rw [PrimeVec.zero_apply]
  by_cases hlo : lo ≤ hi
  · have hq := scaledMultVec_apply_eq_lcm_mul_primeExp (gaugeNullKernel a b) hlo p
    rw [primeExp_gaugeNullKernel_eq_zero ha hb p, mul_zero] at hq
    exact_mod_cast hq
  · unfold scaledMultVec
    have hsub : hi - lo = 0 := by omega
    rw [hsub, Finset.range_zero, Finset.sum_empty, PrimeVec.zero_apply]

/-- **[Verification 1 — Gauge Null-Kernel Immunity]**:
`barrierHolantFunctional` vanishes identically on every `gaugeNullKernel` state. -/
theorem barrierHolant_gaugeNullKernel_eq_zero (c_A : ℚ) (μ : PrimeVec → ℚ) (Υ_ref : PrimeVec)
    {a b : ℕ → ℤ} {lo hi : ℕ}
    (ha : HasZeroWindowSum a lo hi) (hb : HasZeroWindowSum b lo hi) :
    barrierHolantFunctional c_A μ Υ_ref
      (liftDualRegisterState (gaugeNullKernel a b) lo hi) = 0 := by
  rw [liftDualRegisterState_gaugeNullKernel_eq_zero ha hb, barrierHolantFunctional_closed_form]
  change c_A * ((0 : ℤ) : ℚ) + (0 : ℚ) * (1 - μ 0 / μ Υ_ref) = 0
  ring

/-- **[Verification 2 — Cross-True Cancellation & Complete Multiplicative-Slot Blindness]**:
For every `N ≥ 2` and any probe `μ` with `μ Υ_cross ≠ 0`:
1. `barrierHolantFunctional` vanishes on
`g_cross = liftDualRegisterState (crossTrueKernel N) N (2N)`
   via cross-slot distributive cancellation `p_cross * (1 - 1) = 0`;
2. `barrierHolantFunctional` vanishes identically on the entire multiplicative subgroup
   `inrMultSlot Υ = ((0, 0), Υ)` (matching the hypothesis of
   `mult_blind_rat_hom_collapses_all_candidates`). -/
theorem barrierHolant_crossTrue_and_multBlind (c_A : ℚ) (μ : PrimeVec → ℚ) {N : ℕ} (hN : 2 ≤ N)
    (hμ_cross : μ (liftDualRegisterState (crossTrueKernel N) N (2 * N)).2 ≠ 0) :
    let gCross := liftDualRegisterState (crossTrueKernel N) N (2 * N)
    barrierHolantFunctional c_A μ gCross.2 gCross = 0 ∧
      (∀ Υ : PrimeVec, barrierHolantFunctional c_A μ gCross.2 (inrMultSlot Υ) = 0) := by
  dsimp only
  set gCross := liftDualRegisterState (crossTrueKernel N) N (2 * N)
  have hA0 : gCross.1.1 = 0 := (liftDualRegisterState_crossTrueKernel_spec hN).1
  refine ⟨?_, ?_⟩
  · rw [barrierHolantFunctional_closed_form, hA0, div_self hμ_cross]
    ring
  · intro Υ
    rw [barrierHolantFunctional_closed_form]
    unfold inrMultSlot
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    ring

/-- Evaluation on rational candidate elements
`candidateGroupElem u v = ((v, u), 0)` when `μ 0 = 0`. -/
theorem barrierHolant_candidate_eval (c_A : ℚ) {μ : PrimeVec → ℚ} (hμ0 : μ 0 = 0)
    (Υ_ref : PrimeVec) (u : ℚ) (v : ℤ) :
    barrierHolantFunctional c_A μ Υ_ref (candidateGroupElem u v) = c_A * (v : ℚ) + u := by
  rw [barrierHolantFunctional_closed_form]
  unfold candidateGroupElem
  dsimp only
  rw [hμ0, zero_div]
  ring

/-- **[Verification 3 — Strict Separation of Rational Candidates]**:
Directly refuting the homomorphism collapse of `mult_blind_rat_hom_collapses_all_candidates`,
`barrierHolantFunctional` strictly separates
`candidateGroupElem u₁ v` from `candidateGroupElem u₂ v`
for all `u₁ ≠ u₂`! -/
theorem barrierHolant_separates_candidates (c_A : ℚ) {μ : PrimeVec → ℚ} (hμ0 : μ 0 = 0)
    (Υ_ref : PrimeVec) (v : ℤ) {u₁ u₂ : ℚ} (hu : u₁ ≠ u₂) :
    barrierHolantFunctional c_A μ Υ_ref (candidateGroupElem u₁ v) ≠
      barrierHolantFunctional c_A μ Υ_ref (candidateGroupElem u₂ v) := by
  rw [barrierHolant_candidate_eval c_A hμ0, barrierHolant_candidate_eval c_A hμ0]
  intro heq
  apply hu
  linarith

/-- Targeted candidate tuning: for `v ≠ 0`, setting `c_A = -u₀ / v` isolates `u = u₀` as the
*unique* rational numerator annihilated by `barrierHolantFunctional`. -/
theorem barrierHolant_unique_candidate_zero {μ : PrimeVec → ℚ} (hμ0 : μ 0 = 0)
    (Υ_ref : PrimeVec) (u₀ u : ℚ) {v : ℤ} (hv : v ≠ 0) :
    barrierHolantFunctional (-u₀ / (v : ℚ)) μ Υ_ref (candidateGroupElem u v) = 0 ↔ u = u₀ := by
  rw [barrierHolant_candidate_eval _ hμ0]
  have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
  have hcancel : (-u₀ / (v : ℚ)) * (v : ℚ) = -u₀ := div_mul_cancel₀ (-u₀) hvq
  rw [hcancel]
  constructor <;> intro h <;> linarith

/-- **[Verification 4 — Non-Zero Mixed Second Difference (`= -p_cross < 0`)]**:
Evaluates the cross-slot mixed second difference at `(x_cross, Υ_cross)` to `-p_cross ≠ 0`. -/
theorem barrierHolant_mixed_diff_ne_zero (c_A : ℚ) {μ : PrimeVec → ℚ} (hμ0 : μ 0 = 0)
    {N : ℕ} (hN : 2 ≤ N)
    (hμ_cross : μ (liftDualRegisterState (crossTrueKernel N) N (2 * N)).2 ≠ 0) :
    let gCross := liftDualRegisterState (crossTrueKernel N) N (2 * N)
    let N_op := barrierHolantFunctional c_A μ gCross.2
    N_op (gCross.1, gCross.2) - N_op (gCross.1, 0) -
        N_op ((0, 0), gCross.2) + N_op ((0, 0), 0) = -gCross.1.2 ∧
      N_op (gCross.1, gCross.2) - N_op (gCross.1, 0) -
        N_op ((0, 0), gCross.2) + N_op ((0, 0), 0) ≠ 0 := by
  dsimp only
  set gCross := liftDualRegisterState (crossTrueKernel N) N (2 * N)
  obtain ⟨hA0, _, hP_ne⟩ := liftDualRegisterState_crossTrueKernel_spec hN
  have h11 : barrierHolantFunctional c_A μ gCross.2 (gCross.1, gCross.2) = 0 := by
    rw [Prod.mk.eta]
    exact (barrierHolant_crossTrue_and_multBlind c_A μ hN hμ_cross).1
  have h10 : barrierHolantFunctional c_A μ gCross.2 (gCross.1, 0) = gCross.1.2 := by
    rw [barrierHolantFunctional_closed_form]
    dsimp only
    rw [hA0, hμ0, zero_div]
    ring
  have h01 : barrierHolantFunctional c_A μ gCross.2 ((0, 0), gCross.2) = 0 :=
    (barrierHolant_crossTrue_and_multBlind c_A μ hN hμ_cross).2 gCross.2
  have h00 : barrierHolantFunctional c_A μ gCross.2 ((0, 0), 0) = 0 :=
    (barrierHolant_crossTrue_and_multBlind c_A μ hN hμ_cross).2 0
  have heq : barrierHolantFunctional c_A μ gCross.2 (gCross.1, gCross.2) -
      barrierHolantFunctional c_A μ gCross.2 (gCross.1, 0) -
      barrierHolantFunctional c_A μ gCross.2 ((0, 0), gCross.2) +
      barrierHolantFunctional c_A μ gCross.2 ((0, 0), 0) = -gCross.1.2 := by
    rw [h11, h10, h01, h00]
    ring
  exact ⟨heq, by rw [heq]; exact neg_ne_zero.mpr hP_ne⟩

/-- **[Ultimate Non-Separability Theorem]**:
No decomposition `Φ_add(g.1) + Φ_mult(g.2)`—*not even for arbitrary non-homomorphic maps*
`Φ_add : (ℤ × ℚ) → ℚ` and `Φ_mult : PrimeVec → ℚ`—can represent `barrierHolantFunctional`! -/
theorem barrierHolant_no_additive_multiplicative_split (c_A : ℚ) {μ : PrimeVec → ℚ}
    (hμ0 : μ 0 = 0) {N : ℕ} (hN : 2 ≤ N)
    (hμ_cross : μ (liftDualRegisterState (crossTrueKernel N) N (2 * N)).2 ≠ 0) :
    let gCross := liftDualRegisterState (crossTrueKernel N) N (2 * N)
    ¬ ∃ (Φ_add : (ℤ × ℚ) → ℚ) (Φ_mult : PrimeVec → ℚ),
        ∀ g : DualRegisterGroup,
          barrierHolantFunctional c_A μ gCross.2 g = Φ_add g.1 + Φ_mult g.2 := by
  dsimp only
  set gCross := liftDualRegisterState (crossTrueKernel N) N (2 * N)
  have hne := (barrierHolant_mixed_diff_ne_zero c_A hμ0 hN hμ_cross).2
  rintro ⟨Φ_add, Φ_mult, hsplit⟩
  rw [hsplit (gCross.1, gCross.2), hsplit (gCross.1, 0),
      hsplit ((0, 0), gCross.2), hsplit ((0, 0), 0)] at hne
  apply hne
  ring

/-- **[Ultimate Coset-Invariance Breaking Theorem (`k = ±1` Curvature)]**:
For any additive probe `μ : PrimeVec →+ ℚ` with `μ gCross.2 ≠ 0`, the second coset difference
along `g_cand + k • g_cross` (`k = 1, 0, -1`) equals `-2 * p_cross < 0` unconditionally; hence
if `N_op (candidateGroupElem u v) = 0`, the coset `g_cand + k • g_cross` *cannot* stay in the
zero set of `N_op` (directly breaking `no_homomorphism_separates_candidate_from_cross`)! -/
theorem barrierHolant_breaks_coset_invariance (c_A : ℚ) (μ : PrimeVec →+ ℚ)
    {N : ℕ} (hN : 2 ≤ N)
    (hμ_cross : μ (liftDualRegisterState (crossTrueKernel N) N (2 * N)).2 ≠ 0)
    (u : ℚ) (v : ℤ) :
    let gCross := liftDualRegisterState (crossTrueKernel N) N (2 * N)
    let N_op := barrierHolantFunctional c_A μ gCross.2
    let cosetAt := fun k : ℤ => (((v, u + (k : ℚ) * gCross.1.2), k • gCross.2))
    (N_op (cosetAt 1) - 2 * N_op (candidateGroupElem u v) + N_op (cosetAt (-1)) =
        -2 * gCross.1.2) ∧
      (N_op (candidateGroupElem u v) = 0 → ¬ ∀ k : ℤ, N_op (cosetAt k) = 0) := by
  dsimp only
  set gCross := liftDualRegisterState (crossTrueKernel N) N (2 * N)
  have hP_ne : gCross.1.2 ≠ 0 := (liftDualRegisterState_crossTrueKernel_spec hN).2.2
  have hcoset : ∀ k : ℤ,
      barrierHolantFunctional c_A μ gCross.2 (((v, u + (k : ℚ) * gCross.1.2), k • gCross.2)) =
        c_A * (v : ℚ) + (u + (k : ℚ) * gCross.1.2) * (1 - (k : ℚ)) := by
    intro k
    rw [barrierHolantFunctional_closed_form]
    dsimp only
    rw [map_zsmul μ k gCross.2, zsmul_eq_mul, mul_div_cancel_right₀ (k : ℚ) hμ_cross]
  have hcurv :
      barrierHolantFunctional c_A μ gCross.2
          (((v, u + ((1 : ℤ) : ℚ) * gCross.1.2), (1 : ℤ) • gCross.2)) -
        2 * barrierHolantFunctional c_A μ gCross.2 (candidateGroupElem u v) +
        barrierHolantFunctional c_A μ gCross.2
          (((v, u + ((-1 : ℤ) : ℚ) * gCross.1.2), (-1 : ℤ) • gCross.2)) =
        -2 * gCross.1.2 := by
    rw [hcoset 1, hcoset (-1), barrierHolant_candidate_eval c_A μ.map_zero]
    push_cast
    ring
  refine ⟨hcurv, ?_⟩
  intro hCand hall
  rw [hall 1, hall (-1), hCand] at hcurv
  have h0 : (0 : ℚ) = -2 * gCross.1.2 := by linarith
  exact hP_ne (by linarith)

/-! ### 4. Zero-Hypothesis End-to-End Certificate at `N = 2` (`fourth_barrier_broken_N2`) -/

/-- Canonical linear `p = 2` coordinate homomorphism `Υ ↦ (Υ Primes.p2 : ℚ)`. -/
def prime2Hom : PrimeVec →+ ℚ where
  toFun Υ := (Υ Primes.p2 : ℚ)
  map_zero' := by simp
  map_add' x y := by
    rw [PrimeVec.add_apply]
    push_cast
    rfl

private theorem cutFlux_two_sub_two (W₁ W₂ : Kernel2D) (lo hi n : ℕ) :
    cutFlux (fun x w => 2 * ((1 : ℤ) * W₁ x w - W₂ x w)) lo hi n =
      2 * cutFlux W₁ lo hi n - 2 * cutFlux W₂ lo hi n := by
  unfold cutFlux
  split
  · have hinner : ∀ w, lo ≤ w → w < n →
        intervalSum
          (fun x => (-2 * ((2 * ((1 : ℤ) * W₁ x w - W₂ x w) : ℤ) : ℚ)) / (((x - w : ℕ) : ℚ)))
          n (hi + 1) =
        2 * intervalSum (fun x => (-2 * (W₁ x w : ℚ)) / (((x - w : ℕ) : ℚ))) n (hi + 1) -
          2 * intervalSum (fun x => (-2 * (W₂ x w : ℚ)) / (((x - w : ℕ) : ℚ))) n (hi + 1) := by
      intro w _ _
      rw [← intervalSum_mul_const, ← intervalSum_mul_const, ← intervalSum_sub_eq]
      apply intervalSum_congr_local
      intro x _ _
      push_cast
      ring
    rw [intervalSum_congr_local hinner, intervalSum_sub_eq,
        intervalSum_mul_const, intervalSum_mul_const]
  · ring

theorem cutFlux_crossTrueKernel_two :
    cutFlux (crossTrueKernel 2) 2 4 3 = -2 ∧
      cutFlux (crossTrueKernel 2) 2 4 4 = 2 := by
  have hker : crossTrueKernel 2 =
      fun x w => 2 * ((1 : ℤ) * stepStateW 2 x w - commStateWPlus 2 x w) := by
    funext x w
    exact crossTrueKernel_two_mul_eq 1 x w
  have hc2 : Nat.choose 2 2 = 1 := by decide
  constructor
  · rw [hker, cutFlux_two_sub_two]
    have hs3 := cutFlux_stepStateW_N_add_one (N := 2) (by decide)
    have hp3 := cutFlux_commStateWPlus_twoN_sub_one (N := 2) (by decide)
    change cutFlux (stepStateW 2) 2 4 3 = _ at hs3
    change cutFlux (commStateWPlus 2) 2 4 3 = _ at hp3
    rw [hc2] at hs3
    rw [hs3, hp3]
    norm_num
  · rw [hker, cutFlux_two_sub_two,
        cutFlux_stepStateW_twoN (N := 2) (by decide),
        cutFlux_commStateWPlus_twoN (N := 2) (by decide), hc2]
    norm_num

theorem primeExp_crossTrueKernel_two_p2 :
    primeExp (crossTrueKernel 2) 2 4 Primes.p2 = 4 := by
  obtain ⟨hc3, hc4⟩ := cutFlux_crossTrueKernel_two
  unfold primeExp
  rw [intervalSum_succ_left (a := 3) (b := 5) (by decide),
      intervalSum_succ_left (a := 4) (b := 5) (by decide),
      intervalSum_self]
  have hv3 : ofPosNat 3 Primes.p2 = 0 := by
    have h3 : (3 : ℕ) = Primes.p3.val := rfl
    rw [h3, ofPosNat_prime Primes.p3, PrimeVec.single_apply]
    have hne : Primes.p2 ≠ Primes.p3 := by decide
    simp [hne]
  have hv4 : ofPosNat 4 Primes.p2 = 2 := by
    have h4 : (4 : ℕ) = Primes.p2.val ^ 2 := rfl
    rw [h4, ofPosNat_prime_pow Primes.p2 2,
        show ((2 : ℕ) : ℤ) = (1 : ℤ) + 1 by rfl,
        add_zsmul, one_zsmul, PrimeVec.add_apply, PrimeVec.single_eq_same]
    norm_num
  rw [hv3, hv4, hc3, hc4]
  norm_num

/-- Unconditional integer exponent evaluation `Υ_cross(p = 2) = 8 ≠ 0` at `N = 2`. -/
theorem scaledMultVec_crossTrueKernel_two_p2 :
    scaledMultVec (crossTrueKernel 2) 2 4 Primes.p2 = 8 := by
  have hq :=
    scaledMultVec_apply_eq_lcm_mul_primeExp
      (crossTrueKernel 2) (by decide : 2 ≤ 4) Primes.p2
  have hlcm : lcmUpto (4 - 2) = 2 := by decide
  rw [hlcm, primeExp_crossTrueKernel_two_p2] at hq
  have h8 :
      ((scaledMultVec (crossTrueKernel 2) 2 4 Primes.p2 : ℤ) : ℚ) =
        ((8 : ℤ) : ℚ) := by
    rw [hq]
    norm_num
  exact_mod_cast h8

/-- Concrete zero-hypothesis barrier-breaking functional
instantiated at `N = 2` with `prime2Hom`. -/
def concreteBarrierN2 (c_A : ℚ) : DualRegisterGroup → ℚ :=
  barrierHolantFunctional c_A prime2Hom (liftDualRegisterState (crossTrueKernel 2) 2 4).2

/-- **Unconditional Master Barrier-Breaking Certificate (`fourth_barrier_broken_N2`)**:
With **zero external hypotheses**, `concreteBarrierN2 c_A`:
1. Vanishes identically on all `gaugeNullKernel` states on `[2, 4]`;
2. Vanishes on `g_cross(2)` and on the entire multiplicative subgroup `inrMultSlot`;
3. Strictly separates all distinct rational candidates `u₁ ≠ u₂`;
4. Has non-zero mixed second difference and admits *no* (even non-linear) `Φ_add + Φ_mult` split;
5. Breaks coset-lattice invariance `g_cand + k • g_cross` whenever `N_op g_cand = 0`. -/
theorem fourth_barrier_broken_N2 (c_A : ℚ) :
    let gCross := liftDualRegisterState (crossTrueKernel 2) 2 4
    let N_op := concreteBarrierN2 c_A
    (∀ a b : ℕ → ℤ, HasZeroWindowSum a 2 4 → HasZeroWindowSum b 2 4 →
      N_op (liftDualRegisterState (gaugeNullKernel a b) 2 4) = 0) ∧
    (N_op gCross = 0 ∧ ∀ Υ : PrimeVec, N_op (inrMultSlot Υ) = 0) ∧
    (∀ (v : ℤ) {u₁ u₂ : ℚ}, u₁ ≠ u₂ →
      N_op (candidateGroupElem u₁ v) ≠ N_op (candidateGroupElem u₂ v)) ∧
    (¬ ∃ (Φ_add : (ℤ × ℚ) → ℚ) (Φ_mult : PrimeVec → ℚ),
      ∀ g : DualRegisterGroup, N_op g = Φ_add g.1 + Φ_mult g.2) ∧
    (∀ (u : ℚ) (v : ℤ), N_op (candidateGroupElem u v) = 0 →
      ¬ ∀ k : ℤ, N_op (((v, u + (k : ℚ) * gCross.1.2), k • gCross.2)) = 0) := by
  have hN2 : 2 ≤ 2 := le_refl 2
  have hμ_ne : prime2Hom (liftDualRegisterState (crossTrueKernel 2) 2 4).2 ≠ 0 := by
    change (scaledMultVec (crossTrueKernel 2) 2 4 Primes.p2 : ℚ) ≠ 0
    rw [scaledMultVec_crossTrueKernel_two_p2]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    exact barrierHolant_gaugeNullKernel_eq_zero c_A prime2Hom _ ha hb
  · exact barrierHolant_crossTrue_and_multBlind c_A prime2Hom hN2 hμ_ne
  · intro v u₁ u₂ hu
    exact barrierHolant_separates_candidates c_A prime2Hom.map_zero _ v hu
  · exact barrierHolant_no_additive_multiplicative_split c_A prime2Hom.map_zero hN2 hμ_ne
  · intro u v hCand
    exact (barrierHolant_breaks_coset_invariance c_A prime2Hom hN2 hμ_ne u v).2 hCand

end Holant

end ConstructiveContinuum
