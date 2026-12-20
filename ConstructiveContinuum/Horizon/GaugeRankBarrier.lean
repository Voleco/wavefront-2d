/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Horizon.DualRegisterMachine
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Gauge Null-Kernels, Image-Rank Factorization, and Four-Zone Carry Freezing (`GaugeRankBarrier`)

File path: `ConstructiveContinuum/Horizon/GaugeRankBarrier.lean`

This module formalizes the first two arithmetic barriers (No-Go Theorems I & II) strictly within
computable integer and rational arithmetic (zero `Real`, zero `noncomputable`):

1. **2D Difference-Quotient Gauge Null-Kernel (`gaugeNullKernel`)**:
   Constructs `W_gauge(x, w) = (x - w)(a_x b_w - a_w b_x)` and proves that for *any* zero-sum
   window vectors `a, b`, every dual-register observable (`diagCharge`, `totalMass`, `gammaCharge`,
   `addSlot`, every `cutFlux n`, `cayleyShiftS`, and every `primeExp p`) vanishes identically.
2. **Explicit `C(hi - lo, 2)` Independent Gauge Basis & `π(hi) + 2` Image Bottleneck**:
   Constructs dipole gauge kernels `gaugeBasisElem lo i j` (`lo < i < j ≤ hi`) that diagonalize
   on the strict upper triangle, proving exact `ℚ`-linear independence of a quadratic-dimension
   null family while all dual-register observables factor strictly through `ℚ × ℚ × (Fin m → ℚ)`.
3. **Four-Zone Intrinsic Clifford Torus & Zone-II Carry Freezing**:
   Defines the intrinsic odd modular order `2⌊B/p⌋ + 1` of `𝒯_nat(B) = ∏_{p ≤ B} ℤ_{2⌊B/p⌋+1}`,
   proving that every prime in Zone II (`p ≤ B < 2p`) is locked to the minimal spin ring `ℤ_3`
   with identically frozen carry transitions `Δ⌊B/p⌋ = 0` for `B + 1 < 2p`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Horizon

open Valuation

/-! ### 1. 2D Difference-Quotient Gauge Null-Kernel (`gaugeNullKernel`) -/

private theorem intIntervalSum_add_adjacent {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (f : ℕ → ℤ) :
    intIntervalSum f a b + intIntervalSum f b c = intIntervalSum f a c := by
  have hq :
      ((intIntervalSum f a b + intIntervalSum f b c : ℤ) : ℚ) =
        ((intIntervalSum f a c : ℤ) : ℚ) := by
    rw [Int.cast_add, cast_intIntervalSum, cast_intIntervalSum, cast_intIntervalSum]
    exact intervalSum_add_adjacent hab hbc (fun k => (f k : ℚ))
  exact_mod_cast hq

/-- Zero-sum predicate for a 1D integer vector `a` over `[lo, hi]`. -/
def HasZeroWindowSum (a : ℕ → ℤ) (lo hi : ℕ) : Prop :=
  intIntervalSum a lo (hi + 1) = 0

/-- **2D Difference-Quotient Gauge Null-Kernel**:
`W_gauge(x, w) = (x - w) * (a(x) b(w) - a(w) b(x))`. -/
def gaugeNullKernel (a b : ℕ → ℤ) : Kernel2D :=
  fun x w => ((x : ℤ) - (w : ℤ)) * (a x * b w - a w * b x)

theorem isSymmetric_gaugeNullKernel (a b : ℕ → ℤ) :
    IsSymmetric (gaugeNullKernel a b) := by
  intro x w
  unfold gaugeNullKernel
  ring

theorem supportedOn_gaugeNullKernel {a b : ℕ → ℤ} {lo hi : ℕ}
    (ha : ∀ u, (u < lo ∨ hi < u) → a u = 0)
    (hb : ∀ u, (u < lo ∨ hi < u) → b u = 0) :
    SupportedOn (gaugeNullKernel a b) lo hi := by
  intro x w hout
  unfold gaugeNullKernel
  rcases hout with hxlo | hxhi | hwlo | hwhi
  · rw [ha x (Or.inl hxlo), hb x (Or.inl hxlo)]; ring
  · rw [ha x (Or.inr hxhi), hb x (Or.inr hxhi)]; ring
  · rw [ha w (Or.inl hwlo), hb w (Or.inl hwlo)]; ring
  · rw [ha w (Or.inr hwhi), hb w (Or.inr hwhi)]; ring

@[simp]
theorem diagCharge_gaugeNullKernel (a b : ℕ → ℤ) (x : ℕ) :
    diagCharge (gaugeNullKernel a b) x = 0 := by
  unfold diagCharge gaugeNullKernel
  ring

@[simp]
theorem gammaCharge_gaugeNullKernel (a b : ℕ → ℤ) (lo hi : ℕ) :
    gammaCharge (gaugeNullKernel a b) lo hi = 0 := by
  unfold gammaCharge
  apply intIntervalSum_eq_zero
  intro x _ _
  exact diagCharge_gaugeNullKernel a b x

@[simp]
theorem addSlot_gaugeNullKernel (a b : ℕ → ℤ) (lo hi : ℕ) :
    addSlot (gaugeNullKernel a b) lo hi = 0 := by
  unfold addSlot
  apply intervalSum_eq_zero
  intro x _ _
  rw [diagCharge_gaugeNullKernel]
  simp

/-- **Exact Cut-Flux Annihilation of `gaugeNullKernel`**:
Whenever `a` and `b` have zero sum on `[lo, hi]`, `cutFlux (gaugeNullKernel a b) lo hi n = 0`
at *every* cut `n : ℕ`. -/
theorem cutFlux_gaugeNullKernel_eq_zero {a b : ℕ → ℤ} {lo hi : ℕ}
    (ha : HasZeroWindowSum a lo hi) (hb : HasZeroWindowSum b lo hi) (n : ℕ) :
    cutFlux (gaugeNullKernel a b) lo hi n = 0 := by
  by_cases hcond : lo < n ∧ n ≤ hi
  · unfold cutFlux
    simp only [hcond, and_self, ↓reduceIte]
    let A₁ := intervalSum (fun u => (a u : ℚ)) lo n
    let A₂ := intervalSum (fun u => (a u : ℚ)) n (hi + 1)
    let B₁ := intervalSum (fun u => (b u : ℚ)) lo n
    let B₂ := intervalSum (fun u => (b u : ℚ)) n (hi + 1)
    have hA_sum : A₁ + A₂ = 0 := by
      dsimp [A₁, A₂]
      rw [intervalSum_add_adjacent (by omega : lo ≤ n) (by omega : n ≤ hi + 1),
          ← cast_intIntervalSum, ha, Int.cast_zero]
    have hB_sum : B₁ + B₂ = 0 := by
      dsimp [B₁, B₂]
      rw [intervalSum_add_adjacent (by omega : lo ≤ n) (by omega : n ≤ hi + 1),
          ← cast_intIntervalSum, hb, Int.cast_zero]
    have hinner : ∀ w, lo ≤ w → w < n →
        intervalSum
            (fun x =>
              (-2 * (gaugeNullKernel a b x w : ℚ)) / (((x - w : ℕ) : ℚ)))
            n (hi + 1) =
          (-2 * A₂) * (b w : ℚ) + (2 * B₂) * (a w : ℚ) := by
      intro w _ hwn
      have hterm :
          intervalSum
              (fun x =>
                (-2 * (gaugeNullKernel a b x w : ℚ)) / (((x - w : ℕ) : ℚ)))
              n (hi + 1) =
            intervalSum
              (fun x => (-2 * (b w : ℚ)) * (a x : ℚ) + (2 * (a w : ℚ)) * (b x : ℚ))
              n (hi + 1) := by
        apply intervalSum_congr_local
        intro x hxn _
        have hwx : w < x := lt_of_lt_of_le hwn hxn
        have hcast_sub : (((x - w : ℕ) : ℚ)) = (x : ℚ) - (w : ℚ) := by
          have hadd : (w : ℚ) + (((x - w : ℕ) : ℚ)) = (x : ℚ) := by
            exact_mod_cast Nat.add_sub_of_le (le_of_lt hwx)
          linarith
        have hsub0 : (x : ℚ) - (w : ℚ) ≠ 0 := by
          rw [← hcast_sub]
          exact Nat.cast_ne_zero.mpr (by omega)
        unfold gaugeNullKernel
        rw [hcast_sub]
        push_cast
        field_simp [hsub0]
        ring
      rw [hterm, intervalSum_add_distrib,
          intervalSum_mul_const, intervalSum_mul_const]
      dsimp [A₂, B₂]
      ring
    have houter :
        intervalSum
            (fun w =>
              intervalSum
                (fun x =>
                  (-2 * (gaugeNullKernel a b x w : ℚ)) / (((x - w : ℕ) : ℚ)))
                n (hi + 1))
            lo n =
          (-2 * A₂) * B₁ + (2 * B₂) * A₁ := by
      rw [intervalSum_congr_local hinner,
          intervalSum_add_distrib, intervalSum_mul_const, intervalSum_mul_const]
    rw [houter]
    have hA2 : A₂ = -A₁ := by linarith [hA_sum]
    have hB2 : B₂ = -B₁ := by linarith [hB_sum]
    rw [hA2, hB2]
    ring
  · unfold cutFlux
    simp [hcond]

/-- Complete dual-register invisibility of `gaugeNullKernel`: `totalMass`, `cayleyTailF`,
`cayleyShiftS`, and `primeExp` all vanish identically. -/
theorem totalMass_gaugeNullKernel_eq_zero {a b : ℕ → ℤ} {lo hi : ℕ}
    (ha : HasZeroWindowSum a lo hi) (hb : HasZeroWindowSum b lo hi) :
    totalMass (gaugeNullKernel a b) lo hi = 0 := by
  by_cases hlo : lo ≤ hi
  · have hsum := sum_cutFlux_eq_gammaCharge_sub_totalMass
      (isSymmetric_gaugeNullKernel a b) hlo
    have hcut0 : intervalSum (cutFlux (gaugeNullKernel a b) lo hi) (lo + 1) (hi + 1) = 0 := by
      apply intervalSum_eq_zero
      intro n _ _
      exact cutFlux_gaugeNullKernel_eq_zero ha hb n
    rw [hcut0, gammaCharge_gaugeNullKernel, Int.cast_zero, zero_sub] at hsum
    have hq : ((totalMass (gaugeNullKernel a b) lo hi : ℤ) : ℚ) = 0 := by linarith [hsum]
    exact_mod_cast hq
  · unfold totalMass
    exact intIntervalSum_eq_zero_of_le (by omega) _

theorem cayleyShiftS_gaugeNullKernel_eq_zero {a b : ℕ → ℤ} {lo hi : ℕ}
    (ha : HasZeroWindowSum a lo hi) (hb : HasZeroWindowSum b lo hi) (m : ℕ) :
    cayleyShiftS (gaugeNullKernel a b) lo hi m = 0 := by
  unfold cayleyShiftS
  apply intervalSum_eq_zero
  intro n _ _
  rw [cutFlux_gaugeNullKernel_eq_zero ha hb n, diagCharge_gaugeNullKernel]
  simp

theorem primeExp_gaugeNullKernel_eq_zero {a b : ℕ → ℤ} {lo hi : ℕ}
    (ha : HasZeroWindowSum a lo hi) (hb : HasZeroWindowSum b lo hi) (p : Primes) :
    primeExp (gaugeNullKernel a b) lo hi p = 0 := by
  unfold primeExp
  apply intervalSum_eq_zero
  intro n _ _
  rw [cutFlux_gaugeNullKernel_eq_zero ha hb n, mul_zero]

/-! ### 2. Explicit `C(hi - lo, 2)` Gauge Basis & `π(hi) + 2` Image-Rank Bottleneck -/

private theorem intIntervalSum_ite_eq {lo hi u : ℕ} (hu1 : lo ≤ u) (hu2 : u ≤ hi) :
    intIntervalSum (fun x => if x = u then (1 : ℤ) else 0) lo (hi + 1) = 1 := by
  rw [← intIntervalSum_add_adjacent hu1 (by omega : u ≤ hi + 1),
      intIntervalSum_succ_left (by omega : u < hi + 1)]
  have hleft : intIntervalSum (fun x => if x = u then (1 : ℤ) else 0) lo u = 0 := by
    apply intIntervalSum_eq_zero
    intro x _ hx
    have hne : x ≠ u := by omega
    simp [hne]
  have hright : intIntervalSum (fun x => if x = u then (1 : ℤ) else 0) (u + 1) (hi + 1) = 0 := by
    apply intIntervalSum_eq_zero
    intro x hx _
    have hne : x ≠ u := by omega
    simp [hne]
  rw [hleft, hright]
  simp

private theorem intervalSum_ite_single {a b u : ℕ} (hu1 : a ≤ u) (hu2 : u < b) (f : ℕ → ℚ) :
    intervalSum (fun x => if x = u then f x else 0) a b = f u := by
  rw [← intervalSum_add_adjacent hu1 (le_of_lt hu2),
      intervalSum_succ_left hu2]
  have hleft : intervalSum (fun x => if x = u then f x else 0) a u = 0 := by
    apply intervalSum_eq_zero
    intro x _ hx
    have hne : x ≠ u := by omega
    simp [hne]
  have hright : intervalSum (fun x => if x = u then f x else 0) (u + 1) b = 0 := by
    apply intervalSum_eq_zero
    intro x hx _
    have hne : x ≠ u := by omega
    simp [hne]
  rw [hleft, hright]
  simp

/-- Elementary zero-sum dipole vector `+e_{u₀} - e_{u₁}`. -/
def dipoleVec (u₀ u₁ x : ℕ) : ℤ :=
  (if x = u₀ then 1 else 0) - (if x = u₁ then 1 else 0)

theorem hasZeroWindowSum_dipoleVec {lo hi u₀ u₁ : ℕ}
    (hu₀1 : lo ≤ u₀) (hu₀2 : u₀ ≤ hi) (hu₁1 : lo ≤ u₁) (hu₁2 : u₁ ≤ hi) :
    HasZeroWindowSum (dipoleVec u₀ u₁) lo hi := by
  unfold HasZeroWindowSum dipoleVec
  rw [intIntervalSum_sub_eq,
      intIntervalSum_ite_eq hu₀1 hu₀2,
      intIntervalSum_ite_eq hu₁1 hu₁2,
      sub_self]

/-- Canonical gauge basis kernel `G_{i, j} = gaugeNullKernel (dipoleVec lo i) (dipoleVec lo j)`
indexed by strict pairs `lo < i < j ≤ hi`. -/
def gaugeBasisElem (lo i j : ℕ) : Kernel2D :=
  gaugeNullKernel (dipoleVec lo i) (dipoleVec lo j)

theorem gaugeBasisElem_all_observables_zero {lo hi i j : ℕ}
    (hi1 : lo < i) (hij : i < j) (hj2 : j ≤ hi) :
    gammaCharge (gaugeBasisElem lo i j) lo hi = 0 ∧
      addSlot (gaugeBasisElem lo i j) lo hi = 0 ∧
      (∀ n : ℕ, cutFlux (gaugeBasisElem lo i j) lo hi n = 0) ∧
      (∀ p : Primes, primeExp (gaugeBasisElem lo i j) lo hi p = 0) := by
  have hz1 : HasZeroWindowSum (dipoleVec lo i) lo hi :=
    hasZeroWindowSum_dipoleVec (Nat.le_refl lo) (by omega) (by omega) (by omega)
  have hz2 : HasZeroWindowSum (dipoleVec lo j) lo hi :=
    hasZeroWindowSum_dipoleVec (Nat.le_refl lo) (by omega) (by omega) hj2
  exact ⟨gammaCharge_gaugeNullKernel _ _ lo hi,
         addSlot_gaugeNullKernel _ _ lo hi,
         cutFlux_gaugeNullKernel_eq_zero hz1 hz2,
         primeExp_gaugeNullKernel_eq_zero hz1 hz2⟩

/-- **Exact Upper-Triangular Diagonalization of `gaugeBasisElem`**:
For `lo < i < j` and `lo < w < x`, `G_{i, j}(x, w) = -(j - i)` if `(x, w) = (j, i)` and `0`
otherwise. -/
theorem gaugeBasisElem_eval_upper {lo i j x w : ℕ}
    (hi1 : lo < i) (hij : i < j) (hw1 : lo < w) (hwx : w < x) :
    gaugeBasisElem lo i j x w =
      if x = j ∧ w = i then -(((j : ℤ) - (i : ℤ))) else 0 := by
  unfold gaugeBasisElem gaugeNullKernel dipoleVec
  have hx_ne : x ≠ lo := by omega
  have hw_ne : w ≠ lo := by omega
  simp only [hx_ne, hw_ne, ↓reduceIte, zero_sub]
  by_cases hmatch : x = j ∧ w = i
  · obtain ⟨rfl, rfl⟩ := hmatch
    have hxw : x ≠ w := by omega
    have hwx' : w ≠ x := by omega
    simp [hxw, hwx']
  · simp only [hmatch, ↓reduceIte]
    by_cases hxi : x = i
    · have hwj : w ≠ j := by omega
      have hwi : w ≠ i := by omega
      simp [hxi, hwj, hwi]
    · by_cases hwi : w = i
      · have hxj : x ≠ j := fun hxj => hmatch ⟨hxj, hwi⟩
        simp [hxi, hwi, hxj]
      · simp [hxi, hwi]

/-- **Constructive `C(hi - lo, 2)` Linear Independence of the Gauge Null-Kernel**:
The `C(hi - lo, 2)` gauge kernels `{gaugeBasisElem lo i j : lo < i < j ≤ hi}` are strictly
`ℚ`-linearly independent inside the space of symmetric kernels supported on `[lo, hi]`. -/
theorem gaugeBasisElem_linear_independent {lo hi : ℕ} (c : ℕ → ℕ → ℚ)
    (hLin : ∀ x w : ℕ, lo ≤ x → x ≤ hi → lo ≤ w → w ≤ hi →
      intervalSum
        (fun j =>
          intervalSum
            (fun i => c i j * (gaugeBasisElem lo i j x w : ℚ))
            (lo + 1) j)
        (lo + 1) (hi + 1) = 0) :
    ∀ i₀ j₀ : ℕ, lo < i₀ → i₀ < j₀ → j₀ ≤ hi → c i₀ j₀ = 0 := by
  intro i₀ j₀ hi₀ hij₀ hj₀
  have heval := hLin j₀ i₀ (by omega) hj₀ (by omega) (by omega)
  have houter :
      intervalSum
          (fun j =>
            intervalSum
              (fun i => c i j * (gaugeBasisElem lo i j j₀ i₀ : ℚ))
              (lo + 1) j)
          (lo + 1) (hi + 1) =
        intervalSum
          (fun j =>
            if j = j₀ then c i₀ j₀ * (-(((j₀ : ℚ) - (i₀ : ℚ)))) else 0)
          (lo + 1) (hi + 1) := by
    apply intervalSum_congr_local
    intro j hj1 _
    by_cases hjj₀ : j = j₀
    · subst j
      simp only [↓reduceIte]
      have hinner :
          intervalSum
              (fun i => c i j₀ * (gaugeBasisElem lo i j₀ j₀ i₀ : ℚ))
              (lo + 1) j₀ =
            intervalSum
              (fun i => if i = i₀ then c i j₀ * (-(((j₀ : ℚ) - (i₀ : ℚ)))) else 0)
              (lo + 1) j₀ := by
        apply intervalSum_congr_local
        intro i hi1 hij
        rw [gaugeBasisElem_eval_upper (by omega) hij (by omega) hij₀]
        by_cases hii₀ : i = i₀
        · subst i
          simp only [and_self, ↓reduceIte]
          push_cast; ring
        · have hne : i₀ ≠ i := fun h => hii₀ h.symm
          simp [hii₀, hne]
      rw [hinner, intervalSum_ite_single (by omega : lo + 1 ≤ i₀) hij₀]
    · simp only [hjj₀, ↓reduceIte]
      apply intervalSum_eq_zero
      intro i hi1 hij
      rw [gaugeBasisElem_eval_upper (by omega) hij (by omega) hij₀]
      have hnot : ¬ (j₀ = j ∧ i₀ = i) := fun h => hjj₀ h.1.symm
      simp [hnot]
  rw [houter, intervalSum_ite_single (by omega : lo + 1 ≤ j₀) (by omega : j₀ < hi + 1)] at heval
  have hdiff_ne : -(((j₀ : ℚ) - (i₀ : ℚ))) ≠ 0 := by
    have hlt_q : (i₀ : ℚ) < (j₀ : ℚ) := Nat.cast_lt.mpr hij₀
    linarith
  exact (mul_eq_zero.mp heval).resolve_right hdiff_ne

/-- No prime `p > n` appears in the prime factorization `ofPosNat n`. -/
theorem ofPosNat_eq_zero_of_lt_prime {n : ℕ} {p : Primes} (hlt : n < p.val) :
    ofPosNat n p = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : 2 ≤ n
    · have hmp : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
      have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hm_le : n.minFac ≤ n := Nat.le_of_dvd (by omega) hdvd
      have hp_ne : p ≠ ⟨n.minFac, hmp⟩ := by
        intro heq
        have hv : p.val = n.minFac := congrArg Subtype.val heq
        omega
      have hq_lt : n / n.minFac < n := Nat.div_lt_self (by omega) hmp.one_lt
      rw [ofPosNat_step h2, PrimeVec.add_apply, PrimeVec.single_apply,
          ih (n / n.minFac) hq_lt (lt_trans hq_lt hlt)]
      simp [hp_ne]
    · rw [ofPosNat_eq_zero_of_le_one (by omega), PrimeVec.zero_apply]

/-- Every prime `p > hi` has identically zero `primeExp` on `[lo, hi]`. -/
theorem primeExp_eq_zero_of_gt_hi (W : Kernel2D) {lo hi : ℕ} {p : Primes}
    (hgt : hi < p.val) :
    primeExp W lo hi p = 0 := by
  unfold primeExp
  apply intervalSum_eq_zero
  intro n _ hn_hi
  rw [ofPosNat_eq_zero_of_lt_prime (by omega : n < p.val)]
  simp

/-- Finite-rank `(2 + m)`-dimensional observable readout vector `(A, P, (ν_{ps i})_{i < m})`. -/
abbrev ObservableVec (m : ℕ) : Type :=
  ℚ × ℚ × (Fin m → ℚ)

/-- Linear evaluation map projecting `Kernel2D` into the `(2 + m)`-dimensional space
`ObservableVec m`. -/
def evalObservableVec {m : ℕ} (ps : Fin m → Primes) (W : Kernel2D) (lo hi : ℕ) :
    ObservableVec m :=
  ((gammaCharge W lo hi : ℚ), addSlot W lo hi, fun idx => primeExp W lo hi (ps idx))

/-- **Observable Image-Rank Factorization Theorem (`dim ≤ π(hi) + 2`)**:
If `ps : Fin m → Primes` enumerates all primes `≤ hi`, then two kernels `W₁, W₂` agree on `(A, P)`
and on `primeExp` at *every* prime `p ∈ ℙ` if and only if they have the same `(m + 2)`-tuple
`evalObservableVec ps W lo hi`. -/
theorem evalObservableVec_complete_iff {m : ℕ} {ps : Fin m → Primes} {lo hi : ℕ}
    (hCover : ∀ p : Primes, p.val ≤ hi → ∃ idx : Fin m, ps idx = p)
    (W₁ W₂ : Kernel2D) :
    (gammaCharge W₁ lo hi = gammaCharge W₂ lo hi ∧
      addSlot W₁ lo hi = addSlot W₂ lo hi ∧
      ∀ p : Primes, primeExp W₁ lo hi p = primeExp W₂ lo hi p) ↔
    evalObservableVec ps W₁ lo hi = evalObservableVec ps W₂ lo hi := by
  constructor
  · rintro ⟨hA, hP, hNu⟩
    unfold evalObservableVec
    rw [hA, hP]
    congr 2
    funext idx
    exact hNu (ps idx)
  · intro heq
    unfold evalObservableVec at heq
    have hA_q : (gammaCharge W₁ lo hi : ℚ) = (gammaCharge W₂ lo hi : ℚ) :=
      congrArg Prod.fst heq
    have hrest := congrArg Prod.snd heq
    have hP : addSlot W₁ lo hi = addSlot W₂ lo hi :=
      congrArg Prod.fst hrest
    have hfin : (fun idx => primeExp W₁ lo hi (ps idx)) =
        (fun idx => primeExp W₂ lo hi (ps idx)) :=
      congrArg Prod.snd hrest
    refine ⟨by exact_mod_cast hA_q, hP, fun p => ?_⟩
    by_cases hp_le : p.val ≤ hi
    · obtain ⟨idx, rfl⟩ := hCover p hp_le
      exact congrFun hfin idx
    · rw [primeExp_eq_zero_of_gt_hi W₁ (by omega),
          primeExp_eq_zero_of_gt_hi W₂ (by omega)]

/-! ### 3. Four-Zone Intrinsic Clifford Torus & Zone-II Carry Freezing -/

/-- Intrinsic prime-odometer quotient `⌊B / p⌋` at budget `B`. -/
def intrinsicTorusQuota (B : ℕ) (p : Primes) : ℕ :=
  B / p.val

/-- Intrinsic odd modular order `2⌊B / p⌋ + 1` of the `p`-fiber in
`𝒯_nat(B) = ∏_{p ≤ B} ℤ_{2⌊B/p⌋ + 1}`. -/
def intrinsicTorusOrder (B : ℕ) (p : Primes) : ℕ :=
  2 * intrinsicTorusQuota B p + 1

/-- Single-step winding carry `ΔW_p(B) = ⌊(B + 1) / p⌋ - ⌊B / p⌋ ∈ {0, 1}`. -/
def intrinsicCarryStep (B : ℕ) (p : Primes) : ℕ :=
  intrinsicTorusQuota (B + 1) p - intrinsicTorusQuota B p

theorem intrinsicTorusOrder_odd (B : ℕ) (p : Primes) :
    intrinsicTorusOrder B p % 2 = 1 := by
  unfold intrinsicTorusOrder
  omega

/-- Exact step law for integer division: `(B + 1) / d = B / d + (if d ∣ B + 1 then 1 else 0)`. -/
theorem div_succ_eq_div_add_ite {B d : ℕ} (hd : 0 < d) :
    (B + 1) / d = B / d + if d ∣ (B + 1) then 1 else 0 := by
  let q := B / d
  let r := B % d
  let q' := (B + 1) / d
  let r' := (B + 1) % d
  have hdiv1 : d * q + r = B := Nat.div_add_mod B d
  have hlt1 : r < d := Nat.mod_lt B hd
  have hdiv2 : d * q' + r' = B + 1 := Nat.div_add_mod (B + 1) d
  have hlt2 : r' < d := Nat.mod_lt (B + 1) hd
  by_cases hrem : r + 1 < d
  · have hndvd : ¬ (d ∣ (B + 1)) := by
      rintro ⟨k, hk⟩
      by_cases hkq : k ≤ q
      · have hle : d * k ≤ d * q := Nat.mul_le_mul_left d hkq
        omega
      · have hge : d * (q + 1) ≤ d * k := Nat.mul_le_mul_left d (by omega)
        have hexp : d * (q + 1) = d * q + d := by ring
        omega
    simp only [hndvd, ↓reduceIte, add_zero]
    change q' = q
    by_cases hlt_q : q' < q
    · exfalso
      have hle : d * (q' + 1) ≤ d * q := Nat.mul_le_mul_left d (by omega)
      have hexp : d * (q' + 1) = d * q' + d := by ring
      omega
    · by_cases hgt_q : q < q'
      · exfalso
        have hle : d * (q + 1) ≤ d * q' := Nat.mul_le_mul_left d (by omega)
        have hexp : d * (q + 1) = d * q + d := by ring
        omega
      · omega
  · have hr_eq : r + 1 = d := by omega
    have hB1 : B + 1 = d * (q + 1) := by
      calc
        B + 1 = d * q + (r + 1) := by omega
        _ = d * q + d := by rw [hr_eq]
        _ = d * (q + 1) := by ring
    have hdvd : d ∣ (B + 1) := ⟨q + 1, hB1⟩
    simp only [hdvd, ↓reduceIte]
    change q' = q + 1
    by_cases hlt_q : q' < q + 1
    · exfalso
      have hle : d * q' ≤ d * q := Nat.mul_le_mul_left d (by omega)
      omega
    · by_cases hgt_q : q + 1 < q'
      · exfalso
        have hle : d * (q + 2) ≤ d * q' := Nat.mul_le_mul_left d (by omega)
        have hexp : d * (q + 2) = d * (q + 1) + d := by ring
        omega
      · omega

theorem intrinsicCarryStep_eq_ite (B : ℕ) (p : Primes) :
    intrinsicCarryStep B p = if p.val ∣ (B + 1) then 1 else 0 := by
  unfold intrinsicCarryStep intrinsicTorusQuota
  rw [div_succ_eq_div_add_ite p.prop.pos]
  omega

/-- Zone IV (Unborn primes `B < p`): trivial fiber `ℤ_1` (`⌊B/p⌋ = 0`). -/
theorem zoneIV_unborn_trivial {B : ℕ} {p : Primes} (hgt : B < p.val) :
    intrinsicTorusQuota B p = 0 ∧ intrinsicTorusOrder B p = 1 := by
  have hq0 : B / p.val = 0 := by
    let q := B / p.val
    let r := B % p.val
    have hdiv : p.val * q + r = B := Nat.div_add_mod B p.val
    by_cases hq : q = 0
    · exact hq
    · exfalso
      have hq0 : B / p.val = 0 := Nat.div_eq_of_lt hgt
      omega
  unfold intrinsicTorusOrder intrinsicTorusQuota
  rw [hq0]
  simp

/-- Zone III (Creation front `B + 1 = p`): exact birth transition `0 → 1` (`ℤ_1 → ℤ_3`). -/
theorem zoneIII_creation_step {B : ℕ} {p : Primes} (hbirth : B + 1 = p.val) :
    intrinsicTorusQuota B p = 0 ∧
      intrinsicCarryStep B p = 1 ∧
      intrinsicTorusOrder (B + 1) p = 3 := by
  have hz4 := (zoneIV_unborn_trivial (B := B) (p := p) (by omega)).1
  have hcarry : intrinsicCarryStep B p = 1 := by
    rw [intrinsicCarryStep_eq_ite, hbirth]
    simp
  have hq1 : intrinsicTorusQuota (B + 1) p = 1 := by
    unfold intrinsicTorusQuota
    rw [div_succ_eq_div_add_ite p.prop.pos, hbirth]
    change intrinsicTorusQuota B p + (if p.val ∣ p.val then 1 else 0) = 1
    rw [hz4]
    simp
  refine ⟨hz4, hcarry, ?_⟩
  unfold intrinsicTorusOrder
  rw [hq1]

/-- **Zone II Spin-`ℤ_3` Lock (`p ≤ B < 2p`)**:
Every prime in the upper half-horizon `(B / 2, B]` has `⌊B / p⌋ = 1` and minimal non-trivial
spin-torus order `2⌊B / p⌋ + 1 = 3`. -/
theorem zoneII_spin_three_lock {B : ℕ} {p : Primes}
    (hlo : p.val ≤ B) (hhi : B < 2 * p.val) :
    intrinsicTorusQuota B p = 1 ∧ intrinsicTorusOrder B p = 3 := by
  have hq1 : B / p.val = 1 := by
    have hdiv : p.val * (B / p.val) + B % p.val = B := Nat.div_add_mod B p.val
    have hlt : B % p.val < p.val := Nat.mod_lt B p.prop.pos
    rcases hq : B / p.val with _ | _ | k
    · rw [hq, mul_zero, zero_add] at hdiv
      omega
    · rfl
    · rw [hq] at hdiv
      have hge : 2 * p.val ≤ p.val * (k + 1 + 1) := by
        calc
          2 * p.val = p.val * 2 := Nat.mul_comm 2 p.val
          _ ≤ p.val * (k + 1 + 1) := Nat.mul_le_mul_left p.val (by omega)
      omega
  unfold intrinsicTorusOrder intrinsicTorusQuota
  rw [hq1]
  simp

/-- **Zone II Carry-Freezing Theorem (`ΔW_p(B) = 0`)**:
Throughout the interior of Zone II (`p ≤ B` and `B + 1 < 2p`), advancing `B ↦ B + 1` triggers
zero odometer carry (`intrinsicCarryStep B p = 0`) and keeps the fiber locked at `ℤ_3`. -/
theorem zoneII_carry_freezing {B : ℕ} {p : Primes}
    (hlo : p.val ≤ B) (hhi : B + 1 < 2 * p.val) :
    intrinsicCarryStep B p = 0 ∧ intrinsicTorusOrder (B + 1) p = 3 := by
  have hndvd : ¬ (p.val ∣ (B + 1)) := by
    rintro ⟨k, hk⟩
    by_cases hk1 : k ≤ 1
    · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · omega
      · have hk_eq1 : k = 1 := by omega
        subst hk_eq1
        omega
    · have hge : p.val * 2 ≤ p.val * k := Nat.mul_le_mul_left p.val (by omega)
      omega
  refine ⟨?_, (zoneII_spin_three_lock (B := B + 1) (p := p) (by omega) hhi).2⟩
  rw [intrinsicCarryStep_eq_ite]
  simp [hndvd]

end Horizon

end ConstructiveContinuum
