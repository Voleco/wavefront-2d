/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Core.SharedBudget
public import ConstructiveContinuum.Valuation.HarmonicLog
public import Mathlib.Data.Finset.Max

/-!
# 2D Multiplicative Dedekind Cuts, Hyperbolic Sector Boxes, and Limit Locking (`Dedekind2D`)

File path: `ConstructiveContinuum/Horizon/Dedekind2D.lean`

This file formalizes Section 4.1 and Section 4.2 (Theorem 4.1, Lemma 4.2, and Theorem 4.3)
strictly over `ℚ` and `PrimeVec`—100% computable via `#eval` and completely free of `Real`
and `Classical.choice`:
1. **Computable Finite Wavefront Polytope (`finiteFiltration B`)**: Explicitly enumerates
   `V_B^{fin} = { (x, w) : L(x) + L(w) ≤ B, supp(x) ∪ supp(w) ⊆ ℙ_{≤ B} }` as a `Finset State`
   with an exact membership characterization (`mem_finiteFiltration`).
2. **Purely Order-Theoretic `Oracle2D` & `HyperbolicBox`**: Captures any 2D continuum target
   purely via decidable rational cuts, extracts the four exact rational extrema
   `(pMin, pMax, rMin, rMax)` over `V_B^{fin}`, and proves monotonic box nesting
   (`extractBox_nested`) and **Theorem 4.1 (`dedekind2D_completion`)**:
   `1 ≤ ΔP_B < 1 + ε` and `1 ≤ ΔR_B < 1 + ε` for all `B ≥ B₀`.
3. **Limit Locking Theorem (`limit_locking_closed_orbit`, Theorem 4.3)**: Word-metric
   convergence forces exact finite-step algebraic collapse onto the Algebraic Equator
   (`xw = 1`, `L(xw) = 0`).
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Horizon

open PrimeVec Valuation

/-! ### 1. Constructive Enumeration of the Finite Wavefront Polytope `V_B^{fin}` -/

/-- Canonical duplicate-free `List Primes` of all primes `p ≤ B + 2` in ascending order,
making `V_B^{fin}` 100% computable without `Finset.toList` choice. -/
def primeList (B : ℕ) : List Primes :=
  (List.range (B + 3)).filterMap fun n =>
    if hn : Nat.Prime n then some ⟨n, hn⟩ else none

theorem primeList_nodup (B : ℕ) : (primeList B).Nodup := by
  unfold primeList
  refine List.Nodup.filterMap ?_ List.nodup_range
  intro a b p ha hb
  split at ha
  · split at hb
    · injection ha with ea
      injection hb with eb
      exact congrArg Subtype.val (ea.trans eb.symm)
    · simp at hb
  · simp at ha

theorem mem_primeList {B : ℕ} {p : Primes} :
    p ∈ primeList B ↔ p.val ≤ B + 2 := by
  unfold primeList
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨n, hn_lt, hopt⟩
    split at hopt
    · injection hopt with hp_eq
      have hval : n = p.val := congrArg Subtype.val hp_eq
      omega
    · simp at hopt
  · intro hp_le
    refine ⟨p.val, by omega, ?_⟩
    simp [p.property]

/-- Constructive `Finset` of primes `ℙ_{≤ B} = { p ∈ ℙ : p ≤ B + 2 }`. -/
def primesUpTo (B : ℕ) : Finset Primes :=
  (primeList B).toFinset

theorem mem_primesUpTo {B : ℕ} {p : Primes} :
    p ∈ primesUpTo B ↔ p.val ≤ B + 2 := by
  unfold primesUpTo
  rw [List.mem_toFinset, mem_primeList]

theorem primesUpTo_mono {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    primesUpTo B₁ ⊆ primesUpTo B₂ := by
  intro p hp
  rw [mem_primesUpTo] at hp ⊢
  omega

/-- All signed integers `z ∈ [-k, k]`, constructed computably via `Finset.image`. -/
def signedRange (k : ℕ) : Finset ℤ :=
  (Finset.range (2 * k + 1)).image (fun i : ℕ => (i : ℤ) - (k : ℤ))

theorem mem_signedRange {k : ℕ} {z : ℤ} :
    z ∈ signedRange k ↔ z.natAbs ≤ k := by
  unfold signedRange
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, _, rfl⟩
    omega
  · intro hz
    exact ⟨(z + (k : ℤ)).toNat, by omega, by omega⟩

/-- Enumerate all `PrimeVec` with `wordLen v ≤ k` supported inside a prime list. -/
def enumPrimeVecAux : List Primes → ℕ → Finset PrimeVec
  | [], _ => {0}
  | p :: ps, k =>
    (signedRange k).biUnion fun z =>
      (enumPrimeVecAux ps (k - z.natAbs)).image fun rest =>
        single p z + rest

/-- Erase a single prime coordinate `p` from `v : PrimeVec`. -/
def erasePrime (p : Primes) (v : PrimeVec) : PrimeVec where
  support := v.support.erase p
  toFun := fun q => if q = p then 0 else v q
  mem_support_iff := fun q => by
    simp only [Finset.mem_erase, ne_eq, PrimeVec.mem_support]
    by_cases hqp : q = p <;> simp [hqp]

@[simp]
theorem erasePrime_apply (p q : Primes) (v : PrimeVec) :
    erasePrime p v q = if q = p then 0 else v q := rfl

theorem single_add_erasePrime (p : Primes) (v : PrimeVec) :
    single p (v p) + erasePrime p v = v := by
  ext q
  simp only [add_apply, single_apply, erasePrime_apply]
  split
  · next hqp => subst hqp; omega
  · omega

theorem wordLen_erasePrime (p : Primes) (v : PrimeVec) :
    (v p).natAbs + wordLen (erasePrime p v) = wordLen v := by
  let S := insert p v.support
  have hvS : v.support ⊆ S := Finset.subset_insert p v.support
  rw [wordLen_eq_sum_of_subset v S hvS]
  unfold wordLen
  change (v p).natAbs + (v.support.erase p).sum (fun q => (erasePrime p v q).natAbs) =
    (insert p v.support).sum (fun q => (v q).natAbs)
  have hsum_erase : (v.support.erase p).sum (fun q => (erasePrime p v q).natAbs) =
      (v.support.erase p).sum (fun q => (v q).natAbs) := by
    apply Finset.sum_congr rfl
    intro q hq
    have hne : q ≠ p := (Finset.mem_erase.mp hq).1
    simp [hne]
  rw [hsum_erase]
  by_cases hp : p ∈ v.support
  · rw [Finset.insert_eq_of_mem hp, ← Finset.add_sum_erase _ _ hp]
  · rw [Finset.sum_insert hp, Finset.erase_eq_of_notMem hp]

theorem mem_enumPrimeVecAux {L : List Primes} (hnodup : L.Nodup) {k : ℕ} {v : PrimeVec} :
    v ∈ enumPrimeVecAux L k ↔
      wordLen v ≤ k ∧ ∀ p ∈ v.support, p ∈ L := by
  induction L generalizing k v with
  | nil =>
    simp only [enumPrimeVecAux, Finset.mem_singleton, List.not_mem_nil, imp_false]
    constructor
    · rintro rfl
      exact ⟨by simp, fun p hp => absurd hp (by simp)⟩
    · rintro ⟨_, hsupp⟩
      ext p
      by_cases hp : p ∈ v.support
      · exact False.elim (hsupp p hp)
      · exact not_mem_support.mp hp
  | cons p ps ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨_, hps_nodup⟩
    simp only [enumPrimeVecAux, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rest, hrest, rfl⟩
      rw [mem_signedRange] at hz
      rw [ih hps_nodup] at hrest
      rcases hrest with ⟨hlen_rest, hsupp_rest⟩
      refine ⟨?_, ?_⟩
      · have htri := wordLen_add_le (single p z) rest
        rw [wordLen_single] at htri
        omega
      · intro q hq
        have hq_un : q ∈ (single p z).support ∪ rest.support :=
          (Finset.mem_filter.mp hq).1
        rcases Finset.mem_union.mp hq_un with hq1 | hq2
        · by_cases hz0 : z = 0
          · subst hz0; simp [single] at hq1
          · rw [support_single_of_ne_zero hz0, Finset.mem_singleton] at hq1
            subst hq1
            exact List.mem_cons_self
        · exact List.mem_cons_of_mem p (hsupp_rest q hq2)
    · rintro ⟨hlen, hsupp⟩
      let z := v p
      let rest := erasePrime p v
      have hdecomp : v = single p z + rest := (single_add_erasePrime p v).symm
      have hlen_split : z.natAbs + wordLen rest = wordLen v := wordLen_erasePrime p v
      refine ⟨z, mem_signedRange.mpr (by omega), rest,
        (ih hps_nodup).mpr ⟨by omega, ?_⟩, hdecomp.symm⟩
      intro q hq
      obtain ⟨hq_ne_p, hq_supp⟩ := Finset.mem_erase.mp hq
      rcases List.mem_cons.mp (hsupp q hq_supp) with rfl | hq_ps
      · exact absurd rfl hq_ne_p
      · exact hq_ps

/-- Constructive `Finset` of single-branch states in `W_{≤ k}` supported in `ℙ_{≤ B}`. -/
def finiteWavefrontLe (B k : ℕ) : Finset PrimeVec :=
  enumPrimeVecAux (primeList B) k

theorem mem_finiteWavefrontLe {B k : ℕ} {v : PrimeVec} :
    v ∈ finiteWavefrontLe B k ↔ wordLen v ≤ k ∧ v.support ⊆ primesUpTo B := by
  unfold finiteWavefrontLe primesUpTo
  rw [mem_enumPrimeVecAux (primeList_nodup B)]
  constructor
  · rintro ⟨hlen, hsupp⟩
    refine ⟨hlen, ?_⟩
    intro p hp
    exact List.mem_toFinset.mpr (hsupp p hp)
  · rintro ⟨hlen, hsupp⟩
    refine ⟨hlen, ?_⟩
    intro p hp
    exact List.mem_toFinset.mp (hsupp hp)

/-- **The Strictly Finite Wavefront Polytope `V_B^{fin}`** (Section 4.1 of the manuscript):
Computably enumerates all 2D states `P = (x, w)` with shared budget `L(x) + L(w) ≤ B`
and prime support contained in `ℙ_{≤ B} = { p ≤ B + 2 }`. -/
def finiteFiltration (B : ℕ) : Finset State :=
  (Finset.range (B + 1)).biUnion fun k =>
    (finiteWavefrontLe B k).biUnion fun x =>
      (finiteWavefrontLe B (B - k)).image fun w => ⟨x, w⟩

/-- **Exact Characterization of `finiteFiltration B` (`V_B^{fin}`)**:
`P ∈ finiteFiltration B` iff `P.budget ≤ B` and `supp(x) ∪ supp(w) ⊆ primesUpTo B`. -/
theorem mem_finiteFiltration {B : ℕ} {P : State} :
    P ∈ finiteFiltration B ↔
      State.inFiltration B P ∧ P.x.support ⊆ primesUpTo B ∧ P.w.support ⊆ primesUpTo B := by
  unfold finiteFiltration State.inFiltration State.budget
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨k, hk_lt, x, hx, w, hw, rfl⟩
    rw [mem_finiteWavefrontLe] at hx hw
    dsimp only
    exact ⟨by omega, hx.2, hw.2⟩
  · rintro ⟨hbud, hx_supp, hw_supp⟩
    refine ⟨wordLen P.x, by omega, P.x, ?_, P.w, ?_, rfl⟩
    · exact mem_finiteWavefrontLe.mpr ⟨Nat.le_refl _, hx_supp⟩
    · exact mem_finiteWavefrontLe.mpr ⟨by omega, hw_supp⟩

/-- Ascending monotonicity of finite filtrations: `B₁ ≤ B₂ → V_{B₁}^{fin} ⊆ V_{B₂}^{fin}`. -/
theorem finiteFiltration_mono {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    finiteFiltration B₁ ⊆ finiteFiltration B₂ := by
  intro P hP
  rw [mem_finiteFiltration] at hP ⊢
  rcases hP with ⟨hbud, hx, hw⟩
  exact ⟨State.inFiltration_mono hB hbud,
    Finset.Subset.trans hx (primesUpTo_mono hB),
    Finset.Subset.trans hw (primesUpTo_mono hB)⟩

/-- **Finite Realizability Lemma**: Every `v : PrimeVec` enters `V_{B₀}^{fin}` via `⟨v, 0⟩`
at a finite, explicitly computable budget `B₀`. -/
theorem exists_budget_mem_finiteFiltration (v : PrimeVec) :
    ∃ B₀ : ℕ, (⟨v, 0⟩ : State) ∈ finiteFiltration B₀ := by
  let B₀ := max (wordLen v) (v.support.sup Subtype.val)
  refine ⟨B₀, mem_finiteFiltration.mpr ⟨?_, ?_, by simp⟩⟩
  · unfold State.inFiltration State.budget
    simp only [wordLen_zero, add_zero]
    exact le_max_left _ _
  · intro p hp
    rw [mem_primesUpTo]
    have hsup : p.val ≤ v.support.sup Subtype.val := Finset.le_sup hp
    have hmax : v.support.sup Subtype.val ≤ B₀ := le_max_right _ _
    omega

/-! ### 2. Purely Order-Theoretic 2D Oracle and Hyperbolic Sector Boxes -/

/-- **Purely Constructive 2D Multiplicative Dedekind Cut (`Oracle2D`)**:
Characterizes a 2D target purely via decidable rational cuts (`leProd`/`geProd` for `xw ≶ T_P`
and `leRatio`/`geRatio` for `x/w ≶ T_R`), completely free of `ℝ` and `Classical.choice`. -/
structure Oracle2D where
  /-- Decidable test for `q ≤ T_P` (hyperbolic product lower cut). -/
  leProd : ℚ → Bool
  /-- Decidable test for `T_P ≤ q` (hyperbolic product upper cut). -/
  geProd : ℚ → Bool
  /-- Decidable test for `q ≤ T_R` (angular ratio lower cut). -/
  leRatio : ℚ → Bool
  /-- Decidable test for `T_R ≤ q` (angular ratio upper cut). -/
  geRatio : ℚ → Bool
  /-- Cut separation: every positive lower witness is `≤` every positive upper witness. -/
  prod_consistent :
    ∀ p₁ p₂ : ℚ, 0 < p₁ → 0 < p₂ → leProd p₁ = true → geProd p₂ = true → p₁ ≤ p₂
  ratio_consistent :
    ∀ r₁ r₂ : ℚ, 0 < r₁ → 0 < r₂ → leRatio r₁ = true → geRatio r₂ = true → r₁ ≤ r₂
  /-- Multiplicative locatedness (Dedekind zero-gap property over `ℚ_{>0}`). -/
  prod_located : ∀ ε : ℚ, 0 < ε → ∃ p₁ p₂ : ℚ,
    0 < p₁ ∧ 0 < p₂ ∧ leProd p₁ = true ∧ geProd p₂ = true ∧ p₂ / p₁ < 1 + ε
  ratio_located : ∀ ε : ℚ, 0 < ε → ∃ r₁ r₂ : ℚ,
    0 < r₁ ∧ 0 < r₂ ∧ leRatio r₁ = true ∧ geRatio r₂ = true ∧ r₂ / r₁ < 1 + ε

/-- Rational hyperbolic product `xw ∈ ℚ_{>0}` of a 2D `State`. -/
def stateProd (P : State) : ℚ := P.radial.toRat

/-- Rational angular ratio `x/w ∈ ℚ_{>0}` of a 2D `State`. -/
def stateRatio (P : State) : ℚ := P.angular.toRat

theorem stateProd_pos (P : State) : 0 < stateProd P := PrimeVec.toRat_pos P.radial
theorem stateRatio_pos (P : State) : 0 < stateRatio P := PrimeVec.toRat_pos P.angular

/-- **Hyperbolic Sector Box `I_B(T)`** bounded by two constant-product hyperbolas `[pMin, pMax]`
and two constant-ratio rays `[rMin, rMax]` (Section 4.1). -/
structure HyperbolicBox where
  /-- Lower hyperbolic product bound `P_min^(B)`. -/
  pMin : ℚ
  /-- Upper hyperbolic product bound `P_max^(B)`. -/
  pMax : ℚ
  /-- Lower angular ratio bound `R_min^(B)`. -/
  rMin : ℚ
  /-- Upper angular ratio bound `R_max^(B)`. -/
  rMax : ℚ
  deriving DecidableEq, Repr

namespace HyperbolicBox

/-- Multiplicative radial thickness `ΔP_B = pMax / pMin`. -/
def prodThickness (box : HyperbolicBox) : ℚ := box.pMax / box.pMin

/-- Multiplicative angular thickness `ΔR_B = rMax / rMin`. -/
def ratioThickness (box : HyperbolicBox) : ℚ := box.rMax / box.rMin

/-- Inclusion of hyperbolic sector boxes: `box₁ ⊆ box₂` (`box₁` is nested inside `box₂`). -/
def Subbox (box₁ box₂ : HyperbolicBox) : Prop :=
  box₂.pMin ≤ box₁.pMin ∧ box₁.pMax ≤ box₂.pMax ∧
  box₂.rMin ≤ box₁.rMin ∧ box₁.rMax ≤ box₂.rMax

/-- Test whether a rational pair `(x, w) ∈ ℚ_{>0}²` lies inside `box`. -/
def ContainsPair (box : HyperbolicBox) (x w : ℚ) : Prop :=
  box.pMin ≤ x * w ∧ x * w ≤ box.pMax ∧
  box.rMin ≤ x / w ∧ x / w ≤ box.rMax

end HyperbolicBox

/-- Filtered candidate sets of rational products/ratios in `V_B^{fin}` on each side of `T`. -/
def prodLowerSet (T : Oracle2D) (B : ℕ) : Finset ℚ :=
  ((finiteFiltration B).image stateProd).filter (fun q => T.leProd q)

def prodUpperSet (T : Oracle2D) (B : ℕ) : Finset ℚ :=
  ((finiteFiltration B).image stateProd).filter (fun q => T.geProd q)

def ratioLowerSet (T : Oracle2D) (B : ℕ) : Finset ℚ :=
  ((finiteFiltration B).image stateRatio).filter (fun q => T.leRatio q)

def ratioUpperSet (T : Oracle2D) (B : ℕ) : Finset ℚ :=
  ((finiteFiltration B).image stateRatio).filter (fun q => T.geRatio q)

/-- Predicate stating that `V_B^{fin}` straddles `T` on all four hyperbolic/ray sides. -/
def IsBracketedAt (T : Oracle2D) (B : ℕ) : Prop :=
  (prodLowerSet T B).Nonempty ∧ (prodUpperSet T B).Nonempty ∧
  (ratioLowerSet T B).Nonempty ∧ (ratioUpperSet T B).Nonempty

/-- Computably extract the exact **Hyperbolic Sector Box `I_B(T)`** at budget `B`. -/
def extractBox (T : Oracle2D) (B : ℕ) (h : IsBracketedAt T B) : HyperbolicBox where
  pMin := (prodLowerSet T B).max' h.1
  pMax := (prodUpperSet T B).min' h.2.1
  rMin := (ratioLowerSet T B).max' h.2.2.1
  rMax := (ratioUpperSet T B).min' h.2.2.2

/-- Computable `Option HyperbolicBox` extractor for direct `#eval` experiments. -/
def evalBox? (T : Oracle2D) (B : ℕ) : Option HyperbolicBox :=
  if h1 : (prodLowerSet T B).Nonempty then
    if h2 : (prodUpperSet T B).Nonempty then
      if h3 : (ratioLowerSet T B).Nonempty then
        if h4 : (ratioUpperSet T B).Nonempty then
          some (extractBox T B ⟨h1, h2, h3, h4⟩)
        else none
      else none
    else none
  else none

/-- Every positive rational `q > 0` is realized by an explicit `PrimeVec`. -/
theorem exists_primeVec_toRat_eq {q : ℚ} (hq : 0 < q) :
    ∃ v : PrimeVec, v.toRat = q := by
  have hden_pos : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
  have hden_q : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr hden_pos
  have hnum_q : (0 : ℚ) < (q.num : ℚ) := by
    have hdiv : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
    have hmul : (q.num : ℚ) = q * (q.den : ℚ) :=
      (div_eq_iff (ne_of_gt hden_q)).mp hdiv
    rw [hmul]
    exact mul_pos hq hden_q
  have hnum_int : 0 < q.num := by exact_mod_cast hnum_q
  have hnum_nat : 0 < q.num.natAbs := by omega
  refine ⟨PrimeVec.ofPosRatParts q.num.natAbs q.den, ?_⟩
  rw [PrimeVec.toRat_ofPosRatParts hnum_nat hden_pos]
  have hcast : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
    have hz : (q.num.natAbs : ℤ) = q.num := by omega
    rw [← Int.cast_natCast, hz]
  rw [hcast, Rat.num_div_den]

theorem mem_image_stateProd_and_Ratio {q : ℚ} (hq : 0 < q) :
    ∃ B₀ : ℕ, ∀ B ≥ B₀,
      q ∈ (finiteFiltration B).image stateProd ∧
      q ∈ (finiteFiltration B).image stateRatio := by
  obtain ⟨v, hv⟩ := exists_primeVec_toRat_eq hq
  obtain ⟨B₀, hmem₀⟩ := exists_budget_mem_finiteFiltration v
  refine ⟨B₀, fun B hB => ?_⟩
  have hmem : (⟨v, 0⟩ : State) ∈ finiteFiltration B :=
    finiteFiltration_mono hB hmem₀
  have hprod : stateProd ⟨v, 0⟩ = q := by
    unfold stateProd State.radial
    dsimp only
    rw [add_zero, hv]
  have hrat : stateRatio ⟨v, 0⟩ = q := by
    unfold stateRatio State.angular
    dsimp only
    rw [sub_zero, hv]
  exact ⟨Finset.mem_image.mpr ⟨⟨v, 0⟩, hmem, hprod⟩,
         Finset.mem_image.mpr ⟨⟨v, 0⟩, hmem, hrat⟩⟩

theorem pos_of_mem_prodLowerSet {T : Oracle2D} {B : ℕ} {q : ℚ}
    (hq : q ∈ prodLowerSet T B) : 0 < q := by
  rcases Finset.mem_image.mp (Finset.mem_filter.mp hq).1 with ⟨P, _, rfl⟩
  exact stateProd_pos P

theorem pos_of_mem_prodUpperSet {T : Oracle2D} {B : ℕ} {q : ℚ}
    (hq : q ∈ prodUpperSet T B) : 0 < q := by
  rcases Finset.mem_image.mp (Finset.mem_filter.mp hq).1 with ⟨P, _, rfl⟩
  exact stateProd_pos P

theorem pos_of_mem_ratioLowerSet {T : Oracle2D} {B : ℕ} {q : ℚ}
    (hq : q ∈ ratioLowerSet T B) : 0 < q := by
  rcases Finset.mem_image.mp (Finset.mem_filter.mp hq).1 with ⟨P, _, rfl⟩
  exact stateRatio_pos P

theorem pos_of_mem_ratioUpperSet {T : Oracle2D} {B : ℕ} {q : ℚ}
    (hq : q ∈ ratioUpperSet T B) : 0 < q := by
  rcases Finset.mem_image.mp (Finset.mem_filter.mp hq).1 with ⟨P, _, rfl⟩
  exact stateRatio_pos P

theorem finset_max'_mono {s₁ s₂ : Finset ℚ} (hsub : s₁ ⊆ s₂)
    (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) :
    s₁.max' h₁ ≤ s₂.max' h₂ :=
  Finset.max'_le s₁ h₁ (s₂.max' h₂) fun x hx =>
    (congrArg (Finset.max' s₂) (Subsingleton.elim ⟨x, hsub hx⟩ h₂)) ▸
      Finset.le_max' s₂ x (hsub hx)

theorem finset_min'_anti {s₁ s₂ : Finset ℚ} (hsub : s₁ ⊆ s₂)
    (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) :
    s₂.min' h₂ ≤ s₁.min' h₁ :=
  Finset.le_min' s₁ h₁ (s₂.min' h₂) fun x hx =>
    (congrArg (Finset.min' s₂) (Subsingleton.elim ⟨x, hsub hx⟩ h₂)) ▸
      Finset.min'_le s₂ x (hsub hx)

/-- **Monotonic Nesting of Hyperbolic Sector Boxes**:
For `B₁ ≤ B₂`, `I_{B₂}(T)` is nested strictly inside `I_{B₁}(T)` (`I_{B₂}(T) ⊆ I_{B₁}(T)`). -/
theorem extractBox_nested {T : Oracle2D} {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂)
    (h₁ : IsBracketedAt T B₁) (h₂ : IsBracketedAt T B₂) :
    (extractBox T B₂ h₂).Subbox (extractBox T B₁ h₁) := by
  have hsub_fil := finiteFiltration_mono hB
  have hsub_pL : prodLowerSet T B₁ ⊆ prodLowerSet T B₂ :=
    Finset.filter_subset_filter _ (Finset.image_subset_image hsub_fil)
  have hsub_pU : prodUpperSet T B₁ ⊆ prodUpperSet T B₂ :=
    Finset.filter_subset_filter _ (Finset.image_subset_image hsub_fil)
  have hsub_rL : ratioLowerSet T B₁ ⊆ ratioLowerSet T B₂ :=
    Finset.filter_subset_filter _ (Finset.image_subset_image hsub_fil)
  have hsub_rU : ratioUpperSet T B₁ ⊆ ratioUpperSet T B₂ :=
    Finset.filter_subset_filter _ (Finset.image_subset_image hsub_fil)
  exact ⟨finset_max'_mono hsub_pL h₁.1 h₂.1,
         finset_min'_anti hsub_pU h₁.2.1 h₂.2.1,
         finset_max'_mono hsub_rL h₁.2.2.1 h₂.2.2.1,
         finset_min'_anti hsub_rU h₁.2.2.2 h₂.2.2.2⟩

theorem one_le_div_of_pos {a b : ℚ} (ha : 0 < a) (hle : a ≤ b) : 1 ≤ b / a := by
  have hdiv : a / a ≤ b / a := div_le_div_of_nonneg_right hle (le_of_lt ha)
  rwa [div_self (ne_of_gt ha)] at hdiv

/-- **Theorem 4.1 (Constructive 2D Multiplicative Dedekind Completion over `ℚ`)**:
For every `Oracle2D` target `T` and any rational resolution `ε > 0`, there exists a finite
budget `B₀ : ℕ` such that for all `B ≥ B₀`:
1. `V_B^{fin}` brackets `T` on all four sides (`hB : IsBracketedAt T B`);
2. Both multiplicative thicknesses collapse below `1 + ε`:
   `1 ≤ ΔP_B < 1 + ε` and `1 ≤ ΔR_B < 1 + ε`. -/
theorem dedekind2D_completion (T : Oracle2D) {ε : ℚ} (hε : 0 < ε) :
    ∃ B₀ : ℕ, ∀ B ≥ B₀, ∃ hB : IsBracketedAt T B,
      1 ≤ (extractBox T B hB).prodThickness ∧
      (extractBox T B hB).prodThickness < 1 + ε ∧
      1 ≤ (extractBox T B hB).ratioThickness ∧
      (extractBox T B hB).ratioThickness < 1 + ε := by
  obtain ⟨p₁, p₂, hp₁_pos, hp₂_pos, hp₁_le, hp₂_ge, hp_thick⟩ := T.prod_located ε hε
  obtain ⟨r₁, r₂, hr₁_pos, hr₂_pos, hr₁_le, hr₂_ge, hr_thick⟩ := T.ratio_located ε hε
  obtain ⟨Bp₁, hBp₁⟩ := mem_image_stateProd_and_Ratio hp₁_pos
  obtain ⟨Bp₂, hBp₂⟩ := mem_image_stateProd_and_Ratio hp₂_pos
  obtain ⟨Br₁, hBr₁⟩ := mem_image_stateProd_and_Ratio hr₁_pos
  obtain ⟨Br₂, hBr₂⟩ := mem_image_stateProd_and_Ratio hr₂_pos
  let B₀ : ℕ := max (max Bp₁ Bp₂) (max Br₁ Br₂)
  refine ⟨B₀, fun B hB => ?_⟩
  have hge_p₁ : Bp₁ ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hB
  have hge_p₂ : Bp₂ ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hB
  have hge_r₁ : Br₁ ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB
  have hge_r₂ : Br₂ ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hB
  let s_pL := prodLowerSet T B
  let s_pU := prodUpperSet T B
  let s_rL := ratioLowerSet T B
  let s_rU := ratioUpperSet T B
  have hp₁_mem : p₁ ∈ s_pL := Finset.mem_filter.mpr ⟨(hBp₁ B hge_p₁).1, hp₁_le⟩
  have hp₂_mem : p₂ ∈ s_pU := Finset.mem_filter.mpr ⟨(hBp₂ B hge_p₂).1, hp₂_ge⟩
  have hr₁_mem : r₁ ∈ s_rL := Finset.mem_filter.mpr ⟨(hBr₁ B hge_r₁).2, hr₁_le⟩
  have hr₂_mem : r₂ ∈ s_rU := Finset.mem_filter.mpr ⟨(hBr₂ B hge_r₂).2, hr₂_ge⟩
  let hBrack : IsBracketedAt T B :=
    ⟨⟨p₁, hp₁_mem⟩, ⟨p₂, hp₂_mem⟩, ⟨r₁, hr₁_mem⟩, ⟨r₂, hr₂_mem⟩⟩
  refine ⟨hBrack, ?_, ?_, ?_, ?_⟩
  · -- `1 ≤ pMax / pMin`
    change 1 ≤ s_pU.min' hBrack.2.1 / s_pL.max' hBrack.1
    have hpMin_mem := Finset.max'_mem s_pL hBrack.1
    have hpMax_mem := Finset.min'_mem s_pU hBrack.2.1
    have hpMin_pos := pos_of_mem_prodLowerSet hpMin_mem
    have hpMax_pos := pos_of_mem_prodUpperSet hpMax_mem
    have hle := T.prod_consistent _ _ hpMin_pos hpMax_pos
      (Finset.mem_filter.mp hpMin_mem).2 (Finset.mem_filter.mp hpMax_mem).2
    exact one_le_div_of_pos hpMin_pos hle
  · -- `pMax / pMin < 1 + ε`
    change s_pU.min' hBrack.2.1 / s_pL.max' hBrack.1 < 1 + ε
    have hp₁_le_min : p₁ ≤ s_pL.max' hBrack.1 := Finset.le_max' s_pL p₁ hp₁_mem
    have hmax_le_p₂ : s_pU.min' hBrack.2.1 ≤ p₂ := Finset.min'_le s_pU p₂ hp₂_mem
    have hpMin_pos : 0 < s_pL.max' hBrack.1 := lt_of_lt_of_le hp₁_pos hp₁_le_min
    have hdiv_le : s_pU.min' hBrack.2.1 / s_pL.max' hBrack.1 ≤ p₂ / p₁ := by
      rw [div_le_div_iff₀ hpMin_pos hp₁_pos]
      calc
        s_pU.min' hBrack.2.1 * p₁
          ≤ p₂ * p₁ := mul_le_mul_of_nonneg_right hmax_le_p₂ (le_of_lt hp₁_pos)
        _ ≤ p₂ * s_pL.max' hBrack.1 :=
          mul_le_mul_of_nonneg_left hp₁_le_min (le_of_lt hp₂_pos)
    exact lt_of_le_of_lt hdiv_le hp_thick
  · -- `1 ≤ rMax / rMin`
    change 1 ≤ s_rU.min' hBrack.2.2.2 / s_rL.max' hBrack.2.2.1
    have hrMin_mem := Finset.max'_mem s_rL hBrack.2.2.1
    have hrMax_mem := Finset.min'_mem s_rU hBrack.2.2.2
    have hrMin_pos := pos_of_mem_ratioLowerSet hrMin_mem
    have hrMax_pos := pos_of_mem_ratioUpperSet hrMax_mem
    have hle := T.ratio_consistent _ _ hrMin_pos hrMax_pos
      (Finset.mem_filter.mp hrMin_mem).2 (Finset.mem_filter.mp hrMax_mem).2
    exact one_le_div_of_pos hrMin_pos hle
  · -- `rMax / rMin < 1 + ε`
    change s_rU.min' hBrack.2.2.2 / s_rL.max' hBrack.2.2.1 < 1 + ε
    have hr₁_le_min : r₁ ≤ s_rL.max' hBrack.2.2.1 := Finset.le_max' s_rL r₁ hr₁_mem
    have hmax_le_r₂ : s_rU.min' hBrack.2.2.2 ≤ r₂ := Finset.min'_le s_rU r₂ hr₂_mem
    have hrMin_pos : 0 < s_rL.max' hBrack.2.2.1 := lt_of_lt_of_le hr₁_pos hr₁_le_min
    have hdiv_le : s_rU.min' hBrack.2.2.2 / s_rL.max' hBrack.2.2.1 ≤ r₂ / r₁ := by
      rw [div_le_div_iff₀ hrMin_pos hr₁_pos]
      calc
        s_rU.min' hBrack.2.2.2 * r₁
          ≤ r₂ * r₁ := mul_le_mul_of_nonneg_right hmax_le_r₂ (le_of_lt hr₁_pos)
        _ ≤ r₂ * s_rL.max' hBrack.2.2.1 :=
          mul_le_mul_of_nonneg_left hr₁_le_min (le_of_lt hr₂_pos)
    exact lt_of_le_of_lt hdiv_le hr_thick

/-! ### 3. Limit Locking Theorem for Closed Group Cycles (Theorem 4.3) -/

/-- **Theorem 4.3 (Limit Locking Theorem for Closed Orbits)**:
Suppose a sequence of discrete wavefront states `P : ℕ → State` has radial holonomies
`P k .radial = x_k + w_k` converging to the trivial holonomy `0` (`1 ∈ ℚ_{>0}`) in the
Cayley word metric. Then there exists a finite threshold `K : ℕ` beyond which every state
locks algebraically onto the Algebraic Equator (`xw = 1`, `L(xw) = 0`). -/
theorem limit_locking_closed_orbit (P : ℕ → State)
    (hconv : ∀ M : ℕ, 0 < M → ∃ K : ℕ, ∀ k ≥ K, wordDist 0 (P k).radial < M) :
    ∃ K : ℕ, ∀ k ≥ K,
      (P k).isEquatorial ∧
      (P k).hasPerfectCancellation ∧
      (P k).radial.toRat = 1 := by
  obtain ⟨K, hK⟩ := hconv 1 Nat.one_pos
  refine ⟨K, fun k hk => ?_⟩
  have hlt : wordDist 0 (P k).radial < 1 := hK k hk
  unfold wordDist at hlt
  rw [sub_zero] at hlt
  have hzero : (P k).radial = 0 := wordLen_lt_one_iff.mp hlt
  refine ⟨hzero, ?_, ?_⟩
  · exact (State.hasPerfectCancellation_iff_isEquatorial (P k)).mpr hzero
  · rw [hzero, toRat_zero]

/-- Corollary combining Theorem 4.3 with Theorem 7.2: if each `P k` lies on a horizon
sector `Ω^{(a_k, b_k)}` and converges in the word metric to trivial radial holonomy, then
from a finite index `K` onward, the budget partition is locked to `a_k = b_k`. -/
theorem limit_locking_forces_budget_halving (P : ℕ → State) (a b : ℕ → ℕ)
    (hsec : ∀ k, State.inSector (a k) (b k) (P k))
    (hconv : ∀ M : ℕ, 0 < M → ∃ K : ℕ, ∀ k ≥ K, wordDist 0 (P k).radial < M) :
    ∃ K : ℕ, ∀ k ≥ K, a k = b k := by
  obtain ⟨K, hK⟩ := limit_locking_closed_orbit P hconv
  refine ⟨K, fun k hk => ?_⟩
  exact State.eq_of_inSector_of_hasPerfectCancellation (hsec k) (hK k hk).2.1

end Horizon

end ConstructiveContinuum
