/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Core.WordMetric
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stern–Brocot Additive Tree, Lossless Polar Decomposition, and Dual-Clock Gap Rigidity

File path: `ConstructiveContinuum/Core/SternBrocot.lean`

This file equips the Layer-1 `Core` substrate with constructive factorization, full-space
polar coordinates `(x, w) ↔ (d, w_SB)`, and the additive Euclidean clock `sbClock`:

1. **Fundamental Arithmetic on `PrimeVec`**: Homomorphism & injectivity of `toRat`, constructive
   factorization `ofPosNat` / `toNat`, componentwise minimum `infVec` (`gcd`), and exact linkage
   `cancelFactor x (-w) = wordLen (infVec x w)` on non-negative states.
2. **Stern–Brocot Encoding (`SBStep`, `SBWord`, `SBMat`)**: Binary words over `{L, R}`,
   unimodular matrices in `SL₂(ℕ)` (`det = 1`), top-down mediant path `sbPath`, and exact
   bijection between `SBWord` and coprime pairs `(a, b) ∈ ℕ_{>0}²`.
3. **Full-Space Lossless Polar Bijection**: Exact round-trip equivalence
   `State ≃ PrimeVec × SBWord` (`ℚ_{>0}² ≃ ℚ_{>0} × {L, R}*`) and `PrimeVec ≃ SBWord`,
   plus `L ↔ R` flip alignment with branch swap `(x, w) ↦ (w, x)` (`u ↦ u⁻¹`).
4. **Dual-Clock Archimedean Gap Rigidity**: Purely elementary proof that every `u ≠ 0` with
   `sbClock u ≤ B` obeys the tight lower bound `1 / (B + 1) ≤ |u.toRat - 1|`, eliminating
   large-prime and Diophantine pseudo-kernels under joint budget `wordLen u + sbClock u ≤ B`.
-/

@[expose] public section

namespace ConstructiveContinuum

/-! ### 1. Multiplicative Evaluation, Constructive Factorization, and `infVec` (`gcd`) -/

namespace PrimeVec

/-- Choice-free `prod_subset` on `Finset Primes`. -/
theorem prod_primes_subset {M : Type*} [CommMonoid M] {s₁ s₂ : Finset Primes}
    (h : s₁ ⊆ s₂) (f : Primes → M) (hf : ∀ p ∈ s₂, p ∉ s₁ → f p = 1) :
    s₁.prod f = s₂.prod f := by
  have hfilter : s₂.filter (fun p => p ∈ s₁) = s₁ := by
    ext p
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hp => h hp
  rw [← hfilter]
  clear h hfilter
  revert hf
  refine Finset.induction_on s₂ (by simp) ?_
  intro a t ha ih hf
  have hft : ∀ p ∈ t, p ∉ s₁ → f p = 1 := fun p hpt hpnot =>
    hf p (Finset.mem_insert_of_mem hpt) hpnot
  rw [Finset.filter_insert, Finset.prod_insert ha]
  change (if a ∈ s₁ then insert a (t.filter fun p => p ∈ s₁)
    else t.filter fun p => p ∈ s₁).prod f = f a * t.prod f
  split
  · next _ =>
    have ha_not : a ∉ t.filter (fun p => p ∈ s₁) := fun hmem =>
      ha (Finset.mem_filter.mp hmem).1
    rw [Finset.prod_insert ha_not]
    change f a * (t.filter fun p => p ∈ s₁).prod f = f a * t.prod f
    rw [ih hft]
  · next has₁ =>
    rw [hf a (Finset.mem_insert_self a t) has₁, one_mul, ih hft]

theorem toRat_eq_prod_of_subset (v : PrimeVec) (S : Finset Primes) (hS : v.support ⊆ S) :
    v.toRat = S.prod (fun p => (p.val : ℚ) ^ (v p)) := by
  apply prod_primes_subset hS
  intro p _ hpnot
  rw [not_mem_support.mp hpnot, zpow_zero]

theorem rat_zpow_pos {a : ℚ} (ha : 0 < a) (z : ℤ) : 0 < a ^ z := by
  cases z with
  | ofNat n =>
    change 0 < a ^ n
    positivity
  | negSucc n =>
    rw [zpow_negSucc]
    exact inv_pos.mpr (pow_pos ha (n + 1))

/-- Every `PrimeVec` evaluates to a strictly positive rational in `ℚ_{>0}`. -/
theorem toRat_pos (v : PrimeVec) : 0 < v.toRat := by
  unfold toRat
  refine Finset.induction_on v.support (by simp) ?_
  intro a t ha ih
  rw [Finset.prod_insert ha]
  have hap : (0 : ℚ) < (a.val : ℚ) := Nat.cast_pos.mpr a.prop.pos
  exact mul_pos (rat_zpow_pos hap (v a)) ih

theorem toRat_ne_zero (v : PrimeVec) : v.toRat ≠ 0 :=
  ne_of_gt (toRat_pos v)

/-- Multiplicative homomorphism property: `(v + w).toRat = v.toRat * w.toRat`. -/
theorem toRat_add (v w : PrimeVec) : (v + w).toRat = v.toRat * w.toRat := by
  let S := v.support ∪ w.support
  have hvS : v.support ⊆ S := Finset.subset_union_left
  have hwS : w.support ⊆ S := Finset.subset_union_right
  have hvwS : (v + w).support ⊆ S := fun p hp => (Finset.mem_filter.mp hp).1
  rw [toRat_eq_prod_of_subset (v + w) S hvwS,
      toRat_eq_prod_of_subset v S hvS,
      toRat_eq_prod_of_subset w S hwS,
      ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  have hp0 : (p.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt p.prop.pos)
  rw [add_apply]
  exact zpow_add₀ hp0 (v p) (w p)

theorem toRat_neg (v : PrimeVec) : (-v).toRat = (v.toRat)⁻¹ := by
  have hmul : v.toRat * (-v).toRat = 1 := by
    rw [← toRat_add, add_neg_cancel, toRat_zero]
  have hv0 : v.toRat ≠ 0 := toRat_ne_zero v
  calc
    (-v).toRat = 1 * (-v).toRat := (one_mul _).symm
    _ = ((v.toRat)⁻¹ * v.toRat) * (-v).toRat := by rw [inv_mul_cancel₀ hv0]
    _ = (v.toRat)⁻¹ * (v.toRat * (-v).toRat) := mul_assoc _ _ _
    _ = (v.toRat)⁻¹ * 1 := by rw [hmul]
    _ = (v.toRat)⁻¹ := mul_one _

theorem toRat_sub (v w : PrimeVec) : (v - w).toRat = v.toRat / w.toRat := by
  rw [sub_eq_add_neg, toRat_add, toRat_neg, div_eq_mul_inv]

theorem toRat_nsmul (n : ℕ) (v : PrimeVec) : (n • v).toRat = v.toRat ^ n := by
  induction n with
  | zero =>
    rw [zero_nsmul, toRat_zero, pow_zero]
  | succ m ih =>
    rw [succ_nsmul, toRat_add, ih, pow_succ]

theorem negSucc_zsmul (n : ℕ) (v : PrimeVec) :
    (Int.negSucc n) • v = -((n + 1) • v) :=
  SubNegMonoid.zsmul_neg' n v

theorem toRat_zsmul (z : ℤ) (v : PrimeVec) : (z • v).toRat = v.toRat ^ z := by
  cases z with
  | ofNat n =>
    change (n • v).toRat = v.toRat ^ (n : ℤ)
    rw [toRat_nsmul, zpow_natCast]
  | negSucc n =>
    rw [negSucc_zsmul, toRat_neg, toRat_nsmul, zpow_negSucc]

/-- Word length is strictly additive for vectors with non-negative exponents. -/
theorem wordLen_add_of_nonneg {v w : PrimeVec}
    (hv : ∀ p, 0 ≤ v p) (hw : ∀ p, 0 ≤ w p) :
    wordLen (v + w) = wordLen v + wordLen w := by
  have hcanc : cancelFactor v w = 0 := by
    unfold cancelFactor
    apply sum_primes_eq_zero_iff.mpr
    intro p _
    have hvp := hv p
    have hwp := hw p
    unfold intCancel
    split <;> omega
  have heq := wordLen_add_add_two_mul_cancelFactor v w
  rw [hcanc] at heq
  omega

/-- Natural-number evaluation of non-negative exponents `∏_{p ∈ S} p^(f p) ∈ ℕ`. -/
theorem dvd_prod_pow_primes {S : Finset Primes} {f : Primes → ℕ} {q : Primes}
    (hdvd : q.val ∣ S.prod (fun p => p.val ^ (f p))) :
    ∃ p ∈ S, p = q ∧ 0 < f p := by
  revert hdvd
  refine Finset.induction_on S ?_ ?_
  · intro h
    exfalso
    have hle := Nat.le_of_dvd Nat.one_pos h
    have hq2 := q.prop.two_le
    omega
  · intro a t _ ih hdvd
    rw [Finset.prod_insert ‹a ∉ t›] at hdvd
    rcases q.prop.dvd_mul.mp hdvd with hda | hdt
    · rcases Nat.eq_zero_or_pos (f a) with h0 | hpos
      · rw [h0, pow_zero] at hda
        exfalso
        have hle := Nat.le_of_dvd Nat.one_pos hda
        have hq2 := q.prop.two_le
        omega
      · have hqa : q.val ∣ a.val := q.prop.dvd_of_dvd_pow hda
        rcases a.prop.eq_one_or_self_of_dvd q.val hqa with h1 | heq
        · exfalso
          have hq2 := q.prop.two_le
          omega
        · refine ⟨a, Finset.mem_insert_self a t, ?_, hpos⟩
          ext
          exact heq.symm
    · obtain ⟨p, hpt, hpq, hfp⟩ := ih hdt
      exact ⟨p, Finset.mem_insert_of_mem hpt, hpq, hfp⟩

/-- Kernel triviality of `toRat`: `v.toRat = 1` implies `v = 0`. -/
theorem eq_zero_of_toRat_eq_one {v : PrimeVec} (h : v.toRat = 1) : v = 0 := by
  let S := v.support
  let fPos : Primes → ℕ := fun p => (max (v p) 0).toNat
  let fNeg : Primes → ℕ := fun p => (max (-(v p)) 0).toNat
  have hexp : ∀ p : Primes, (p.val : ℚ) ^ (v p) * (p.val : ℚ) ^ (fNeg p) =
      (p.val : ℚ) ^ (fPos p) := fun p => by
    have hp0 : (p.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt p.prop.pos)
    rw [← zpow_natCast (p.val : ℚ) (fNeg p), ← zpow_natCast (p.val : ℚ) (fPos p),
        ← zpow_add₀ hp0]
    congr 1
    dsimp only [fPos, fNeg]
    omega
  have hprod_q : (S.prod fun p => (p.val : ℚ) ^ (fNeg p)) =
      (S.prod fun p => (p.val : ℚ) ^ (fPos p)) := by
    calc
      (S.prod fun p => (p.val : ℚ) ^ (fNeg p))
        = 1 * (S.prod fun p => (p.val : ℚ) ^ (fNeg p)) := (one_mul _).symm
      _ = v.toRat * (S.prod fun p => (p.val : ℚ) ^ (fNeg p)) := by rw [h]
      _ = (S.prod fun p => (p.val : ℚ) ^ (v p)) *
            (S.prod fun p => (p.val : ℚ) ^ (fNeg p)) := by rfl
      _ = S.prod (fun p => (p.val : ℚ) ^ (v p) * (p.val : ℚ) ^ (fNeg p)) :=
            Finset.prod_mul_distrib.symm
      _ = S.prod (fun p => (p.val : ℚ) ^ (fPos p)) := by
            apply Finset.prod_congr rfl
            intro p _
            exact hexp p
  have hprod_nat : S.prod (fun p => p.val ^ (fNeg p)) =
      S.prod (fun p => p.val ^ (fPos p)) := by
    exact_mod_cast hprod_q
  ext q
  change v q = 0
  by_cases hqS : q ∈ S
  · by_contra hne
    by_cases hpos : 0 < v q
    · have hfpos : 0 < fPos q := by dsimp only [fPos]; omega
      have hdvd_rhs : q.val ∣ S.prod (fun p => p.val ^ (fPos p)) := by
        have hpow : q.val ∣ q.val ^ (fPos q) := dvd_pow_self q.val (by omega)
        exact dvd_trans hpow (Finset.dvd_prod_of_mem (fun p => p.val ^ (fPos p)) hqS)
      rw [← hprod_nat] at hdvd_rhs
      obtain ⟨_, _, rfl, hfneg⟩ := dvd_prod_pow_primes hdvd_rhs
      dsimp only [fNeg] at hfneg
      omega
    · have hfneg : 0 < fNeg q := by dsimp only [fNeg]; omega
      have hdvd_lhs : q.val ∣ S.prod (fun p => p.val ^ (fNeg p)) := by
        have hpow : q.val ∣ q.val ^ (fNeg q) := dvd_pow_self q.val (by omega)
        exact dvd_trans hpow (Finset.dvd_prod_of_mem (fun p => p.val ^ (fNeg p)) hqS)
      rw [hprod_nat] at hdvd_lhs
      obtain ⟨_, _, rfl, hfpos⟩ := dvd_prod_pow_primes hdvd_lhs
      dsimp only [fPos] at hfpos
      omega
  · exact not_mem_support.mp hqS

/-- **Exact Injectivity of `toRat`**: `PrimeVec` embeds injectively into `ℚ_{>0}`. -/
theorem toRat_injective : Function.Injective toRat := by
  intro v w hvw
  have hsub : (v - w).toRat = 1 := by
    rw [toRat_sub, hvw, div_self (toRat_ne_zero w)]
  have h0 : v - w = 0 := eq_zero_of_toRat_eq_one hsub
  ext p
  have hp : (v - w) p = 0 := by rw [h0]; rfl
  rw [sub_apply] at hp
  omega

@[simp]
theorem toRat_eq_one_iff {v : PrimeVec} : v.toRat = 1 ↔ v = 0 :=
  ⟨eq_zero_of_toRat_eq_one, fun h => by rw [h, toRat_zero]⟩

/-- Constructively factor any positive natural number `n` into its exact `PrimeVec` via `minFac`
(`0` and `1` map to `0 : PrimeVec`). 100% computable and choice-free. -/
def ofPosNat (n : ℕ) : PrimeVec :=
  if h : 2 ≤ n then
    have hp : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
    have hlt : n / n.minFac < n := Nat.div_lt_self (by omega) hp.one_lt
    single ⟨n.minFac, hp⟩ 1 + ofPosNat (n / n.minFac)
  else
    0
termination_by n
decreasing_by exact hlt

theorem ofPosNat_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1) : ofPosNat n = 0 := by
  rw [ofPosNat]
  split
  · exfalso; omega
  · rfl

@[simp]
theorem ofPosNat_zero : ofPosNat 0 = 0 :=
  ofPosNat_eq_zero_of_le_one (by omega)

@[simp]
theorem ofPosNat_one : ofPosNat 1 = 0 :=
  ofPosNat_eq_zero_of_le_one (Nat.le_refl 1)

theorem ofPosNat_step {n : ℕ} (hn : 2 ≤ n) :
    ofPosNat n =
      single ⟨n.minFac, Nat.minFac_prime (by omega)⟩ 1 +
        ofPosNat (n / n.minFac) := by
  rw [ofPosNat]
  split
  · rfl
  · exfalso; omega

theorem ofPosNat_prime (p : Primes) : ofPosNat p.val = single p 1 := by
  have hp2 : 2 ≤ p.val := p.prop.two_le
  rw [ofPosNat_step hp2]
  have hmf : p.val.minFac = p.val := p.prop.minFac_eq
  have hdiv : p.val / p.val.minFac = 1 := by
    rw [hmf, Nat.div_self p.prop.pos]
  have hp_eq : (⟨p.val.minFac, Nat.minFac_prime (by omega)⟩ : Primes) = p := by
    ext
    exact hmf
  rw [hp_eq, hdiv, ofPosNat_one, add_zero]

theorem ofPosNat_nonneg (n : ℕ) (p : Primes) : 0 ≤ ofPosNat n p := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · have hp : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
      have hlt : n / n.minFac < n := Nat.div_lt_self (by omega) hp.one_lt
      rw [ofPosNat_step hn, add_apply, single_apply]
      have ihm := ih (n / n.minFac) hlt
      split <;> omega
    · rw [ofPosNat_eq_zero_of_le_one (by omega), zero_apply]

theorem wordLen_ofPosNat_step {n : ℕ} (hn : 2 ≤ n) :
    wordLen (ofPosNat n) = 1 + wordLen (ofPosNat (n / n.minFac)) := by
  rw [ofPosNat_step hn]
  have hsingle_nonneg : ∀ q : Primes,
      0 ≤ single ⟨n.minFac, Nat.minFac_prime (by omega)⟩ 1 q := by
    intro q
    rw [single_apply]
    split <;> omega
  rw [wordLen_add_of_nonneg hsingle_nonneg (ofPosNat_nonneg _), wordLen_single]
  rfl

/-- Elementary word-length bound: `L(n) < n` for every positive integer `n ≥ 1`. -/
theorem wordLen_ofPosNat_lt {n : ℕ} (hn : 0 < n) : wordLen (ofPosNat n) < n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : 2 ≤ n
    · have hp : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
      have hp2 : 2 ≤ n.minFac := hp.two_le
      have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hdvd
      have hq_lt : n / n.minFac < n := Nat.div_lt_self hn hp.one_lt
      have hq_pos : 0 < n / n.minFac := by
        rcases Nat.eq_zero_or_pos (n / n.minFac) with h0 | hpos
        · rw [h0, Nat.mul_zero] at hmul; omega
        · exact hpos
      have ihq := ih (n / n.minFac) hq_lt hq_pos
      rw [wordLen_ofPosNat_step h2]
      have h2q : 2 * (n / n.minFac) ≤ n := by
        calc
          2 * (n / n.minFac) ≤ n.minFac * (n / n.minFac) := Nat.mul_le_mul_right _ hp2
          _ = n := hmul
      omega
    · have hn1 : n = 1 := by omega
      subst hn1
      rw [ofPosNat_one, wordLen_zero]
      omega

/-- Exact evaluation of `ofPosNat n` back to `(n : ℚ)` for `n > 0`. -/
theorem toRat_ofPosNat {n : ℕ} (hn : 0 < n) : (ofPosNat n).toRat = (n : ℚ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : 2 ≤ n
    · have hp : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
      have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hdvd
      have hq_lt : n / n.minFac < n := Nat.div_lt_self hn hp.one_lt
      have hq_pos : 0 < n / n.minFac := by
        rcases Nat.eq_zero_or_pos (n / n.minFac) with h0 | hpos
        · rw [h0, Nat.mul_zero] at hmul; omega
        · exact hpos
      rw [ofPosNat_step h2, toRat_add, toRat_single, zpow_one,
          ih (n / n.minFac) hq_lt hq_pos]
      change (n.minFac : ℚ) * ((n / n.minFac : ℕ) : ℚ) = (n : ℚ)
      exact_mod_cast hmul
    · have hn1 : n = 1 := by omega
      subst hn1
      simp [ofPosNat_one]

/-- Constructive factorization of positive rational `num / den` (`num, den > 0`) in `PrimeVec`. -/
def ofPosRatParts (num den : ℕ) : PrimeVec :=
  ofPosNat num - ofPosNat den

theorem toRat_ofPosRatParts {num den : ℕ} (hnum : 0 < num) (hden : 0 < den) :
    (ofPosRatParts num den).toRat = (num : ℚ) / (den : ℚ) := by
  unfold ofPosRatParts
  rw [toRat_sub, toRat_ofPosNat hnum, toRat_ofPosNat hden]

theorem ofPosNat_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ofPosNat (m * n) = ofPosNat m + ofPosNat n := by
  apply toRat_injective
  rw [toRat_ofPosNat (Nat.mul_pos hm hn), toRat_add,
      toRat_ofPosNat hm, toRat_ofPosNat hn]
  push_cast
  rfl

theorem ofPosNat_pow {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ofPosNat (n ^ k) = k • ofPosNat n := by
  apply toRat_injective
  rw [toRat_ofPosNat (pow_pos hn k), toRat_nsmul, toRat_ofPosNat hn]
  push_cast
  rfl

theorem ofPosNat_prime_pow (p : Primes) (k : ℕ) :
    ofPosNat (p.val ^ k) = (k : ℤ) • single p 1 := by
  rw [ofPosNat_pow p.prop.pos k, ofPosNat_prime]
  rfl

theorem ofPosRatParts_mul_left {k a b : ℕ} (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) :
    ofPosRatParts (k * a) (k * b) = ofPosRatParts a b := by
  unfold ofPosRatParts
  rw [ofPosNat_mul hk ha, ofPosNat_mul hk hb]
  ext p
  simp only [sub_apply, add_apply]
  omega

/-- Evaluate a non-negative `PrimeVec` into a positive natural number
`∏_{p ∈ v.support} p^(v p).toNat ∈ ℕ_{>0}`. -/
def toNat (v : PrimeVec) : ℕ :=
  v.support.prod fun p => p.val ^ (v p).toNat

@[simp]
theorem toNat_zero : (0 : PrimeVec).toNat = 1 := by
  simp [toNat]

theorem toNat_pos (v : PrimeVec) : 0 < v.toNat := by
  unfold toNat
  refine Finset.induction_on v.support (by simp) ?_
  intro a _ ha ih
  rw [Finset.prod_insert ha]
  exact Nat.mul_pos (pow_pos a.prop.pos _) ih

theorem cast_toNat_eq_toRat {v : PrimeVec} (hv : ∀ p, 0 ≤ v p) :
    (v.toNat : ℚ) = v.toRat := by
  unfold toNat toRat
  let fNat : Primes → ℕ := fun p => p.val ^ (v p).toNat
  let fRat : Primes → ℚ := fun p => (p.val : ℚ) ^ (v p)
  change ((v.support.prod fNat : ℕ) : ℚ) = v.support.prod fRat
  refine Finset.induction_on v.support (by simp) ?_
  intro a _ ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul, ih]
  congr 1
  change ((a.val ^ (v a).toNat : ℕ) : ℚ) = (a.val : ℚ) ^ (v a)
  rw [Nat.cast_pow, ← zpow_natCast]
  congr 1
  have hva := hv a
  omega

/-- Exact round-trip `ofPosNat v.toNat = v` for every non-negative `PrimeVec`. -/
theorem ofPosNat_toNat {v : PrimeVec} (hv : ∀ p, 0 ≤ v p) :
    ofPosNat v.toNat = v := by
  apply toRat_injective
  rw [toRat_ofPosNat (toNat_pos v), cast_toNat_eq_toRat hv]

/-- Exact round-trip `(ofPosNat n).toNat = n` for every positive integer `n > 0`. -/
theorem toNat_ofPosNat {n : ℕ} (hn : 0 < n) : (ofPosNat n).toNat = n := by
  have hq : ((ofPosNat n).toNat : ℚ) = (n : ℚ) := by
    rw [cast_toNat_eq_toRat (ofPosNat_nonneg n), toRat_ofPosNat hn]
  exact_mod_cast hq

theorem dvd_toNat_of_pos {v : PrimeVec} {p : Primes} (hp : 0 < v p) :
    p.val ∣ v.toNat := by
  have hmem : p ∈ v.support := mem_support.mpr (by omega)
  have hpow : p.val ∣ p.val ^ (v p).toNat := dvd_pow_self p.val (by omega)
  exact dvd_trans hpow (Finset.dvd_prod_of_mem (fun q => q.val ^ (v q).toNat) hmem)

/-- Componentwise minimum `min (x p) (w p)` on `PrimeVec` (lattice infimum / rational `gcd`). -/
def infVec (x w : PrimeVec) : PrimeVec where
  support := (x.support ∪ w.support).filter (fun p => min (x p) (w p) ≠ 0)
  toFun := fun p => min (x p) (w p)
  mem_support_iff := fun p => by
    simp only [Finset.mem_filter, Finset.mem_union, ne_eq, and_iff_right_iff_imp]
    intro hmin
    by_cases hx : x p = 0
    · right
      rw [mem_support]
      intro hw
      have hz : min (x p) (w p) = 0 := by omega
      exact hmin hz
    · left
      exact mem_support.mpr hx

@[simp]
theorem infVec_apply (x w : PrimeVec) (p : Primes) :
    infVec x w p = min (x p) (w p) := rfl

theorem infVec_comm (x w : PrimeVec) : infVec x w = infVec w x :=
  ext fun p => min_comm (x p) (w p)

theorem infVec_add_left (d x w : PrimeVec) :
    infVec (d + x) (d + w) = d + infVec x w :=
  ext fun p => by
    simp only [infVec_apply, add_apply]
    omega

theorem sub_infVec_nonneg_left (x w : PrimeVec) (p : Primes) :
    0 ≤ (x - infVec x w) p := by
  rw [sub_apply, infVec_apply]
  omega

theorem sub_infVec_nonneg_right (x w : PrimeVec) (p : Primes) :
    0 ≤ (w - infVec x w) p := by
  rw [sub_apply, infVec_apply]
  omega

theorem sub_infVec_disjoint (x w : PrimeVec) (p : Primes) :
    (x - infVec x w) p = 0 ∨ (w - infVec x w) p = 0 := by
  rw [sub_apply, sub_apply, infVec_apply]
  omega

/-- Disjoint non-negative `PrimeVec`s evaluate to coprime positive natural numbers. -/
theorem coprime_toNat_of_disjoint {u v : PrimeVec}
    (hdisj : ∀ p, u p = 0 ∨ v p = 0) :
    Nat.Coprime u.toNat v.toNat := by
  unfold Nat.Coprime
  let g := Nat.gcd u.toNat v.toNat
  change g = 1
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left v.toNat (toNat_pos u)
  by_contra hne
  have hg2 : 2 ≤ g := by omega
  let q : Primes := ⟨g.minFac, Nat.minFac_prime (by omega)⟩
  have hqu : q.val ∣ u.toNat := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left _ _)
  have hqv : q.val ∣ v.toNat := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right _ _)
  obtain ⟨_, _, rfl, hupos⟩ := dvd_prod_pow_primes hqu
  obtain ⟨_, _, rfl, hvpos⟩ := dvd_prod_pow_primes hqv
  rcases hdisj q with hu0 | hv0
  · simp [hu0] at hupos
  · simp [hv0] at hvpos

/-- Coprime positive natural numbers have zero `infVec` (`gcd = 1`). -/
theorem infVec_ofPosNat_eq_zero_of_coprime {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    infVec (ofPosNat a) (ofPosNat b) = 0 := by
  ext p
  simp only [infVec_apply, zero_apply]
  have ha0 := ofPosNat_nonneg a p
  have hb0 := ofPosNat_nonneg b p
  by_contra hne
  have hap : 0 < ofPosNat a p := by omega
  have hbp : 0 < ofPosNat b p := by omega
  have hdvd_a : p.val ∣ a := by
    rw [← toNat_ofPosNat ha]
    exact dvd_toNat_of_pos hap
  have hdvd_b : p.val ∣ b := by
    rw [← toNat_ofPosNat hb]
    exact dvd_toNat_of_pos hbp
  have hdvd_one : p.val ∣ 1 := by
    have hdvd_gcd : p.val ∣ Nat.gcd a b := Nat.dvd_gcd hdvd_a hdvd_b
    unfold Nat.Coprime at hcop
    rwa [hcop] at hdvd_gcd
  have hle := Nat.le_of_dvd Nat.one_pos hdvd_one
  have hp2 := p.prop.two_le
  omega

/-- Exact identity: `infVec (ofPosNat a) (ofPosNat b) = ofPosNat (Nat.gcd a b)` for `a, b > 0`. -/
theorem infVec_ofPosNat_eq_gcd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    infVec (ofPosNat a) (ofPosNat b) = ofPosNat (Nat.gcd a b) := by
  let g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hmul_a : g * (a / g) = a := Nat.mul_div_cancel' hga
  have hmul_b : g * (b / g) = b := Nat.mul_div_cancel' hgb
  have hqa_pos : 0 < a / g := by
    rcases Nat.eq_zero_or_pos (a / g) with h0 | hp
    · rw [h0, Nat.mul_zero] at hmul_a; omega
    · exact hp
  have hqb_pos : 0 < b / g := by
    rcases Nat.eq_zero_or_pos (b / g) with h0 | hp
    · rw [h0, Nat.mul_zero] at hmul_b; omega
    · exact hp
  have hcop : Nat.Coprime (a / g) (b / g) := by
    unfold Nat.Coprime
    let d := Nat.gcd (a / g) (b / g)
    change d = 1
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ hqa_pos
    have hgd_a : g * d ∣ a := by
      rw [← hmul_a]
      exact Nat.mul_dvd_mul_left g (Nat.gcd_dvd_left _ _)
    have hgd_b : g * d ∣ b := by
      rw [← hmul_b]
      exact Nat.mul_dvd_mul_left g (Nat.gcd_dvd_right _ _)
    have hgd_g : g * d ∣ g := Nat.dvd_gcd hgd_a hgd_b
    have hle : g * d ≤ g * 1 := by
      rw [Nat.mul_one]
      exact Nat.le_of_dvd hg_pos hgd_g
    have hd_le : d ≤ 1 := Nat.le_of_mul_le_mul_left hle hg_pos
    omega
  calc
    infVec (ofPosNat a) (ofPosNat b)
      = infVec (ofPosNat (g * (a / g))) (ofPosNat (g * (b / g))) := by rw [hmul_a, hmul_b]
    _ = infVec (ofPosNat g + ofPosNat (a / g)) (ofPosNat g + ofPosNat (b / g)) := by
          rw [ofPosNat_mul hg_pos hqa_pos, ofPosNat_mul hg_pos hqb_pos]
    _ = ofPosNat g + infVec (ofPosNat (a / g)) (ofPosNat (b / g)) := infVec_add_left _ _ _
    _ = ofPosNat g + 0 := by rw [infVec_ofPosNat_eq_zero_of_coprime hqa_pos hqb_pos hcop]
    _ = ofPosNat g := add_zero _

/-- **Gromov Cancellation vs. `infVec` (`gcd`)**:
For non-negative `x, w : PrimeVec`, `C(x, -w) = L(infVec x w)`. -/
theorem cancelFactor_neg_eq_wordLen_infVec {x w : PrimeVec}
    (hx : ∀ p, 0 ≤ x p) (hw : ∀ p, 0 ≤ w p) :
    cancelFactor x (-w) = wordLen (infVec x w) := by
  let S := x.support ∪ w.support
  have hneg : (-w).support = w.support := rfl
  have hinfS : (infVec x w).support ⊆ S := fun p hp => (Finset.mem_filter.mp hp).1
  unfold cancelFactor
  rw [hneg, wordLen_eq_sum_of_subset (infVec x w) S hinfS]
  apply Finset.sum_congr rfl
  intro p _
  have hxp := hx p
  have hwp := hw p
  rw [neg_apply, infVec_apply]
  unfold intCancel
  split <;> omega

/-- Coprimality of `a, b > 0` is equivalent to zero ratio cancellation `C(a, b⁻¹) = 0`. -/
theorem coprime_iff_cancelFactor_neg_eq_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Nat.Coprime a b ↔ cancelFactor (ofPosNat a) (-ofPosNat b) = 0 := by
  rw [cancelFactor_neg_eq_wordLen_infVec (ofPosNat_nonneg a) (ofPosNat_nonneg b),
      infVec_ofPosNat_eq_gcd ha hb, wordLen_eq_zero_iff]
  constructor
  · intro hcop
    unfold Nat.Coprime at hcop
    rw [hcop, ofPosNat_one]
  · intro hz
    have h1 : (ofPosNat (Nat.gcd a b)).toNat = (0 : PrimeVec).toNat := by rw [hz]
    rw [toNat_ofPosNat (Nat.gcd_pos_of_pos_left b ha), toNat_zero] at h1
    exact h1

/-- Full characterization of primitive pairs `infVec x w = 0` on arbitrary `PrimeVec`s. -/
theorem infVec_eq_zero_iff {x w : PrimeVec} :
    infVec x w = 0 ↔
      (∀ p, 0 ≤ x p) ∧ (∀ p, 0 ≤ w p) ∧ cancelFactor x (-w) = 0 := by
  constructor
  · intro h0
    have hmin : ∀ p, min (x p) (w p) = 0 := fun p => by
      have hp : infVec x w p = 0 := by rw [h0]; rfl
      exact hp
    have hx : ∀ p, 0 ≤ x p := fun p => by have := hmin p; omega
    have hw : ∀ p, 0 ≤ w p := fun p => by have := hmin p; omega
    refine ⟨hx, hw, ?_⟩
    rw [cancelFactor_neg_eq_wordLen_infVec hx hw, h0, wordLen_zero]
  · rintro ⟨hx, hw, hcanc⟩
    rw [cancelFactor_neg_eq_wordLen_infVec hx hw, wordLen_eq_zero_iff] at hcanc
    exact hcanc

end PrimeVec

/-! ### 2. Stern–Brocot Tree Encoding (`SBStep`, `SBWord`, `SBMat`) -/

/-- Elementary direction step in the Stern–Brocot binary tree (`L` < 1, `R` > 1). -/
inductive SBStep : Type
  | L : SBStep
  | R : SBStep
  deriving DecidableEq, Repr

/-- Binary path word in `{L, R}*` addressing a unique node of the Stern–Brocot tree. -/
abbrev SBWord : Type := List SBStep

namespace SternBrocot

/-- Flip a single Stern–Brocot step `L ↔ R` (corresponding to inversion `u ↦ u⁻¹`). -/
def flipStep : SBStep → SBStep
  | .L => .R
  | .R => .L

@[simp]
theorem flipStep_flipStep (s : SBStep) : flipStep (flipStep s) = s := by
  cases s <;> rfl

/-- Bitwise `L ↔ R` flip of a `SBWord`. -/
def flipWord (w : SBWord) : SBWord :=
  w.map flipStep

@[simp]
theorem flipWord_nil : flipWord [] = [] := rfl

@[simp]
theorem flipWord_cons (s : SBStep) (ws : SBWord) :
    flipWord (s :: ws) = flipStep s :: flipWord ws := rfl

@[simp]
theorem flipWord_flipWord (w : SBWord) : flipWord (flipWord w) = w := by
  induction w with
  | nil => rfl
  | cons s ws ih => simp [ih]

@[simp]
theorem length_flipWord (w : SBWord) : (flipWord w).length = w.length :=
  List.length_map _

/-- Additive depth clock `d_SB(w) = |w|` on `SBWord`. -/
def wordDepth (w : SBWord) : ℕ := w.length

private theorem dvd_of_dvd_add_left {d a b : ℕ} (hda : d ∣ a) (hdab : d ∣ a + b) : d ∣ b := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp only [zero_dvd_iff] at hda hdab ⊢
    omega
  · rcases hda with ⟨k, rfl⟩
    rcases hdab with ⟨m, hm⟩
    have hkm : k ≤ m := by
      by_contra hlt
      have : d * m < d * k := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pos_of_ne_zero hd0)
      omega
    refine ⟨m - k, ?_⟩
    rw [Nat.mul_sub]
    omega

theorem gcd_add_self_right (a b : ℕ) : Nat.gcd a (a + b) = Nat.gcd a b := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left a (a + b)) ?_
    exact dvd_of_dvd_add_left (Nat.gcd_dvd_left a (a + b)) (Nat.gcd_dvd_right a (a + b))
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left a b) ?_
    exact Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)

theorem gcd_add_self_left (a b : ℕ) : Nat.gcd (a + b) b = Nat.gcd a b := by
  rw [Nat.gcd_comm (a + b) b, Nat.add_comm a b, gcd_add_self_right, Nat.gcd_comm b a]

theorem gcd_sub_right {a b : ℕ} (hab : a ≤ b) : Nat.gcd a (b - a) = Nat.gcd a b := by
  have h : a + (b - a) = b := by omega
  calc
    Nat.gcd a (b - a) = Nat.gcd a (a + (b - a)) := (gcd_add_self_right a (b - a)).symm
    _ = Nat.gcd a b := by rw [h]

theorem gcd_sub_left {a b : ℕ} (hba : b ≤ a) : Nat.gcd (a - b) b = Nat.gcd a b := by
  have h : (a - b) + b = a := by omega
  calc
    Nat.gcd (a - b) b = Nat.gcd ((a - b) + b) b := (gcd_add_self_left (a - b) b).symm
    _ = Nat.gcd a b := by rw [h]

/-- Evaluate a `SBWord` into its primitive positive integer pair `(a, b) ∈ ℕ_{>0}²`. -/
def evalPair : SBWord → ℕ × ℕ
  | [] => (1, 1)
  | .L :: ws =>
    let p := evalPair ws
    (p.1, p.1 + p.2)
  | .R :: ws =>
    let p := evalPair ws
    (p.1 + p.2, p.2)

@[simp]
theorem evalPair_nil : evalPair [] = (1, 1) := rfl

@[simp]
theorem evalPair_cons_L (ws : SBWord) :
    evalPair (.L :: ws) = ((evalPair ws).1, (evalPair ws).1 + (evalPair ws).2) := rfl

@[simp]
theorem evalPair_cons_R (ws : SBWord) :
    evalPair (.R :: ws) = ((evalPair ws).1 + (evalPair ws).2, (evalPair ws).2) := rfl

theorem evalPair_pos (w : SBWord) : 0 < (evalPair w).1 ∧ 0 < (evalPair w).2 := by
  induction w with
  | nil => decide
  | cons s ws ih =>
    cases s <;> dsimp [evalPair] <;> omega

theorem evalPair_coprime (w : SBWord) : Nat.Coprime (evalPair w).1 (evalPair w).2 := by
  induction w with
  | nil => decide
  | cons s ws ih =>
    cases s with
    | L =>
      dsimp [evalPair]
      unfold Nat.Coprime at ih ⊢
      rw [gcd_add_self_right]
      exact ih
    | R =>
      dsimp [evalPair]
      unfold Nat.Coprime at ih ⊢
      rw [gcd_add_self_left]
      exact ih

/-- **Single-Step Prime Orthogonal Extinction**:
At any primitive pair `(a, b)`, the mediant sum `a + b` has prime support strictly disjoint
from both `a` and `b`. -/
theorem orthog_infVec_mediant {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    PrimeVec.infVec (PrimeVec.ofPosNat (a + b)) (PrimeVec.ofPosNat a) = 0 ∧
      PrimeVec.infVec (PrimeVec.ofPosNat (a + b)) (PrimeVec.ofPosNat b) = 0 := by
  have hcop_a : Nat.Coprime (a + b) a := by
    unfold Nat.Coprime at hcop ⊢
    rw [Nat.add_comm, gcd_add_self_left, Nat.gcd_comm]
    exact hcop
  have hcop_b : Nat.Coprime (a + b) b := by
    unfold Nat.Coprime at hcop ⊢
    rw [gcd_add_self_left]
    exact hcop
  exact ⟨PrimeVec.infVec_ofPosNat_eq_zero_of_coprime (by omega) ha hcop_a,
         PrimeVec.infVec_ofPosNat_eq_zero_of_coprime (by omega) hb hcop_b⟩

/-- Flipping `L ↔ R` swaps the evaluated branch components `(a, b) ↦ (b, a)`. -/
theorem evalPair_flipWord (w : SBWord) :
    evalPair (flipWord w) = ((evalPair w).2, (evalPair w).1) := by
  induction w with
  | nil => rfl
  | cons s ws ih =>
    cases s with
    | L =>
      simp only [flipWord_cons, flipStep, evalPair_cons_R, evalPair_cons_L, ih]
      exact Prod.ext (Nat.add_comm _ _) rfl
    | R =>
      simp only [flipWord_cons, flipStep, evalPair_cons_L, evalPair_cons_R, ih]
      exact Prod.ext rfl (Nat.add_comm _ _)

/-- Constructive Euclidean subtraction encoding `(a, b) ∈ ℕ_{>0}²` into a `SBWord`. -/
def pairToWord (a b : ℕ) : SBWord :=
  if _ : a = 0 ∨ b = 0 then
    []
  else if _ : a < b then
    .L :: pairToWord a (b - a)
  else if _ : b < a then
    .R :: pairToWord (a - b) b
  else
    []
termination_by a + b
decreasing_by
  · omega
  · omega

@[simp]
theorem pairToWord_zero_left (b : ℕ) : pairToWord 0 b = [] := by
  rw [pairToWord, dite_eq_left (Or.inl rfl)]

@[simp]
theorem pairToWord_zero_right (a : ℕ) : pairToWord a 0 = [] := by
  rw [pairToWord, dite_eq_left (Or.inr rfl)]

@[simp]
theorem pairToWord_self (a : ℕ) : pairToWord a a = [] := by
  rw [pairToWord]
  simp

theorem pairToWord_lt {a b : ℕ} (ha : 0 < a) (hlt : a < b) :
    pairToWord a b = .L :: pairToWord a (b - a) := by
  rw [pairToWord, dite_eq_right (by omega), dite_eq_left hlt]

theorem pairToWord_gt {a b : ℕ} (hb : 0 < b) (hgt : b < a) :
    pairToWord a b = .R :: pairToWord (a - b) b := by
  rw [pairToWord, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hgt]

/-- Exact left inverse: `pairToWord` recovers `w` from `evalPair w`. -/
@[simp]
theorem pairToWord_evalPair (w : SBWord) :
    pairToWord (evalPair w).1 (evalPair w).2 = w := by
  induction w with
  | nil => exact pairToWord_self 1
  | cons s ws ih =>
    have ⟨ha, hb⟩ := evalPair_pos ws
    cases s with
    | L =>
      dsimp only [evalPair]
      rw [pairToWord_lt ha (by omega)]
      have hsub : (evalPair ws).1 + (evalPair ws).2 - (evalPair ws).1 = (evalPair ws).2 := by omega
      rw [hsub, ih]
    | R =>
      dsimp only [evalPair]
      rw [pairToWord_gt hb (by omega)]
      have hsub : (evalPair ws).1 + (evalPair ws).2 - (evalPair ws).2 = (evalPair ws).1 := by omega
      rw [hsub, ih]

/-- Exact right inverse: `evalPair (pairToWord a b) = (a, b)` for all coprime `a, b > 0`. -/
theorem evalPair_pairToWord {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    evalPair (pairToWord a b) = (a, b) := by
  have hmain : ∀ s x y : ℕ, x + y = s → 0 < x → 0 < y → Nat.Coprime x y →
      evalPair (pairToWord x y) = (x, y) := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro x y hs hx hy hxy
      by_cases hlt : x < y
      · rw [pairToWord_lt hx hlt]
        have hcop' : Nat.Coprime x (y - x) := by
          unfold Nat.Coprime at hxy ⊢
          rw [gcd_sub_right (le_of_lt hlt)]
          exact hxy
        have ih_step := ih y (by omega) x (y - x) (by omega) hx (by omega) hcop'
        dsimp only [evalPair]
        rw [ih_step]
        exact Prod.ext rfl (by omega)
      · by_cases hgt : y < x
        · rw [pairToWord_gt hy hgt]
          have hcop' : Nat.Coprime (x - y) y := by
            unfold Nat.Coprime at hxy ⊢
            rw [gcd_sub_left (le_of_lt hgt)]
            exact hxy
          have ih_step := ih x (by omega) (x - y) y (by omega) (by omega) hy hcop'
          dsimp only [evalPair]
          rw [ih_step]
          exact Prod.ext (by omega) rfl
        · have heq : x = y := by omega
          subst heq
          rw [pairToWord_self]
          have hx1 : x = 1 := by
            unfold Nat.Coprime at hxy
            rwa [Nat.gcd_self] at hxy
          subst hx1
          rfl
  exact hmain (a + b) a b rfl ha hb hcop

theorem evalPair_injective : Function.Injective evalPair := by
  intro w₁ w₂ h
  have h1 := pairToWord_evalPair w₁
  have h2 := pairToWord_evalPair w₂
  rw [h] at h1
  exact h1.symm.trans h2

/-- Scale invariance of Euclidean subtraction: `pairToWord (k * a) (k * b) = pairToWord a b`
for `k > 0`. -/
theorem pairToWord_mul_left {k a b : ℕ} (hk : 0 < k) :
    pairToWord (k * a) (k * b) = pairToWord a b := by
  have hmain : ∀ s x y : ℕ, x + y = s → pairToWord (k * x) (k * y) = pairToWord x y := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro x y hs
      by_cases h0 : x = 0 ∨ y = 0
      · rcases h0 with rfl | rfl
        · rw [Nat.mul_zero, pairToWord, pairToWord]; simp
        · rw [Nat.mul_zero, pairToWord, pairToWord]; simp
      · have hx : 0 < x := by omega
        have hy : 0 < y := by omega
        by_cases hlt : x < y
        · have hklt : k * x < k * y := Nat.mul_lt_mul_of_pos_left hlt hk
          rw [pairToWord_lt (Nat.mul_pos hk hx) hklt, pairToWord_lt hx hlt,
              ← Nat.mul_sub_left_distrib, ih y (by omega) x (y - x) (by omega)]
        · by_cases hgt : y < x
          · have hkgt : k * y < k * x := Nat.mul_lt_mul_of_pos_left hgt hk
            rw [pairToWord_gt (Nat.mul_pos hk hy) hkgt, pairToWord_gt hy hgt,
                ← Nat.mul_sub_left_distrib, ih x (by omega) (x - y) y (by omega)]
          · have heq : x = y := by omega
            subst heq
            rw [pairToWord_self, pairToWord_self]
  exact hmain (a + b) a b rfl

theorem pairToWord_swap {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    pairToWord b a = flipWord (pairToWord a b) := by
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hmul_a : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hmul_b : g * (b / g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hqa : 0 < a / g := by
    rcases Nat.eq_zero_or_pos (a / g) with h0 | hp
    · rw [h0, Nat.mul_zero] at hmul_a; omega
    · exact hp
  have hqb : 0 < b / g := by
    rcases Nat.eq_zero_or_pos (b / g) with h0 | hp
    · rw [h0, Nat.mul_zero] at hmul_b; omega
    · exact hp
  have hcop : Nat.Coprime (a / g) (b / g) := by
    have hinf : PrimeVec.infVec (PrimeVec.ofPosNat (g * (a / g)))
        (PrimeVec.ofPosNat (g * (b / g))) = PrimeVec.ofPosNat g := by
      rw [hmul_a, hmul_b]
      exact PrimeVec.infVec_ofPosNat_eq_gcd ha hb
    rw [PrimeVec.ofPosNat_mul hg hqa, PrimeVec.ofPosNat_mul hg hqb,
        PrimeVec.infVec_add_left] at hinf
    have hinf0 : PrimeVec.infVec (PrimeVec.ofPosNat (a / g)) (PrimeVec.ofPosNat (b / g)) = 0 := by
      ext p
      have hp : (PrimeVec.ofPosNat g +
          PrimeVec.infVec (PrimeVec.ofPosNat (a / g)) (PrimeVec.ofPosNat (b / g))) p =
          PrimeVec.ofPosNat g p := by rw [hinf]
      rw [PrimeVec.add_apply] at hp
      change PrimeVec.infVec _ _ p = 0
      omega
    rw [PrimeVec.coprime_iff_cancelFactor_neg_eq_zero hqa hqb,
        PrimeVec.cancelFactor_neg_eq_wordLen_infVec
          (PrimeVec.ofPosNat_nonneg _) (PrimeVec.ofPosNat_nonneg _),
        hinf0, PrimeVec.wordLen_zero]
  have hcop_swap : Nat.Coprime (b / g) (a / g) := by
    unfold Nat.Coprime at hcop ⊢
    rwa [Nat.gcd_comm]
  rw [← hmul_a, ← hmul_b, pairToWord_mul_left hg, pairToWord_mul_left hg]
  apply evalPair_injective
  rw [evalPair_pairToWord hqb hqa hcop_swap, evalPair_flipWord,
      evalPair_pairToWord hqa hqb hcop]

/-! ### 3. Unimodular Matrices `SBMat ∈ SL₂(ℕ)` and Top-Down Tree Paths -/

/-- Unimodular `2 × 2` matrix `[[pR, pL], [qR, qL]]` representing the Stern–Brocot sector
`[pL / qL, pR / qR]` with mediant `(pR + pL, qR + qL)`. -/
@[ext]
structure SBMat where
  pR : ℕ
  pL : ℕ
  qR : ℕ
  qL : ℕ
  deriving DecidableEq, Repr

namespace SBMat

/-- Identity matrix `[[1, 0], [0, 1]]` at the root `1 / 1`. -/
def id : SBMat := ⟨1, 0, 0, 1⟩

/-- Elementary parabolic shear generators `L = [[1, 0], [1, 1]]` and `R = [[1, 1], [0, 1]]`. -/
def ofStep : SBStep → SBMat
  | .L => ⟨1, 0, 1, 1⟩
  | .R => ⟨1, 1, 0, 1⟩

/-- Matrix multiplication in `Mat₂(ℕ)`. -/
def mul (M N : SBMat) : SBMat where
  pR := M.pR * N.pR + M.pL * N.qR
  pL := M.pR * N.pL + M.pL * N.qL
  qR := M.qR * N.pR + M.qL * N.qR
  qL := M.qR * N.pL + M.qL * N.qL

theorem mul_assoc (A B C : SBMat) : (A.mul B).mul C = A.mul (B.mul C) := by
  ext <;> dsimp [mul] <;> ring

@[simp]
theorem id_mul (M : SBMat) : id.mul M = M := by
  ext <;> simp [id, mul]

@[simp]
theorem mul_id (M : SBMat) : M.mul id = M := by
  ext <;> simp [id, mul]

/-- Subtraction-free unimodularity predicate `pR * qL = pL * qR + 1` (`det M = +1`). -/
def IsUnimodular (M : SBMat) : Prop :=
  M.pR * M.qL = M.pL * M.qR + 1

theorem isUnimodular_id : id.IsUnimodular := rfl

theorem isUnimodular_ofStep (s : SBStep) : (ofStep s).IsUnimodular := by
  cases s <;> rfl

theorem isUnimodular_mul {M N : SBMat} (hM : M.IsUnimodular) (hN : N.IsUnimodular) :
    (M.mul N).IsUnimodular := by
  unfold IsUnimodular mul at *
  have hMz : (M.pR : ℤ) * M.qL - M.pL * M.qR = 1 := by
    have : (M.pR : ℤ) * M.qL = M.pL * M.qR + 1 := by exact_mod_cast hM
    linarith
  have hNz : (N.pR : ℤ) * N.qL - N.pL * N.qR = 1 := by
    have : (N.pR : ℤ) * N.qL = N.pL * N.qR + 1 := by exact_mod_cast hN
    linarith
  have hprod : (((M.pR * N.pR + M.pL * N.qR) * (M.qR * N.pL + M.qL * N.qL) : ℕ) : ℤ) =
      (((M.pR * N.pL + M.pL * N.qL) * (M.qR * N.pR + M.qL * N.qR) + 1 : ℕ) : ℤ) := by
    push_cast
    calc
      ((M.pR : ℤ) * N.pR + M.pL * N.qR) * (M.qR * N.pL + M.qL * N.qL)
        = (M.pR * N.pL + M.pL * N.qL) * (M.qR * N.pR + M.qL * N.qR) +
            ((M.pR : ℤ) * M.qL - M.pL * M.qR) * ((N.pR : ℤ) * N.qL - N.pL * N.qR) := by ring
      _ = (M.pR * N.pL + M.pL * N.qL) * (M.qR * N.pR + M.qL * N.qR) + 1 * 1 := by rw [hMz, hNz]
      _ = (M.pR * N.pL + M.pL * N.qL) * (M.qR * N.pR + M.qL * N.qR) + 1 := by ring
  exact_mod_cast hprod

/-- Action of `M` on a column vector `(a, b) ∈ ℕ × ℕ`. -/
def act (M : SBMat) (v : ℕ × ℕ) : ℕ × ℕ :=
  (M.pR * v.1 + M.pL * v.2, M.qR * v.1 + M.qL * v.2)

theorem act_mul (M N : SBMat) (v : ℕ × ℕ) : (M.mul N).act v = M.act (N.act v) := by
  dsimp [act, mul]
  exact Prod.ext (by ring) (by ring)

/-- Mediant node `M · (1, 1) = (pR + pL, qR + qL)`. -/
def mediant (M : SBMat) : ℕ × ℕ :=
  (M.pR + M.pL, M.qR + M.qL)

theorem mediant_eq_act_one (M : SBMat) : M.mediant = M.act (1, 1) := by
  dsimp [mediant, act]
  exact Prod.ext (by omega) (by omega)

end SBMat

/-- Matrix evaluation of a `SBWord` in `SL₂(ℕ)`. -/
def wordMat : SBWord → SBMat
  | [] => SBMat.id
  | s :: ws => (SBMat.ofStep s).mul (wordMat ws)

theorem isUnimodular_wordMat (w : SBWord) : (wordMat w).IsUnimodular := by
  induction w with
  | nil => exact SBMat.isUnimodular_id
  | cons s ws ih => exact SBMat.isUnimodular_mul (SBMat.isUnimodular_ofStep s) ih

/-- Exact integer determinant `det (wordMat w) = +1` for every `w : SBWord`. -/
theorem det_wordMat_eq_one (w : SBWord) :
    ((wordMat w).pR : ℤ) * (wordMat w).qL - ((wordMat w).pL : ℤ) * (wordMat w).qR = 1 := by
  have h : ((wordMat w).pR : ℤ) * (wordMat w).qL = (wordMat w).pL * (wordMat w).qR + 1 := by
    exact_mod_cast isUnimodular_wordMat w
  linarith

/-- Mediant of `wordMat w` coincides identically with `evalPair w`. -/
theorem mediant_wordMat_eq_evalPair (w : SBWord) :
    (wordMat w).mediant = evalPair w := by
  rw [SBMat.mediant_eq_act_one]
  induction w with
  | nil => rfl
  | cons s ws ih =>
    dsimp only [wordMat]
    rw [SBMat.act_mul, ih]
    cases s <;> dsimp [SBMat.ofStep, SBMat.act, evalPair] <;>
      exact Prod.ext (by omega) (by omega)

/-- Auxiliary top-down Stern–Brocot path accumulator starting from matrix `M`. -/
def sbPathAux (M : SBMat) : SBWord → List (ℕ × ℕ)
  | [] => [M.mediant]
  | s :: ws => M.mediant :: sbPathAux (M.mul (SBMat.ofStep s)) ws

/-- Top-down Stern–Brocot path from root `(1, 1)` to `evalPair w` (length `w.length + 1`). -/
def sbPath (w : SBWord) : List (ℕ × ℕ) :=
  sbPathAux SBMat.id w

theorem length_sbPathAux (M : SBMat) (w : SBWord) :
    (sbPathAux M w).length = w.length + 1 := by
  induction w generalizing M with
  | nil => rfl
  | cons s ws ih => simp [sbPathAux, ih]

@[simp]
theorem length_sbPath (w : SBWord) : (sbPath w).length = w.length + 1 :=
  length_sbPathAux SBMat.id w

theorem getLast?_sbPathAux (M : SBMat) (w : SBWord) :
    (sbPathAux M w).getLast? = some (M.mul (wordMat w)).mediant := by
  induction w generalizing M with
  | nil =>
    simp [sbPathAux, wordMat]
  | cons s ws ih =>
    have hne : sbPathAux (M.mul (SBMat.ofStep s)) ws ≠ [] := by
      cases ws <;> simp [sbPathAux]
    rw [sbPathAux, List.getLast?_cons_of_ne_nil hne, ih, SBMat.mul_assoc]
    rfl

theorem getLast?_sbPath (w : SBWord) : (sbPath w).getLast? = some (evalPair w) := by
  unfold sbPath
  rw [getLast?_sbPathAux, SBMat.id_mul, mediant_wordMat_eq_evalPair]

/-! ### 4. Full-Space Lossless Polar Bijection & `L ↔ R` Symmetry Alignment -/

/-- Encode any 2D `PrimeVec.State` `(x, w) ∈ ℚ_{>0}²` into polar coordinates `(d, w_SB)`,
where `d = infVec x w` is the common prime-power factor and `w_SB` is the Stern–Brocot word. -/
def toPolar (P : PrimeVec.State) : PrimeVec × SBWord :=
  let d := PrimeVec.infVec P.x P.w
  (d, pairToWord (P.x - d).toNat (P.w - d).toNat)

/-- Reconstruct a 2D `PrimeVec.State` `(x, w)` from polar coordinates `(d, w_SB)`. -/
def fromPolar (polar : PrimeVec × SBWord) : PrimeVec.State :=
  let p := evalPair polar.2
  ⟨polar.1 + PrimeVec.ofPosNat p.1, polar.1 + PrimeVec.ofPosNat p.2⟩

/-- **Polar Round-Trip I**: `fromPolar (toPolar P) = P` for every `P ∈ ℚ_{>0}²`. -/
@[simp]
theorem fromPolar_toPolar (P : PrimeVec.State) : fromPolar (toPolar P) = P := by
  unfold toPolar fromPolar
  dsimp only
  set d := PrimeVec.infVec P.x P.w
  have hx0 : ∀ q, 0 ≤ (P.x - d) q := PrimeVec.sub_infVec_nonneg_left P.x P.w
  have hw0 : ∀ q, 0 ≤ (P.w - d) q := PrimeVec.sub_infVec_nonneg_right P.x P.w
  have hcop : Nat.Coprime (P.x - d).toNat (P.w - d).toNat :=
    PrimeVec.coprime_toNat_of_disjoint (PrimeVec.sub_infVec_disjoint P.x P.w)
  rw [evalPair_pairToWord (PrimeVec.toNat_pos _) (PrimeVec.toNat_pos _) hcop]
  dsimp only
  rw [PrimeVec.ofPosNat_toNat hx0, PrimeVec.ofPosNat_toNat hw0]
  ext p <;> simp only [PrimeVec.add_apply, PrimeVec.sub_apply] <;> omega

/-- **Polar Round-Trip II**: `toPolar (fromPolar polar) = polar` for every `(d, w_SB)`. -/
@[simp]
theorem toPolar_fromPolar (polar : PrimeVec × SBWord) : toPolar (fromPolar polar) = polar := by
  rcases polar with ⟨d, w⟩
  unfold fromPolar toPolar
  dsimp only
  have ⟨ha, hb⟩ := evalPair_pos w
  have hcop := evalPair_coprime w
  have hd : PrimeVec.infVec (d + PrimeVec.ofPosNat (evalPair w).1)
      (d + PrimeVec.ofPosNat (evalPair w).2) = d := by
    rw [PrimeVec.infVec_add_left,
        PrimeVec.infVec_ofPosNat_eq_zero_of_coprime ha hb hcop, add_zero]
  rw [hd, add_sub_cancel_left, add_sub_cancel_left,
      PrimeVec.toNat_ofPosNat ha, PrimeVec.toNat_ofPosNat hb, pairToWord_evalPair]

/-- Exact constructive equivalence `PrimeVec.State ≃ PrimeVec × SBWord`. -/
def statePolarEquiv : PrimeVec.State ≃ PrimeVec × SBWord where
  toFun := toPolar
  invFun := fromPolar
  left_inv := fromPolar_toPolar
  right_inv := toPolar_fromPolar

/-- Swap the two branches `(x, w) ↦ (w, x)` of a 2D `State`. -/
def swapBranches (P : PrimeVec.State) : PrimeVec.State :=
  ⟨P.w, P.x⟩

/-- **Polar Symmetry Alignment**: Swapping branches `(x, w) ↦ (w, x)` preserves radial factor `d`
and flips `L ↔ R` bitwise on `w_SB`. -/
theorem toPolar_swapBranches (P : PrimeVec.State) :
    toPolar (swapBranches P) = ((toPolar P).1, flipWord (toPolar P).2) := by
  unfold toPolar swapBranches
  dsimp only
  rw [PrimeVec.infVec_comm P.w P.x,
      pairToWord_swap (PrimeVec.toNat_pos _) (PrimeVec.toNat_pos _)]

theorem fromPolar_flipWord (d : PrimeVec) (w : SBWord) :
    fromPolar (d, flipWord w) = swapBranches (fromPolar (d, w)) := by
  unfold fromPolar swapBranches
  dsimp only
  rw [evalPair_flipWord]

/-- Map a single `PrimeVec` (`u ∈ ℚ_{>0}`) to its unique `SBWord` via `(u, 0)`. -/
def primeVecToWord (u : PrimeVec) : SBWord :=
  (toPolar ⟨u, 0⟩).2

/-- Map a `SBWord` back to `PrimeVec` (`ofPosNat a - ofPosNat b`). -/
def wordToPrimeVec (w : SBWord) : PrimeVec :=
  let p := evalPair w
  PrimeVec.ofPosNat p.1 - PrimeVec.ofPosNat p.2

/-- Rational evaluation `(a : ℚ) / (b : ℚ)` of a `SBWord`. -/
def wordToRat (w : SBWord) : ℚ :=
  ((evalPair w).1 : ℚ) / ((evalPair w).2 : ℚ)

theorem toRat_wordToPrimeVec (w : SBWord) : (wordToPrimeVec w).toRat = wordToRat w := by
  have ⟨ha, hb⟩ := evalPair_pos w
  unfold wordToPrimeVec wordToRat
  rw [PrimeVec.toRat_sub, PrimeVec.toRat_ofPosNat ha, PrimeVec.toRat_ofPosNat hb]

@[simp]
theorem primeVecToWord_zero : primeVecToWord 0 = [] := by
  unfold primeVecToWord toPolar
  dsimp only
  have h0 : PrimeVec.infVec 0 0 = 0 := by ext p; simp
  rw [h0, sub_zero, PrimeVec.toNat_zero, pairToWord_self]

@[simp]
theorem wordToPrimeVec_nil : wordToPrimeVec [] = 0 := by
  simp [wordToPrimeVec]

@[simp]
theorem wordToPrimeVec_primeVecToWord (u : PrimeVec) :
    wordToPrimeVec (primeVecToWord u) = u := by
  have h := fromPolar_toPolar ⟨u, 0⟩
  unfold fromPolar at h
  have hx : (toPolar ⟨u, 0⟩).1 + PrimeVec.ofPosNat (evalPair (primeVecToWord u)).1 = u :=
    congrArg PrimeVec.State.x h
  have hw : (toPolar ⟨u, 0⟩).1 + PrimeVec.ofPosNat (evalPair (primeVecToWord u)).2 = 0 :=
    congrArg PrimeVec.State.w h
  unfold wordToPrimeVec
  ext p
  have hxp : ((toPolar ⟨u, 0⟩).1 + PrimeVec.ofPosNat (evalPair (primeVecToWord u)).1) p = u p := by
    rw [hx]
  have hwp : ((toPolar ⟨u, 0⟩).1 + PrimeVec.ofPosNat (evalPair (primeVecToWord u)).2) p = 0 := by
    rw [hw]; rfl
  simp only [PrimeVec.add_apply, PrimeVec.sub_apply] at hxp hwp ⊢
  omega

@[simp]
theorem primeVecToWord_wordToPrimeVec (w : SBWord) :
    primeVecToWord (wordToPrimeVec w) = w := by
  have ⟨ha, hb⟩ := evalPair_pos w
  have hcop := evalPair_coprime w
  have hd : toPolar ⟨wordToPrimeVec w, 0⟩ = (-PrimeVec.ofPosNat (evalPair w).2, w) := by
    apply statePolarEquiv.symm.injective
    rw [statePolarEquiv, Equiv.coe_fn_symm_mk, fromPolar_toPolar]
    unfold fromPolar wordToPrimeVec
    ext p <;> simp only [PrimeVec.add_apply, PrimeVec.neg_apply, PrimeVec.sub_apply,
      PrimeVec.zero_apply] <;> omega
  unfold primeVecToWord
  rw [hd]

/-- Exact constructive equivalence `PrimeVec ≃ SBWord` (`ℚ_{>0} ≃ {L, R}*`). -/
def primeVecWordEquiv : PrimeVec ≃ SBWord where
  toFun := primeVecToWord
  invFun := wordToPrimeVec
  left_inv := wordToPrimeVec_primeVecToWord
  right_inv := primeVecToWord_wordToPrimeVec

/-- **Inversion Alignment**: Negating `u : PrimeVec` (`u ↦ u⁻¹` in `ℚ_{>0}`) corresponds
identically to bitwise `L ↔ R` flip on `SBWord`. -/
theorem wordToPrimeVec_flipWord (w : SBWord) :
    wordToPrimeVec (flipWord w) = -wordToPrimeVec w := by
  unfold wordToPrimeVec
  rw [evalPair_flipWord]
  ext p
  simp only [PrimeVec.sub_apply, PrimeVec.neg_apply]
  omega

theorem primeVecToWord_neg (u : PrimeVec) :
    primeVecToWord (-u) = flipWord (primeVecToWord u) := by
  apply primeVecWordEquiv.symm.injective
  change wordToPrimeVec (primeVecToWord (-u)) = wordToPrimeVec (flipWord (primeVecToWord u))
  rw [wordToPrimeVec_primeVecToWord, wordToPrimeVec_flipWord, wordToPrimeVec_primeVecToWord]


/-- Complex-conjugation anticommutation: `swapBranches` anticommutes with `(x, w) ↦ (w, -x)`. -/
theorem swapBranches_symp_anticomm (P : PrimeVec.State) :
    swapBranches ⟨P.w, -P.x⟩ = -⟨(swapBranches P).w, -(swapBranches P).x⟩ := by
  unfold swapBranches
  ext p
  · rfl
  · change P.w p = (-(-P.w)) p
    rw [neg_neg]

/-- On the algebraic equator `x + w = 0` (`xw = 1`), branch swap `(x, w) ↦ (w, x)` coincides
identically with componentwise inversion `⟨-P.x, -P.w⟩` (i.e. `J² = ⊖Id`). -/
theorem swapBranches_eq_neg_on_equator {P : PrimeVec.State} (heq : P.x + P.w = 0) :
    swapBranches P = ⟨-P.x, -P.w⟩ := by
  unfold swapBranches
  ext p
  · have hp : (P.x + P.w) p = 0 := by rw [heq]; rfl
    rw [PrimeVec.add_apply] at hp
    change P.w p = (-P.x) p
    rw [PrimeVec.neg_apply]
    omega
  · have hp : (P.x + P.w) p = 0 := by rw [heq]; rfl
    rw [PrimeVec.add_apply] at hp
    change P.x p = (-P.w) p
    rw [PrimeVec.neg_apply]
    omega

/-! ### 5. Dual-Clock Metrics and Tight Archimedean Gap Rigidity -/

/-- Additive Euclidean Stern–Brocot clock `d_SB(u) = |primeVecToWord u| ∈ ℕ` on `PrimeVec`. -/
def sbClock (u : PrimeVec) : ℕ :=
  (primeVecToWord u).length

/-- Joint multiplicative-additive clock `L_×(u) + d_SB(u) ∈ ℕ`. -/
def jointClock (u : PrimeVec) : ℕ :=
  u.wordLen + sbClock u

/-- Multiplicative shared budget `L_×(a) + L_×(b)` of a natural number pair `(a, b)`. -/
def natPairBudget (a b : ℕ) : ℕ :=
  (PrimeVec.ofPosNat a).wordLen + (PrimeVec.ofPosNat b).wordLen

@[simp]
theorem sbClock_zero : sbClock 0 = 0 := by
  simp [sbClock]

theorem sbClock_eq_zero_iff {u : PrimeVec} : sbClock u = 0 ↔ u = 0 := by
  unfold sbClock
  rw [List.length_eq_zero_iff]
  constructor
  · intro hw
    have h := wordToPrimeVec_primeVecToWord u
    rw [hw, wordToPrimeVec_nil] at h
    exact h.symm
  · intro hu
    subst hu
    exact primeVecToWord_zero

@[simp]
theorem sbClock_neg (u : PrimeVec) : sbClock (-u) = sbClock u := by
  unfold sbClock
  rw [primeVecToWord_neg, length_flipWord]

/-- **Ratio Ceiling Lemma**: At Stern–Brocot depth `k = w.length`, `(a, b) = evalPair w`
satisfies `a ≤ (k + 1) * b` and `b ≤ (k + 1) * a`. -/
theorem evalPair_ratio_bounds (w : SBWord) :
    (evalPair w).1 ≤ (w.length + 1) * (evalPair w).2 ∧
      (evalPair w).2 ≤ (w.length + 1) * (evalPair w).1 := by
  induction w with
  | nil =>
    dsimp [evalPair]
    omega
  | cons s ws ih =>
    rcases ih with ⟨ih1, ih2⟩
    cases s with
    | L =>
      dsimp only [evalPair, List.length_cons]
      constructor
      · calc
          (evalPair ws).1 ≤ 1 * ((evalPair ws).1 + (evalPair ws).2) := by omega
          _ ≤ (ws.length + 1 + 1) * ((evalPair ws).1 + (evalPair ws).2) :=
            Nat.mul_le_mul_right _ (by omega)
      · calc
          (evalPair ws).1 + (evalPair ws).2
            ≤ (evalPair ws).1 + (ws.length + 1) * (evalPair ws).1 := by omega
          _ = (ws.length + 1 + 1) * (evalPair ws).1 := by ring
    | R =>
      dsimp only [evalPair, List.length_cons]
      constructor
      · calc
          (evalPair ws).1 + (evalPair ws).2
            ≤ (ws.length + 1) * (evalPair ws).2 + (evalPair ws).2 := by omega
          _ = (ws.length + 1 + 1) * (evalPair ws).2 := by ring
      · calc
          (evalPair ws).2 ≤ 1 * ((evalPair ws).1 + (evalPair ws).2) := by omega
          _ ≤ (ws.length + 1 + 1) * ((evalPair ws).1 + (evalPair ws).2) :=
            Nat.mul_le_mul_right _ (by omega)

private theorem one_div_le_div_of_le_mul {x y c : ℚ}
    (hx : 0 < x) (hy : 0 < y) (h : y ≤ x * c) :
    1 / x ≤ c / y := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hy0 : y ≠ 0 := ne_of_gt hy
  have hinv : 0 ≤ x⁻¹ * y⁻¹ := by positivity
  have hmul := mul_le_mul_of_nonneg_right h hinv
  have lhs_eq : y * (x⁻¹ * y⁻¹) = 1 / x := by
    calc
      y * (x⁻¹ * y⁻¹) = (y * y⁻¹) * x⁻¹ := by ring
      _ = 1 * x⁻¹ := by rw [mul_inv_cancel₀ hy0]
      _ = 1 / x := by rw [one_mul, one_div]
  have rhs_eq : (x * c) * (x⁻¹ * y⁻¹) = c / y := by
    calc
      (x * c) * (x⁻¹ * y⁻¹) = (x * x⁻¹) * (c * y⁻¹) := by ring
      _ = 1 * (c * y⁻¹) := by rw [mul_inv_cancel₀ hx0]
      _ = c / y := by rw [one_mul, div_eq_mul_inv]
  linarith

/-- **Archimedean Gap Theorem on `SBWord`**:
Every non-empty `w : SBWord` of length `w.length ≤ B` satisfies
`1 / (B + 1) ≤ |wordToRat w - 1|`. -/
theorem archimedean_gap_word {w : SBWord} {B : ℕ} (hw : w ≠ []) (hB : w.length ≤ B) :
    1 / ((B : ℚ) + 1) ≤ |wordToRat w - 1| := by
  cases w with
  | nil => exact absurd rfl hw
  | cons s ws =>
    simp only [List.length_cons] at hB
    have ⟨ha, hb⟩ := evalPair_pos ws
    have ⟨hr1, hr2⟩ := evalPair_ratio_bounds ws
    have haB : (evalPair ws).1 ≤ B * (evalPair ws).2 :=
      le_trans hr1 (Nat.mul_le_mul_right _ (by omega))
    have hbB : (evalPair ws).2 ≤ B * (evalPair ws).1 :=
      le_trans hr2 (Nat.mul_le_mul_right _ (by omega))
    have hBpos : (0 : ℚ) < (B : ℚ) + 1 := by positivity
    cases s with
    | L =>
      unfold wordToRat
      dsimp only [evalPair]
      set a := (evalPair ws).1
      set b := (evalPair ws).2
      have hab_nat : a + b ≤ (B + 1) * b := by
        calc
          a + b ≤ B * b + b := by omega
          _ = (B + 1) * b := by ring
      have hab_q : ((a + b : ℕ) : ℚ) ≤ ((B : ℚ) + 1) * (b : ℚ) := by
        exact_mod_cast hab_nat
      have hab_pos : (0 : ℚ) < ((a + b : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
      have hdiv := one_div_le_div_of_le_mul hBpos hab_pos hab_q
      have hsub : (b : ℚ) / ((a + b : ℕ) : ℚ) = -((a : ℚ) / ((a + b : ℕ) : ℚ) - 1) := by
        have hd0 : ((a + b : ℕ) : ℚ) ≠ 0 := ne_of_gt hab_pos
        calc
          (b : ℚ) / ((a + b : ℕ) : ℚ)
            = (((a + b : ℕ) : ℚ) - (a : ℚ)) / ((a + b : ℕ) : ℚ) := by
                congr 1; push_cast; ring
          _ = ((a + b : ℕ) : ℚ) / ((a + b : ℕ) : ℚ) - (a : ℚ) / ((a + b : ℕ) : ℚ) :=
                sub_div _ _ _
          _ = 1 - (a : ℚ) / ((a + b : ℕ) : ℚ) := by rw [div_self hd0]
          _ = -((a : ℚ) / ((a + b : ℕ) : ℚ) - 1) := by ring
      rw [hsub] at hdiv
      exact le_trans hdiv (neg_le_abs _)
    | R =>
      unfold wordToRat
      dsimp only [evalPair]
      set a := (evalPair ws).1
      set b := (evalPair ws).2
      have hba_nat : b ≤ (B + 1) * a := by
        calc
          b ≤ B * a := hbB
          _ ≤ B * a + a := by omega
          _ = (B + 1) * a := by ring
      have hba_q : (b : ℚ) ≤ ((B : ℚ) + 1) * (a : ℚ) := by
        exact_mod_cast hba_nat
      have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
      have hdiv := one_div_le_div_of_le_mul hBpos hb_pos hba_q
      have hsub : (a : ℚ) / (b : ℚ) = ((a + b : ℕ) : ℚ) / (b : ℚ) - 1 := by
        have hb0 : (b : ℚ) ≠ 0 := ne_of_gt hb_pos
        calc
          (a : ℚ) / (b : ℚ) = (((a + b : ℕ) : ℚ) - (b : ℚ)) / (b : ℚ) := by
            congr 1; push_cast; ring
          _ = ((a + b : ℕ) : ℚ) / (b : ℚ) - (b : ℚ) / (b : ℚ) := sub_div _ _ _
          _ = ((a + b : ℕ) : ℚ) / (b : ℚ) - 1 := by rw [div_self hb0]
      rw [hsub] at hdiv
      exact le_trans hdiv (le_abs_self _)

/-- **Dual-Clock Archimedean Gap Rigidity Theorem**:
For every `u : PrimeVec` with `u ≠ 0` (`u.toRat ≠ 1`), if `sbClock u ≤ B`, then
`1 / (B + 1) ≤ |u.toRat - 1|`. -/
theorem archimedean_gap_of_sbClock_le {u : PrimeVec} {B : ℕ}
    (hu : u ≠ 0) (hB : sbClock u ≤ B) :
    1 / ((B : ℚ) + 1) ≤ |u.toRat - 1| := by
  have hw : primeVecToWord u ≠ [] := by
    intro hnil
    apply hu
    rw [← sbClock_eq_zero_iff]
    unfold sbClock
    rw [hnil]
    rfl
  have hrat : u.toRat = wordToRat (primeVecToWord u) := by
    conv_lhs => rw [← wordToPrimeVec_primeVecToWord u]
    exact toRat_wordToPrimeVec (primeVecToWord u)
  rw [hrat]
  exact archimedean_gap_word hw hB

/-- **Joint Dual-Clock Isolation of the Identity (No Diophantine Pseudo-Kernels)**:
If `jointClock u ≤ B` and `|u.toRat - 1| < 1 / (B + 1)`, then `u = 0` (`u.toRat = 1`)
identically. -/
theorem eq_zero_of_jointClock_le_of_archimedean_lt {u : PrimeVec} {B : ℕ}
    (hjoint : jointClock u ≤ B) (hlt : |u.toRat - 1| < 1 / ((B : ℚ) + 1)) :
    u = 0 := by
  by_contra hne
  have hsb : sbClock u ≤ B := by
    unfold jointClock at hjoint
    omega
  have hge := archimedean_gap_of_sbClock_le hne hsb
  linarith

/-- Extremal Stern–Brocot word `L R^(B - 1)` achieving the exact `1 / (B + 1)` gap at `B ≥ 1`. -/
def extremalLeftWord (B : ℕ) : SBWord :=
  if B = 0 then [] else .L :: List.replicate (B - 1) .R

theorem evalPair_replicate_R (k : ℕ) :
    evalPair (List.replicate k .R) = (k + 1, 1) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, evalPair_cons_R, ih]

/-- **Exact Tightness of the `1 / (B + 1)` Archimedean Gap**:
For every `B ≥ 1`, `u = ofPosRatParts B (B + 1)` has `sbClock u = B`, `u ≠ 0`, and
`|u.toRat - 1| = 1 / (B + 1)`. -/
theorem archimedean_gap_tight {B : ℕ} (hB : 1 ≤ B) :
    let u := PrimeVec.ofPosRatParts B (B + 1)
    u ≠ 0 ∧ sbClock u = B ∧ |u.toRat - 1| = 1 / ((B : ℚ) + 1) := by
  dsimp only
  let w := extremalLeftWord B
  have hw_def : w = .L :: List.replicate (B - 1) .R := by
    unfold w extremalLeftWord
    split
    · exfalso; omega
    · rfl
  have heval : evalPair w = (B, B + 1) := by
    rw [hw_def, evalPair_cons_L, evalPair_replicate_R]
    exact Prod.ext (by omega) (by omega)
  have hu_eq : PrimeVec.ofPosRatParts B (B + 1) = wordToPrimeVec w := by
    unfold wordToPrimeVec PrimeVec.ofPosRatParts
    rw [heval]
  have hlen : w.length = B := by
    rw [hw_def, List.length_cons, List.length_replicate]
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    rw [hu_eq] at hz
    have hw_nil : w = [] := by
      have := congrArg primeVecToWord hz
      rwa [primeVecToWord_wordToPrimeVec, primeVecToWord_zero] at this
    rw [hw_nil] at hlen
    simp at hlen
    omega
  · rw [hu_eq]
    unfold sbClock
    rw [primeVecToWord_wordToPrimeVec, hlen]
  · rw [PrimeVec.toRat_ofPosRatParts hB (by omega)]
    have hd_pos : (0 : ℚ) < (B : ℚ) + 1 := by positivity
    have hd0 : (B : ℚ) + 1 ≠ 0 := ne_of_gt hd_pos
    have hdiff : (B : ℚ) / ((B + 1 : ℕ) : ℚ) - 1 = -(1 / ((B : ℚ) + 1)) := by
      calc
        (B : ℚ) / ((B + 1 : ℕ) : ℚ) - 1
          = (B : ℚ) / ((B : ℚ) + 1) - ((B : ℚ) + 1) / ((B : ℚ) + 1) := by
              rw [div_self hd0]; push_cast; rfl
        _ = ((B : ℚ) - ((B : ℚ) + 1)) / ((B : ℚ) + 1) := (sub_div _ _ _).symm
        _ = -(1 / ((B : ℚ) + 1)) := by ring
    rw [hdiff, abs_neg, abs_of_pos (by positivity)]

/-! ### 6. Compile-Time Kernel Sanity Witnesses (Zero-Noise `rfl` Verification) -/

/-! ### 6. Compile-Time Kernel Sanity Witnesses -/

private theorem wordLen_ofPosNat_prime {p : ℕ} (hp : Nat.Prime p) :
    (PrimeVec.ofPosNat p).wordLen = 1 := by
  rw [PrimeVec.ofPosNat_prime ⟨p, hp⟩, PrimeVec.wordLen_single]
  rfl

-- `(17, 7)` path via composite barrier `(12, 5)` (budgets `[0, 1, 1, 2, 2, 4, 2]`):
example : pairToWord 17 7 = [.R, .R, .L, .L, .R, .R] :=
  pairToWord_evalPair [.R, .R, .L, .L, .R, .R]

example : sbPath (pairToWord 17 7) =
    [(1, 1), (2, 1), (3, 1), (5, 2), (7, 3), (12, 5), (17, 7)] := by
  have hw : pairToWord 17 7 = [.R, .R, .L, .L, .R, .R] :=
    pairToWord_evalPair [.R, .R, .L, .L, .R, .R]
  rw [hw]
  rfl

example : (sbPath (pairToWord 17 7)).map (fun p => natPairBudget p.1 p.2) =
    [0, 1, 1, 2, 2, 4, 2] := by
  have hpath : sbPath (pairToWord 17 7) =
      [(1, 1), (2, 1), (3, 1), (5, 2), (7, 3), (12, 5), (17, 7)] := by
    have hw : pairToWord 17 7 = [.R, .R, .L, .L, .R, .R] :=
      pairToWord_evalPair [.R, .R, .L, .L, .R, .R]
    rw [hw]
    rfl
  rw [hpath]
  have h2 : (PrimeVec.ofPosNat 2).wordLen = 1 := wordLen_ofPosNat_prime (by decide)
  have h3 : (PrimeVec.ofPosNat 3).wordLen = 1 := wordLen_ofPosNat_prime (by decide)
  have h5 : (PrimeVec.ofPosNat 5).wordLen = 1 := wordLen_ofPosNat_prime (by decide)
  have h7 : (PrimeVec.ofPosNat 7).wordLen = 1 := wordLen_ofPosNat_prime (by decide)
  have h17 : (PrimeVec.ofPosNat 17).wordLen = 1 := wordLen_ofPosNat_prime (by decide)
  have h12 : (PrimeVec.ofPosNat 12).wordLen = 3 := by
    have heq : (12 : ℕ) = 2 * 2 * 3 := rfl
    rw [heq, PrimeVec.ofPosNat_mul (by omega) (by omega),
        PrimeVec.ofPosNat_mul (by omega) (by omega),
        PrimeVec.wordLen_add_of_nonneg
          (fun q => by
            rw [PrimeVec.add_apply]
            have := PrimeVec.ofPosNat_nonneg 2 q
            omega)
          (PrimeVec.ofPosNat_nonneg 3),
        PrimeVec.wordLen_add_of_nonneg
          (PrimeVec.ofPosNat_nonneg 2) (PrimeVec.ofPosNat_nonneg 2),
        h2, h3]
  simp [natPairBudget, PrimeVec.ofPosNat_one, PrimeVec.wordLen_zero,
        h2, h3, h5, h7, h12, h17]

end SternBrocot

end ConstructiveContinuum
