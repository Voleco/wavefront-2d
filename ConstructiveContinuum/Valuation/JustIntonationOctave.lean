/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Valuation.HarmonicLog
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs

/-!
# Just-Intonation Octave Basis and Cross-Octave Cayley Folding (`JustIntonationOctave`)

File path: `ConstructiveContinuum/Valuation/JustIntonationOctave.lean`

This module establishes the unimodular Just-Intonation Octave Basis
`ℬ_oct = {2} ∪ {I_p = p / 2^{⌊log₂ p⌋} : p ≥ 3}` on `PrimeVec` and the cross-octave folding
laws of local Cayley steps `𝒞_k = (k + 1) / k`, strictly within rational/integer arithmetic
(zero `Real`, zero `ln`, zero `noncomputable`):

1. **Constructive Dyadic Octave Index (`octaveFloor`)**:
   Choice-free integer halving `⌊log₂ n⌋` satisfying `2^{octaveFloor n} ≤ n < 2^{octaveFloor n + 1}`
   and multiplicative superadditivity `octaveFloor a + octaveFloor b ≤ octaveFloor (a * b)`.
2. **Just-Intonation Micro-Interval Generators (`justGen`, `justGenVec`)**:
   Every odd prime `p ≥ 3` maps to a strictly enclosed octave micro-interval `1 < I_p < 2`.
3. **Unimodular Basis Isomorphism (`toJustOctaveVec`, `ofJustOctaveVec`)**:
   Realized as an exact unipotent shear (`det = 1`) on `PrimeVec` with 100% zero odd-prime
   crosstalk, lossless multiplicative evaluation `evalJustOctave (toJustOctaveVec v) = v.toRat`,
   and the dyadic octave upper bound `deg₂^{oct}(n) ≤ octaveFloor n` (`≤ m` on `[2^m, 2^{m+1})`).
4. **Local Cayley Steps & Cross-Octave Folding (`cayleyStep`, `cayleyVec`)**:
   Exact folding `𝒞_{2j} * 𝒞_{2j+1} = 𝒞_j`, weighted parity splitting, and full-octave doubling
   `∏_{k = 2^m}^{2^{m+1} - 1} 𝒞_k = 2`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Valuation

/-! ### 1. Constructive Dyadic Octave Index (`octaveFloor`) -/

/-- Constructive dyadic octave index `⌊log₂ n⌋` for `n ≥ 1` (`0` for `n ≤ 1`), computed purely
by integer halving without floating-point or external logarithms. -/
def octaveFloor (n : ℕ) : ℕ :=
  if h : 2 ≤ n then
    have hlt : n / 2 < n := by omega
    octaveFloor (n / 2) + 1
  else
    0
termination_by n
decreasing_by exact hlt

theorem octaveFloor_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1) : octaveFloor n = 0 := by
  rw [octaveFloor]
  split
  · exfalso; omega
  · rfl

@[simp]
theorem octaveFloor_zero : octaveFloor 0 = 0 :=
  octaveFloor_eq_zero_of_le_one (Nat.zero_le 1)

@[simp]
theorem octaveFloor_one : octaveFloor 1 = 0 :=
  octaveFloor_eq_zero_of_le_one (Nat.le_refl 1)

theorem octaveFloor_step {n : ℕ} (hn : 2 ≤ n) :
    octaveFloor n = octaveFloor (n / 2) + 1 := by
  rw [octaveFloor]
  split
  · rfl
  · exfalso; omega

@[simp]
theorem octaveFloor_two : octaveFloor 2 = 1 := by
  rw [octaveFloor_step (Nat.le_refl 2)]
  have hdiv : (2 : ℕ) / 2 = 1 := by decide
  rw [hdiv, octaveFloor_one]

private theorem two_pow_mono {a b : ℕ} (hab : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, Nat.pow_succ]
    omega

/-- **Dyadic Octave Bracket Theorem**:
Every `n ≥ 1` satisfies `2 ^ octaveFloor n ≤ n < 2 ^ (octaveFloor n + 1)`. -/
theorem pow_octaveFloor_bounds {n : ℕ} (hn : 1 ≤ n) :
    2 ^ octaveFloor n ≤ n ∧ n < 2 ^ (octaveFloor n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : 2 ≤ n
    · have hlt : n / 2 < n := by omega
      have hq1 : 1 ≤ n / 2 := by omega
      obtain ⟨hlo, hhi⟩ := ih (n / 2) hlt hq1
      rw [octaveFloor_step h2]
      have hp1 : 2 ^ (octaveFloor (n / 2) + 1) = 2 ^ octaveFloor (n / 2) * 2 :=
        Nat.pow_succ 2 (octaveFloor (n / 2))
      have hp2 : 2 ^ (octaveFloor (n / 2) + 1 + 1) = 2 ^ (octaveFloor (n / 2) + 1) * 2 :=
        Nat.pow_succ 2 (octaveFloor (n / 2) + 1)
      rw [hp1, hp2]
      rw [hp1] at hhi
      omega
    · have hn1 : n = 1 := by omega
      subst hn1
      rw [octaveFloor_one]
      decide

/-- Exact characterization of `octaveFloor n` by dyadic powers for `n ≥ 1`. -/
theorem octaveFloor_eq_iff {n m : ℕ} (hn : 1 ≤ n) :
    octaveFloor n = m ↔ 2 ^ m ≤ n ∧ n < 2 ^ (m + 1) := by
  constructor
  · rintro rfl
    exact pow_octaveFloor_bounds hn
  · rintro ⟨hlo, hhi⟩
    obtain ⟨hk_lo, hk_hi⟩ := pow_octaveFloor_bounds hn
    by_cases hlt1 : octaveFloor n < m
    · exfalso
      have hpm : 2 ^ (octaveFloor n + 1) ≤ 2 ^ m := two_pow_mono (by omega)
      omega
    · by_cases hlt2 : m < octaveFloor n
      · exfalso
        have hpm : 2 ^ (m + 1) ≤ 2 ^ octaveFloor n := two_pow_mono (by omega)
        omega
      · omega

@[simp]
theorem octaveFloor_two_pow (m : ℕ) : octaveFloor (2 ^ m) = m := by
  have hpos : 1 ≤ 2 ^ m := two_pow_mono (Nat.zero_le m)
  apply (octaveFloor_eq_iff hpos).mpr
  refine ⟨Nat.le_refl _, ?_⟩
  rw [Nat.pow_succ]
  omega

theorem octaveFloor_mono {a b : ℕ} (hab : a ≤ b) : octaveFloor a ≤ octaveFloor b := by
  by_cases ha : 1 ≤ a
  · have hb : 1 ≤ b := le_trans ha hab
    by_cases hle : octaveFloor a ≤ octaveFloor b
    · exact hle
    · exfalso
      have ha_lo := (pow_octaveFloor_bounds ha).1
      have hb_hi := (pow_octaveFloor_bounds hb).2
      have hpow : 2 ^ (octaveFloor b + 1) ≤ 2 ^ octaveFloor a := two_pow_mono (by omega)
      omega
  · rw [octaveFloor_eq_zero_of_le_one (by omega)]
    exact Nat.zero_le _

/-- **Multiplicative Superadditivity of `octaveFloor`**:
For all `a, b ≥ 1`, `octaveFloor a + octaveFloor b ≤ octaveFloor (a * b)`. -/
theorem octaveFloor_add_le_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    octaveFloor a + octaveFloor b ≤ octaveFloor (a * b) := by
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  have hpow_le : 2 ^ (octaveFloor a + octaveFloor b) ≤ a * b := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (pow_octaveFloor_bounds ha).1 (pow_octaveFloor_bounds hb).1
  by_cases hle : octaveFloor a + octaveFloor b ≤ octaveFloor (a * b)
  · exact hle
  · exfalso
    have hhi := (pow_octaveFloor_bounds hab).2
    have hpm : 2 ^ (octaveFloor (a * b) + 1) ≤ 2 ^ (octaveFloor a + octaveFloor b) :=
      two_pow_mono (by omega)
    omega

/-! ### 2. Just-Intonation Micro-Interval Generators (`justGen`, `justGenVec`) -/

/-- Rational generator of the Just-Intonation Octave Basis `ℬ_oct`:
- for `p = 2`, the dyadic octave generator `2`;
- for any odd prime `p ≥ 3`, the fundamental micro-interval `I_p = p / 2^{⌊log₂ p⌋}`. -/
def justGen (p : Primes) : ℚ :=
  if p = Primes.p2 then
    2
  else
    (p.val : ℚ) / ((2 : ℚ) ^ octaveFloor p.val)

/-- Exact `PrimeVec` representation of the Just-Intonation generator `justGen p`. -/
def justGenVec (p : Primes) : PrimeVec :=
  if p = Primes.p2 then
    PrimeVec.single Primes.p2 1
  else
    PrimeVec.single p 1 - PrimeVec.single Primes.p2 (octaveFloor p.val : ℤ)

@[simp]
theorem justGen_p2 : justGen Primes.p2 = 2 := by
  simp [justGen]

theorem justGen_p3 : justGen Primes.p3 = 3 / 2 := by
  have hne : Primes.p3 ≠ Primes.p2 := by decide
  have hf3 : octaveFloor Primes.p3.val = 1 := by
    change octaveFloor 3 = 1
    rw [octaveFloor_step (by decide)]
    have hdiv : (3 : ℕ) / 2 = 1 := by decide
    rw [hdiv, octaveFloor_one]
  unfold justGen
  simp only [hne, ↓reduceIte, hf3]
  norm_num [Primes.p3]

theorem justGen_p5 : justGen Primes.p5 = 5 / 4 := by
  have hne : Primes.p5 ≠ Primes.p2 := by decide
  have hf5 : octaveFloor Primes.p5.val = 2 := by
    change octaveFloor 5 = 2
    rw [octaveFloor_step (by decide)]
    have hdiv : (5 : ℕ) / 2 = 2 := by decide
    rw [hdiv, octaveFloor_two]
  unfold justGen
  simp only [hne, ↓reduceIte, hf5]
  norm_num [Primes.p5]

theorem justGen_pos (p : Primes) : 0 < justGen p := by
  unfold justGen
  split
  · norm_num
  · have hp : (0 : ℚ) < (p.val : ℚ) := Nat.cast_pos.mpr p.prop.pos
    positivity

theorem justGen_ne_zero (p : Primes) : justGen p ≠ 0 :=
  ne_of_gt (justGen_pos p)

/-- Evaluating `justGenVec p` recovers `justGen p` identically for every prime `p`. -/
@[simp]
theorem toRat_justGenVec (p : Primes) : (justGenVec p).toRat = justGen p := by
  have hp2_q : (Primes.p2.val : ℚ) = 2 := by norm_num [Primes.p2]
  unfold justGenVec justGen
  split
  · rw [PrimeVec.toRat_single, zpow_one, hp2_q]
  · rw [PrimeVec.toRat_sub, PrimeVec.toRat_single, zpow_one,
        PrimeVec.toRat_single, zpow_natCast, hp2_q]

/-- No odd prime equals a power of `2`, hence `2 ^ octaveFloor p < p` strictly. -/
theorem two_pow_octaveFloor_lt_odd_prime {p : Primes} (hp : p ≠ Primes.p2) :
    2 ^ octaveFloor p.val < p.val := by
  have hlo : 2 ^ octaveFloor p.val ≤ p.val := (pow_octaveFloor_bounds p.prop.pos).1
  have hne : 2 ^ octaveFloor p.val ≠ p.val := by
    intro heq
    cases hm : octaveFloor p.val with
    | zero =>
      rw [hm, pow_zero] at heq
      have hp2 := p.prop.two_le
      omega
    | succ k =>
      rw [hm, Nat.pow_succ] at heq
      have hdvd : 2 ∣ p.val := ⟨2 ^ k, by rw [← heq, Nat.mul_comm]⟩
      rcases p.prop.eq_one_or_self_of_dvd 2 hdvd with h1 | h2p
      · omega
      · apply hp
        ext
        exact h2p.symm
  omega

/-- **Fundamental Octave Enclosure Theorem**:
Every odd prime micro-interval `I_p` (`p ≥ 3`) lies strictly inside `(1, 2)`. -/
theorem justGen_odd_mem_octave {p : Primes} (hp : p ≠ Primes.p2) :
    1 < justGen p ∧ justGen p < 2 := by
  unfold justGen
  simp only [hp, ↓reduceIte]
  set m := octaveFloor p.val
  have hlt_lo : 2 ^ m < p.val := two_pow_octaveFloor_lt_odd_prime hp
  have hlt_hi : p.val < 2 ^ (m + 1) := (pow_octaveFloor_bounds p.prop.pos).2
  have hlo_q : ((2 : ℚ) ^ m) < (p.val : ℚ) := by
    have hcast : (((2 ^ m : ℕ) : ℚ)) < (p.val : ℚ) := Nat.cast_lt.mpr hlt_lo
    push_cast at hcast
    exact hcast
  have hhi_q : (p.val : ℚ) < 2 * ((2 : ℚ) ^ m) := by
    have hsucc : 2 ^ (m + 1) = 2 * 2 ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hsucc] at hlt_hi
    have hcast : (p.val : ℚ) < (((2 * 2 ^ m : ℕ) : ℚ)) := Nat.cast_lt.mpr hlt_hi
    push_cast at hcast
    exact hcast
  have hb_pos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  have hb_ne : (2 : ℚ) ^ m ≠ 0 := ne_of_gt hb_pos
  constructor
  · have hpos : (0 : ℚ) < ((p.val : ℚ) - (2 : ℚ) ^ m) / ((2 : ℚ) ^ m) :=
      div_pos (sub_pos.mpr hlo_q) hb_pos
    have hsplit : ((p.val : ℚ) - (2 : ℚ) ^ m) / ((2 : ℚ) ^ m) =
        (p.val : ℚ) / ((2 : ℚ) ^ m) - 1 := by
      field_simp [hb_ne]
    linarith
  · have hpos : (0 : ℚ) < (2 * ((2 : ℚ) ^ m) - (p.val : ℚ)) / ((2 : ℚ) ^ m) :=
      div_pos (sub_pos.mpr hhi_q) hb_pos
    have hsplit : (2 * ((2 : ℚ) ^ m) - (p.val : ℚ)) / ((2 : ℚ) ^ m) =
        2 - (p.val : ℚ) / ((2 : ℚ) ^ m) := by
      field_simp [hb_ne]
    linarith

/-! ### 3. Unimodular Just-Intonation Basis Transformation on `PrimeVec` -/

/-- Total dyadic octave degree `deg₂^{oct}(v) = v₂ + ∑_{p ≥ 3} ⌊log₂ p⌋ v_p = ∑_p ⌊log₂ p⌋ v_p`
(since `octaveFloor 2 = 1`). -/
def octaveDyadicDeg (v : PrimeVec) : ℤ :=
  v.support.sum fun p => (octaveFloor p.val : ℤ) * v p

theorem octaveDyadicDeg_eq_sum_of_subset (v : PrimeVec) (S : Finset Primes)
    (hS : v.support ⊆ S) :
    octaveDyadicDeg v = S.sum (fun p => (octaveFloor p.val : ℤ) * v p) := by
  apply PrimeVec.sum_primes_subset hS
  intro p _ hpnot
  rw [PrimeVec.not_mem_support.mp hpnot, mul_zero]

@[simp]
theorem octaveDyadicDeg_zero : octaveDyadicDeg 0 = 0 := by
  simp [octaveDyadicDeg]

@[simp]
theorem octaveDyadicDeg_single (p : Primes) (a : ℤ) :
    octaveDyadicDeg (PrimeVec.single p a) = (octaveFloor p.val : ℤ) * a := by
  by_cases ha : a = 0
  · have h0 : PrimeVec.single p a = 0 := by ext q; simp [ha]
    rw [h0, ha, mul_zero, octaveDyadicDeg_zero]
  · unfold octaveDyadicDeg
    rw [PrimeVec.support_single_of_ne_zero ha, Finset.sum_singleton, PrimeVec.single_eq_same]

theorem octaveDyadicDeg_add (v w : PrimeVec) :
    octaveDyadicDeg (v + w) = octaveDyadicDeg v + octaveDyadicDeg w := by
  let S := v.support ∪ w.support
  have hvS : v.support ⊆ S := Finset.subset_union_left
  have hwS : w.support ⊆ S := Finset.subset_union_right
  have hvwS : (v + w).support ⊆ S := fun p hp => (Finset.mem_filter.mp hp).1
  rw [octaveDyadicDeg_eq_sum_of_subset (v + w) S hvwS,
      octaveDyadicDeg_eq_sum_of_subset v S hvS,
      octaveDyadicDeg_eq_sum_of_subset w S hwS,
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [PrimeVec.add_apply]
  ring

theorem octaveDyadicDeg_neg (v : PrimeVec) : octaveDyadicDeg (-v) = -octaveDyadicDeg v := by
  have h0 : octaveDyadicDeg v + octaveDyadicDeg (-v) = 0 := by
    rw [← octaveDyadicDeg_add, add_neg_cancel, octaveDyadicDeg_zero]
  omega

theorem octaveDyadicDeg_sub (v w : PrimeVec) :
    octaveDyadicDeg (v - w) = octaveDyadicDeg v - octaveDyadicDeg w := by
  rw [sub_eq_add_neg, octaveDyadicDeg_add, octaveDyadicDeg_neg]
  omega

theorem octaveDyadicDeg_nsmul (n : ℕ) (v : PrimeVec) :
    octaveDyadicDeg (n • v) = (n : ℤ) * octaveDyadicDeg v := by
  induction n with
  | zero =>
    rw [zero_nsmul, octaveDyadicDeg_zero, Nat.cast_zero, zero_mul]
  | succ k ih =>
    rw [succ_nsmul, octaveDyadicDeg_add, ih]
    push_cast
    ring

theorem octaveDyadicDeg_zsmul (z : ℤ) (v : PrimeVec) :
    octaveDyadicDeg (z • v) = z * octaveDyadicDeg v := by
  cases z with
  | ofNat n =>
    change octaveDyadicDeg (n • v) = (n : ℤ) * octaveDyadicDeg v
    exact octaveDyadicDeg_nsmul n v
  | negSucc n =>
    rw [PrimeVec.negSucc_zsmul, octaveDyadicDeg_neg, octaveDyadicDeg_nsmul, Int.negSucc_eq]
    push_cast
    ring

/-- Odd-prime octave shift `∑_{p ≥ 3} ⌊log₂ p⌋ v_p = octaveDyadicDeg v - v p₂`.
Vanishes identically on `single p₂ a`, making the basis change an exact unipotent shear. -/
def oddOctaveShift (v : PrimeVec) : ℤ :=
  octaveDyadicDeg v - v Primes.p2

@[simp]
theorem oddOctaveShift_zero : oddOctaveShift 0 = 0 := by
  simp [oddOctaveShift]

@[simp]
theorem oddOctaveShift_single_p2 (a : ℤ) :
    oddOctaveShift (PrimeVec.single Primes.p2 a) = 0 := by
  unfold oddOctaveShift
  rw [octaveDyadicDeg_single, PrimeVec.single_eq_same]
  have hf2 : octaveFloor Primes.p2.val = 1 := octaveFloor_two
  rw [hf2]
  ring

theorem oddOctaveShift_add (v w : PrimeVec) :
    oddOctaveShift (v + w) = oddOctaveShift v + oddOctaveShift w := by
  unfold oddOctaveShift
  rw [octaveDyadicDeg_add, PrimeVec.add_apply]
  ring

theorem oddOctaveShift_neg (v : PrimeVec) :
    oddOctaveShift (-v) = -oddOctaveShift v := by
  unfold oddOctaveShift
  rw [octaveDyadicDeg_neg, PrimeVec.neg_apply]
  ring

theorem oddOctaveShift_sub (v w : PrimeVec) :
    oddOctaveShift (v - w) = oddOctaveShift v - oddOctaveShift w := by
  unfold oddOctaveShift
  rw [octaveDyadicDeg_sub, PrimeVec.sub_apply]
  ring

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

theorem oddOctaveShift_zsmul (z : ℤ) (v : PrimeVec) :
    oddOctaveShift (z • v) = z * oddOctaveShift v := by
  unfold oddOctaveShift
  rw [octaveDyadicDeg_zsmul, zsmul_apply']
  ring

/-- Forward unimodular map (`det = 1`) from standard `PrimeVec` to Just-Intonation coordinates
`ℬ_oct`: maps `p₂ ↦ deg₂^{oct}(v)` while keeping every odd prime coordinate `v p` unchanged. -/
def toJustOctaveVec (v : PrimeVec) : PrimeVec :=
  v + PrimeVec.single Primes.p2 (oddOctaveShift v)

/-- Inverse unimodular map (`det = 1`) from Just-Intonation coordinates `ℬ_oct` back to standard
`PrimeVec`. -/
def ofJustOctaveVec (w : PrimeVec) : PrimeVec :=
  w - PrimeVec.single Primes.p2 (oddOctaveShift w)

private theorem single_add_exp (p : Primes) (a b : ℤ) :
    PrimeVec.single p (a + b) = PrimeVec.single p a + PrimeVec.single p b := by
  ext q
  simp only [PrimeVec.add_apply, PrimeVec.single_apply]
  split <;> ring

private theorem single_zsmul_exp (p : Primes) (z a : ℤ) :
    PrimeVec.single p (z * a) = z • PrimeVec.single p a := by
  ext q
  simp only [zsmul_apply', PrimeVec.single_apply]
  split <;> ring

@[simp]
theorem toJustOctaveVec_zero : toJustOctaveVec 0 = 0 := by
  unfold toJustOctaveVec
  rw [oddOctaveShift_zero]
  ext q
  simp

@[simp]
theorem ofJustOctaveVec_zero : ofJustOctaveVec 0 = 0 := by
  unfold ofJustOctaveVec
  rw [oddOctaveShift_zero]
  ext q
  simp

/-- **Exact Unimodular Invertibility (Left Inverse)**: `ofJustOctaveVec ∘ toJustOctaveVec = id`. -/
@[simp]
theorem ofJustOctaveVec_toJustOctaveVec (v : PrimeVec) :
    ofJustOctaveVec (toJustOctaveVec v) = v := by
  unfold ofJustOctaveVec toJustOctaveVec
  rw [oddOctaveShift_add, oddOctaveShift_single_p2, add_zero, add_sub_cancel_right]

/-- **Exact Unimodular Invertibility (Right Inverse)**: `toJustOctaveVec ∘ ofJustOctaveVec = id`. -/
@[simp]
theorem toJustOctaveVec_ofJustOctaveVec (w : PrimeVec) :
    toJustOctaveVec (ofJustOctaveVec w) = w := by
  unfold toJustOctaveVec ofJustOctaveVec
  rw [oddOctaveShift_sub, oddOctaveShift_single_p2, sub_zero, sub_add_cancel]

/-- **Bijectivity of `toJustOctaveVec`** (`det = 1` over `ℤ`). -/
theorem toJustOctaveVec_bijective : Function.Bijective toJustOctaveVec :=
  ⟨fun a b h => by
    have hinv := congrArg ofJustOctaveVec h
    rw [ofJustOctaveVec_toJustOctaveVec, ofJustOctaveVec_toJustOctaveVec] at hinv
    exact hinv,
   fun w => ⟨ofJustOctaveVec w, toJustOctaveVec_ofJustOctaveVec w⟩⟩

theorem toJustOctaveVec_add (v w : PrimeVec) :
    toJustOctaveVec (v + w) = toJustOctaveVec v + toJustOctaveVec w := by
  unfold toJustOctaveVec
  rw [oddOctaveShift_add, single_add_exp]
  ext q
  simp only [PrimeVec.add_apply]
  ring

theorem ofJustOctaveVec_add (v w : PrimeVec) :
    ofJustOctaveVec (v + w) = ofJustOctaveVec v + ofJustOctaveVec w := by
  unfold ofJustOctaveVec
  rw [oddOctaveShift_add, single_add_exp]
  ext q
  simp only [PrimeVec.add_apply, PrimeVec.sub_apply]
  ring

theorem toJustOctaveVec_zsmul (z : ℤ) (v : PrimeVec) :
    toJustOctaveVec (z • v) = z • toJustOctaveVec v := by
  unfold toJustOctaveVec
  rw [oddOctaveShift_zsmul, single_zsmul_exp]
  ext q
  simp only [PrimeVec.add_apply, zsmul_apply']
  ring

theorem ofJustOctaveVec_zsmul (z : ℤ) (w : PrimeVec) :
    ofJustOctaveVec (z • w) = z • ofJustOctaveVec w := by
  unfold ofJustOctaveVec
  rw [oddOctaveShift_zsmul, single_zsmul_exp]
  ext q
  simp only [PrimeVec.sub_apply, zsmul_apply']
  ring

/-- Dyadic coordinate readout: `(toJustOctaveVec v) p₂ = octaveDyadicDeg v`. -/
@[simp]
theorem toJustOctaveVec_p2 (v : PrimeVec) :
    toJustOctaveVec v Primes.p2 = octaveDyadicDeg v := by
  unfold toJustOctaveVec oddOctaveShift
  rw [PrimeVec.add_apply, PrimeVec.single_eq_same]
  ring

/-- **Zero Odd-Prime Crosstalk Theorem**:
For every odd prime `p ≠ 2`, the `ℬ_oct` micro-interval exponent equals `v p` identically,
completely eliminating the inter-prime cascade crosstalk of the Archytas--Pratt basis. -/
theorem toJustOctaveVec_odd_apply (v : PrimeVec) {p : Primes} (hp : p ≠ Primes.p2) :
    toJustOctaveVec v p = v p := by
  unfold toJustOctaveVec
  rw [PrimeVec.add_apply, PrimeVec.single_apply]
  simp [hp]

theorem ofJustOctaveVec_odd_apply (w : PrimeVec) {p : Primes} (hp : p ≠ Primes.p2) :
    ofJustOctaveVec w p = w p := by
  unfold ofJustOctaveVec
  rw [PrimeVec.sub_apply, PrimeVec.single_apply]
  simp [hp]

@[simp]
theorem toJustOctaveVec_single_p2 (a : ℤ) :
    toJustOctaveVec (PrimeVec.single Primes.p2 a) = PrimeVec.single Primes.p2 a := by
  unfold toJustOctaveVec
  rw [oddOctaveShift_single_p2]
  ext q
  simp

theorem ofJustOctaveVec_single_one (p : Primes) :
    ofJustOctaveVec (PrimeVec.single p 1) = justGenVec p := by
  unfold ofJustOctaveVec justGenVec
  split
  · next hp =>
    subst hp
    rw [oddOctaveShift_single_p2]
    ext q
    simp
  · next hp =>
    have hp_symm : Primes.p2 ≠ p := fun h => hp h.symm
    have hshift : oddOctaveShift (PrimeVec.single p 1) = (octaveFloor p.val : ℤ) := by
      unfold oddOctaveShift
      rw [octaveDyadicDeg_single, PrimeVec.single_apply]
      simp [hp_symm]
    rw [hshift]

/-- Multiplicative evaluation of a coordinate vector `w` in the Just-Intonation basis `ℬ_oct`,
sending `w` to `2^{w p₂} * ∏_{p ≥ 3} I_p^{w p}`. -/
def evalJustOctave (w : PrimeVec) : ℚ :=
  w.support.prod fun p => (justGen p) ^ (w p)

theorem evalJustOctave_eq_prod_of_subset (w : PrimeVec) (S : Finset Primes)
    (hS : w.support ⊆ S) :
    evalJustOctave w = S.prod (fun p => (justGen p) ^ (w p)) := by
  apply PrimeVec.prod_primes_subset hS
  intro p _ hpnot
  rw [PrimeVec.not_mem_support.mp hpnot, zpow_zero]

@[simp]
theorem evalJustOctave_zero : evalJustOctave 0 = 1 := by
  simp [evalJustOctave]

theorem evalJustOctave_single (p : Primes) (a : ℤ) :
    evalJustOctave (PrimeVec.single p a) = (justGen p) ^ a := by
  by_cases ha : a = 0
  · have h0 : PrimeVec.single p a = 0 := by ext q; simp [ha]
    rw [h0, evalJustOctave_zero, ha, zpow_zero]
  · unfold evalJustOctave
    rw [PrimeVec.support_single_of_ne_zero ha, Finset.prod_singleton, PrimeVec.single_eq_same]

theorem evalJustOctave_add (v w : PrimeVec) :
    evalJustOctave (v + w) = evalJustOctave v * evalJustOctave w := by
  let S := v.support ∪ w.support
  have hvS : v.support ⊆ S := Finset.subset_union_left
  have hwS : w.support ⊆ S := Finset.subset_union_right
  have hvwS : (v + w).support ⊆ S := fun p hp => (Finset.mem_filter.mp hp).1
  rw [evalJustOctave_eq_prod_of_subset (v + w) S hvwS,
      evalJustOctave_eq_prod_of_subset v S hvS,
      evalJustOctave_eq_prod_of_subset w S hwS,
      ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  rw [PrimeVec.add_apply]
  exact zpow_add₀ (justGen_ne_zero p) (v p) (w p)

private theorem primeVec_sum_apply {α : Type*} (s : Finset α)
    (g : α → PrimeVec) (q : Primes) :
    (s.sum g) q = s.sum (fun x => g x q) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PrimeVec.add_apply, ih]

private theorem sum_single_apply (S : Finset Primes) (f : Primes → ℤ) (q : Primes) :
    (S.sum fun p => PrimeVec.single p (f p)) q = if q ∈ S then f q else 0 := by
  rw [primeVec_sum_apply]
  refine Finset.induction_on S ?_ ?_
  · simp
  · intro a t ha ih
    rw [Finset.sum_insert ha, ih, PrimeVec.single_apply]
    by_cases hqa : q = a
    · subst hqa
      simp [ha]
    · simp [hqa]

private theorem eq_sum_support_single (w : PrimeVec) :
    w = w.support.sum (fun p => PrimeVec.single p (w p)) := by
  ext q
  rw [sum_single_apply]
  by_cases hq : q ∈ w.support
  · simp [hq]
  · simp [hq, PrimeVec.not_mem_support.mp hq]

/-- Evaluating `w` in `ℬ_oct` coincides identically with `(ofJustOctaveVec w).toRat`. -/
theorem evalJustOctave_eq_toRat_ofJustOctaveVec (w : PrimeVec) :
    evalJustOctave w = (ofJustOctaveVec w).toRat := by
  have hsum : ∀ (S : Finset Primes) (f : Primes → ℤ),
      evalJustOctave (S.sum fun p => PrimeVec.single p (f p)) =
        (ofJustOctaveVec (S.sum fun p => PrimeVec.single p (f p))).toRat := by
    intro S f
    refine Finset.induction_on S ?_ ?_
    · simp
    · intro a t ha ih
      rw [Finset.sum_insert ha, evalJustOctave_add, ofJustOctaveVec_add,
          PrimeVec.toRat_add, ih, evalJustOctave_single]
      have hsmul : PrimeVec.single a (f a) = (f a) • PrimeVec.single a 1 := by
        have h1 := single_zsmul_exp a (f a) 1
        rw [mul_one] at h1
        exact h1
      rw [hsmul, ofJustOctaveVec_zsmul, ofJustOctaveVec_single_one,
          PrimeVec.toRat_zsmul, toRat_justGenVec]
  have hw := hsum w.support w
  rw [← eq_sum_support_single w] at hw
  exact hw

/-- **Lossless Multiplicative Evaluation Theorem**:
For every `v : PrimeVec`, `evalJustOctave (toJustOctaveVec v) = v.toRat`. -/
@[simp]
theorem evalJustOctave_toJustOctaveVec (v : PrimeVec) :
    evalJustOctave (toJustOctaveVec v) = v.toRat := by
  rw [evalJustOctave_eq_toRat_ofJustOctaveVec, ofJustOctaveVec_toJustOctaveVec]

/-- Every positive integer `n ≥ 1` has non-negative coordinates in `ℬ_oct`. -/
theorem toJustOctaveVec_ofPosNat_nonneg (n : ℕ) (p : Primes) :
    0 ≤ toJustOctaveVec (ofPosNat n) p := by
  by_cases hp : p = Primes.p2
  · subst hp
    rw [toJustOctaveVec_p2]
    unfold octaveDyadicDeg
    apply Finset.sum_nonneg
    intro q _
    exact mul_nonneg (Nat.cast_nonneg _) (ofPosNat_nonneg n q)
  · rw [toJustOctaveVec_odd_apply _ hp]
    exact ofPosNat_nonneg n p

theorem octaveDyadicDeg_ofPosNat_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    octaveDyadicDeg (ofPosNat (a * b)) =
      octaveDyadicDeg (ofPosNat a) + octaveDyadicDeg (ofPosNat b) := by
  rw [ofPosNat_mul ha hb, octaveDyadicDeg_add]

@[simp]
theorem octaveDyadicDeg_ofPosNat_two_pow (m : ℕ) :
    octaveDyadicDeg (ofPosNat (2 ^ m)) = (m : ℤ) := by
  have h2_eq : 2 ^ m = Primes.p2.val ^ m := rfl
  rw [h2_eq, ofPosNat_prime_pow Primes.p2 m, octaveDyadicDeg_zsmul, octaveDyadicDeg_single]
  have hf2 : octaveFloor Primes.p2.val = 1 := octaveFloor_two
  rw [hf2]
  ring

/-- **Dyadic Octave Degree Upper Bound Law**:
For every integer `n ≥ 1`, `deg₂^{oct}(n) ≤ octaveFloor n`. -/
theorem octaveDyadicDeg_ofPosNat_le {n : ℕ} (hn : 1 ≤ n) :
    octaveDyadicDeg (ofPosNat n) ≤ (octaveFloor n : ℤ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : 2 ≤ n
    · have hp : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
      have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hdvd
      have hq_lt : n / n.minFac < n := Nat.div_lt_self hn hp.one_lt
      have hq_pos : 1 ≤ n / n.minFac := by
        rcases Nat.eq_zero_or_pos (n / n.minFac) with h0 | hpos
        · rw [h0, Nat.mul_zero] at hmul; omega
        · exact hpos
      have ihq := ih (n / n.minFac) hq_lt hq_pos
      have hsup := octaveFloor_add_le_mul hp.pos hq_pos
      rw [hmul] at hsup
      have hsup_z :
          (octaveFloor n.minFac : ℤ) + (octaveFloor (n / n.minFac) : ℤ) ≤
            (octaveFloor n : ℤ) := by
        exact_mod_cast hsup
      rw [ofPosNat_step h2, octaveDyadicDeg_add, octaveDyadicDeg_single]
      change (octaveFloor n.minFac : ℤ) * 1 + octaveDyadicDeg (ofPosNat (n / n.minFac)) ≤
        (octaveFloor n : ℤ)
      omega
    · have hn1 : n = 1 := by omega
      subst hn1
      simp

/-- In particular, for every `n ∈ [1, 2^{m+1})` (hence across the entire dyadic octave
`[2^m, 2^{m+1} - 1]`), the `ℬ_oct` dyadic exponent satisfies `deg₂^{oct}(n) ≤ m`. -/
theorem toJustOctaveVec_p2_le_of_lt_two_pow {n m : ℕ} (hn : 1 ≤ n) (hlt : n < 2 ^ (m + 1)) :
    toJustOctaveVec (ofPosNat n) Primes.p2 ≤ (m : ℤ) := by
  rw [toJustOctaveVec_p2]
  have hdeg := octaveDyadicDeg_ofPosNat_le hn
  have hfl_le : octaveFloor n ≤ m := by
    by_cases hle : octaveFloor n ≤ m
    · exact hle
    · exfalso
      have hlo := (pow_octaveFloor_bounds hn).1
      have hpm : 2 ^ (m + 1) ≤ 2 ^ octaveFloor n := two_pow_mono (by omega)
      omega
  have hfl_z : (octaveFloor n : ℤ) ≤ (m : ℤ) := by exact_mod_cast hfl_le
  omega

/-! ### 4. Local Cayley Steps and Cross-Octave Folding Laws -/

/-- Constructive product of `f k` over `k ∈ [a, b)` (`1` if `b ≤ a`), mirroring `intervalSum`. -/
def intervalProd (f : ℕ → ℚ) (a b : ℕ) : ℚ :=
  (Finset.range (b - a)).prod fun j => f (a + j)

/-- Constructive `PrimeVec` sum of `f k` over `k ∈ [a, b)` (`0` if `b ≤ a`). -/
def intervalVecSum (f : ℕ → PrimeVec) (a b : ℕ) : PrimeVec :=
  (Finset.range (b - a)).sum fun j => f (a + j)

@[simp]
theorem intervalProd_self (f : ℕ → ℚ) (a : ℕ) : intervalProd f a a = 1 := by
  simp [intervalProd]

theorem intervalProd_succ_right {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℚ) :
    intervalProd f a (b + 1) = intervalProd f a b * f b := by
  have hsub : b + 1 - a = (b - a) + 1 := by omega
  unfold intervalProd
  rw [hsub, Finset.prod_range_succ]
  have hidx : a + (b - a) = b := by omega
  rw [hidx]

@[simp]
theorem intervalVecSum_self (f : ℕ → PrimeVec) (a : ℕ) : intervalVecSum f a a = 0 := by
  simp [intervalVecSum]

theorem intervalVecSum_succ_right {a b : ℕ} (hab : a ≤ b) (f : ℕ → PrimeVec) :
    intervalVecSum f a (b + 1) = intervalVecSum f a b + f b := by
  have hsub : b + 1 - a = (b - a) + 1 := by omega
  unfold intervalVecSum
  rw [hsub, Finset.sum_range_succ]
  have hidx : a + (b - a) = b := by omega
  rw [hidx]

/-- Local rational Cayley step `𝒞_k = (k + 1) / k = 1 + 1 / k` (`0` if `k = 0`). -/
def cayleyStep (k : ℕ) : ℚ :=
  if k = 0 then 0 else ((k + 1 : ℕ) : ℚ) / (k : ℚ)

/-- Exact `PrimeVec` representation of the local Cayley step `𝒞_k` (`0` if `k = 0`). -/
def cayleyVec (k : ℕ) : PrimeVec :=
  if k = 0 then 0 else ofPosNat (k + 1) - ofPosNat k

theorem cayleyStep_of_pos {k : ℕ} (hk : 0 < k) :
    cayleyStep k = ((k + 1 : ℕ) : ℚ) / (k : ℚ) := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  simp [cayleyStep, hk0]

theorem cayleyStep_eq_one_add_inv {k : ℕ} (hk : 0 < k) :
    cayleyStep k = 1 + 1 / (k : ℚ) := by
  rw [cayleyStep_of_pos hk]
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  push_cast
  field_simp [hk0]

theorem cayleyVec_of_pos {k : ℕ} (hk : 0 < k) :
    cayleyVec k = ofPosNat (k + 1) - ofPosNat k := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  simp [cayleyVec, hk0]

@[simp]
theorem toRat_cayleyVec {k : ℕ} (hk : 0 < k) :
    (cayleyVec k).toRat = cayleyStep k := by
  rw [cayleyVec_of_pos hk, cayleyStep_of_pos hk, PrimeVec.toRat_sub,
      toRat_ofPosNat (by omega), toRat_ofPosNat hk]

/-- **Cross-Octave Cayley Folding Identity (Rational Form)**:
`𝒞_{2j} * 𝒞_{2j + 1} = 𝒞_j` for every `j ≥ 1`. -/
theorem cayleyStep_octave_fold {j : ℕ} (hj : 0 < j) :
    cayleyStep (2 * j) * cayleyStep (2 * j + 1) = cayleyStep j := by
  rw [cayleyStep_of_pos (by omega), cayleyStep_of_pos (by omega), cayleyStep_of_pos hj]
  have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hj)
  have h2j1 : (2 * (j : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hj0, h2j1]
  ring

theorem cayleyVec_octave_fold {j : ℕ} (hj : 0 < j) :
    cayleyVec (2 * j) + cayleyVec (2 * j + 1) = cayleyVec j := by
  rw [cayleyVec_of_pos (by omega), cayleyVec_of_pos (by omega), cayleyVec_of_pos hj]
  have h2j2 : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
  have hm1 := ofPosNat_mul (m := 2) (n := j + 1) (by decide) (by omega)
  have hm2 := ofPosNat_mul (m := 2) (n := j) (by decide) hj
  rw [h2j2, hm1, hm2]
  ext p
  simp only [PrimeVec.add_apply, PrimeVec.sub_apply]
  omega

theorem cayleyVec_weighted_octave_split {j : ℕ} (hj : 0 < j) (s₀ s₁ : ℤ) :
    s₀ • cayleyVec (2 * j) + s₁ • cayleyVec (2 * j + 1) =
      s₁ • cayleyVec j + (s₀ - s₁) • cayleyVec (2 * j) := by
  rw [← cayleyVec_octave_fold hj]
  ext p
  simp only [PrimeVec.add_apply, zsmul_apply']
  ring

/-- Telescoping evaluation of local Cayley products:
`∏_{k = a}^{b - 1} 𝒞_k = b / a` for `0 < a ≤ b`. -/
theorem intervalProd_cayleyStep {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    intervalProd cayleyStep a b = (b : ℚ) / (a : ℚ) := by
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero =>
    rw [Nat.add_zero, intervalProd_self, div_self ha0]
  | succ k ih =>
    have hak_pos : 0 < a + k := by omega
    have hak0 : ((a + k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hak_pos)
    rw [← Nat.add_assoc, intervalProd_succ_right (by omega), ih, cayleyStep_of_pos hak_pos]
    field_simp [ha0, hak0]

/-- Telescoping evaluation of `cayleyVec` sums:
`∑_{k = a}^{b - 1} cayleyVec k = ofPosNat b - ofPosNat a` for `0 < a ≤ b`. -/
theorem intervalVecSum_cayleyVec {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    intervalVecSum cayleyVec a b = ofPosNat b - ofPosNat a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero =>
    rw [Nat.add_zero, intervalVecSum_self, sub_self]
  | succ k ih =>
    rw [← Nat.add_assoc, intervalVecSum_succ_right (by omega), ih, cayleyVec_of_pos (by omega)]
    ext p
    simp only [PrimeVec.add_apply, PrimeVec.sub_apply]
    omega

/-- **Full-Octave Cayley Doubling Law (Rational Form)**:
Across every dyadic octave `[2^m, 2^{m+1})`, `∏_{k = 2^m}^{2^{m+1} - 1} 𝒞_k = 2`. -/
theorem octave_prod_cayleyStep (m : ℕ) :
    intervalProd cayleyStep (2 ^ m) (2 ^ (m + 1)) = 2 := by
  have hm_pos : 0 < 2 ^ m := by
    have := two_pow_mono (Nat.zero_le m)
    omega
  have hm_le : 2 ^ m ≤ 2 ^ (m + 1) := two_pow_mono (Nat.le_succ m)
  rw [intervalProd_cayleyStep hm_pos hm_le]
  have hm0 : ((2 ^ m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
  have hsucc : ((2 ^ (m + 1) : ℕ) : ℚ) = 2 * ((2 ^ m : ℕ) : ℚ) := by
    rw [Nat.pow_succ]
    push_cast
    ring
  rw [hsucc]
  field_simp [hm0]

/-- **Full-Octave Cayley Doubling Law (`PrimeVec` Form)**:
Across every dyadic octave
`[2^m, 2^{m+1})`, `∑_{k = 2^m}^{2^{m+1} - 1} cayleyVec k = single p₂ 1`. -/
theorem octave_sum_cayleyVec (m : ℕ) :
    intervalVecSum cayleyVec (2 ^ m) (2 ^ (m + 1)) = PrimeVec.single Primes.p2 1 := by
  have hm_pos : 0 < 2 ^ m := by
    have := two_pow_mono (Nat.zero_le m)
    omega
  have hm_le : 2 ^ m ≤ 2 ^ (m + 1) := two_pow_mono (Nat.le_succ m)
  rw [intervalVecSum_cayleyVec hm_pos hm_le]
  have h2_eq : 2 ^ m = Primes.p2.val ^ m := rfl
  have h2_succ_eq : 2 ^ (m + 1) = Primes.p2.val ^ (m + 1) := rfl
  rw [h2_eq, h2_succ_eq, ofPosNat_prime_pow Primes.p2 (m + 1), ofPosNat_prime_pow Primes.p2 m]
  ext q
  simp only [PrimeVec.sub_apply, zsmul_apply', PrimeVec.single_apply]
  split <;> (push_cast; ring)

end Valuation

end ConstructiveContinuum
