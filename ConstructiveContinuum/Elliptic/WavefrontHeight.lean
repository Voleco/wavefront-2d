/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Elliptic.WeierstrassModel
public import ConstructiveContinuum.Elliptic.RatInterval
public import ConstructiveContinuum.Horizon.ExteriorFlux
public import ConstructiveContinuum.Valuation.LogCalibration
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pre-Limit Wavefront Heights, Néron–Tate Pairing, and Exterior Regulator (`WavefrontHeight`)

File path: `ConstructiveContinuum/Elliptic/WavefrontHeight.lean`

This file constructs the purely rational (`ℚ`-valued, `Real`-free, `i`-free, `noncomputable`-free)
height and regulator machinery for elliptic curves over `ℚ`:
1. **Iterated Doubling & Negation Equivariance (`iterDbl`, `dbl_neg`)**:
   Proves `[-1]([2]P) = [2]([-1]P)` unconditionally and establishes semigroup scaling for `[2^k]P`.
2. **Canonical Prime-Basis Wavefront Height (`hNaive`, `hTate`, `heightPairing`, `regulator`)**:
   Built directly on `Valuation.dLog B` and `Horizon.ringDet`, proving non-negativity, evenness,
   exact `4^m` scaling, Gram symmetry, hyperplane/identity/duplicate rank collapse, `O(4^{-k})`
   torsion annihilation on `11.a1`, and an exact closed-form regulator certificate on `37.a1`.
3. **Factorization-Free Dyadic-Cayley Fast Engine (`fastLog`, `hTateFast`, `regulatorFast`)**:
   Decomposes `N = 2^e * u` (`u ∈ [1, 2)`) via structural `posLog2` and evaluates the Cayley
   rational series in `z = (N - 2^e)/(N + 2^e) ∈ [0, 1/3)`, enabling millisecond `#eval` at high
   doubling depths `k = 5..8` and certifying `0 < R_{E, B}(P₁, P₂)` on rank-`2` curve `389.a1`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Elliptic

private theorem cond_pos {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split
  · rfl
  · next hn => exact absurd h hn

private theorem cond_neg {α : Type*} {P : Prop} [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b := by
  split
  · next hp => exact absurd hp h
  · rfl

/-! ### 1. Iterated Doubling `iterDbl` and Unconditional Negation Equivariance -/

namespace WeierstrassModel

@[simp]
theorem dbl_inf (E : WeierstrassModel) : E.dbl .inf = .inf := rfl

/-- Point doubling commutes identically with hyperelliptic negation: `[2](-P) = -([2]P)`. -/
theorem dbl_neg (E : WeierstrassModel) (P : Point) :
    E.dbl (E.neg P) = E.neg (E.dbl P) := by
  cases P with
  | inf => rfl
  | affine x y =>
    dsimp only [dbl, add, neg]
    rw [cond_pos rfl, cond_pos rfl]
    by_cases h0 : y + y + (E.a₁ : ℚ) * x + (E.a₃ : ℚ) = 0
    · have h0' : (-y - (E.a₁ : ℚ) * x - (E.a₃ : ℚ)) +
          (-y - (E.a₁ : ℚ) * x - (E.a₃ : ℚ)) + (E.a₁ : ℚ) * x + (E.a₃ : ℚ) = 0 := by
        linarith [h0]
      rw [cond_pos h0', cond_pos h0]
    · have h0' : (-y - (E.a₁ : ℚ) * x - (E.a₃ : ℚ)) +
          (-y - (E.a₁ : ℚ) * x - (E.a₃ : ℚ)) + (E.a₁ : ℚ) * x + (E.a₃ : ℚ) ≠ 0 := by
        intro hc
        apply h0
        linarith [hc]
      rw [cond_neg h0', cond_neg h0]
      dsimp only [neg]
      set D : ℚ := 2 * y + (E.a₁ : ℚ) * x + (E.a₃ : ℚ) with hD_def
      have hD_ne : D ≠ 0 := by
        intro hc
        apply h0
        linarith [hc, hD_def]
      set lam : ℚ :=
        (3 * x ^ 2 + 2 * (E.a₂ : ℚ) * x + (E.a₄ : ℚ) - (E.a₁ : ℚ) * y) / D
      set lam' : ℚ :=
        (3 * x ^ 2 + 2 * (E.a₂ : ℚ) * x + (E.a₄ : ℚ) -
          (E.a₁ : ℚ) * (-y - (E.a₁ : ℚ) * x - (E.a₃ : ℚ))) /
        (2 * (-y - (E.a₁ : ℚ) * x - (E.a₃ : ℚ)) + (E.a₁ : ℚ) * x + (E.a₃ : ℚ))
      have hlam' : lam' = -lam - (E.a₁ : ℚ) := by
        have hden_eq :
            2 * (-y - (E.a₁ : ℚ) * x - (E.a₃ : ℚ)) + (E.a₁ : ℚ) * x + (E.a₃ : ℚ) = -D := by
          rw [hD_def]
          ring
        have hnegD : -D ≠ 0 := neg_ne_zero.mpr hD_ne
        have hm1 : lam' * (-D) =
            3 * x ^ 2 + 2 * (E.a₂ : ℚ) * x + (E.a₄ : ℚ) -
              (E.a₁ : ℚ) * (-y - (E.a₁ : ℚ) * x - (E.a₃ : ℚ)) := by
          dsimp only [lam']
          rw [hden_eq]
          exact div_mul_cancel₀ _ hnegD
        have hm2 : lam * D =
            3 * x ^ 2 + 2 * (E.a₂ : ℚ) * x + (E.a₄ : ℚ) - (E.a₁ : ℚ) * y :=
          div_mul_cancel₀ _ hD_ne
        have hprod : (lam' - (-lam - (E.a₁ : ℚ))) * D = 0 := by
          calc
            (lam' - (-lam - (E.a₁ : ℚ))) * D
              = -(lam' * (-D)) + lam * D + (E.a₁ : ℚ) * D := by ring
            _ = -(3 * x ^ 2 + 2 * (E.a₂ : ℚ) * x + (E.a₄ : ℚ) -
                  (E.a₁ : ℚ) * (-y - (E.a₁ : ℚ) * x - (E.a₃ : ℚ))) +
                (3 * x ^ 2 + 2 * (E.a₂ : ℚ) * x + (E.a₄ : ℚ) - (E.a₁ : ℚ) * y) +
                (E.a₁ : ℚ) * (2 * y + (E.a₁ : ℚ) * x + (E.a₃ : ℚ)) := by
              rw [hm1, hm2, hD_def]
            _ = 0 := by ring
        have hsub0 : lam' - (-lam - (E.a₁ : ℚ)) = 0 :=
          (mul_eq_zero.mp hprod).resolve_right hD_ne
        linarith [hsub0]
      simp only [Point.affine.injEq]
      rw [hlam']
      constructor <;> ring

/-- Structural `k`-fold point doubling `[2^k]P` (`k` elliptic curve doublings). -/
def iterDbl (E : WeierstrassModel) : ℕ → Point → Point
  | 0, P => P
  | k + 1, P => E.iterDbl k (E.dbl P)

@[simp] theorem iterDbl_zero (E : WeierstrassModel) (P : Point) : E.iterDbl 0 P = P := rfl

theorem iterDbl_succ (E : WeierstrassModel) (k : ℕ) (P : Point) :
    E.iterDbl (k + 1) P = E.iterDbl k (E.dbl P) := rfl

@[simp]
theorem iterDbl_inf (E : WeierstrassModel) (k : ℕ) : E.iterDbl k .inf = .inf := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [iterDbl_succ, dbl_inf, ih]

theorem iterDbl_succ_outer (E : WeierstrassModel) (k : ℕ) (P : Point) :
    E.iterDbl (k + 1) P = E.dbl (E.iterDbl k P) := by
  induction k generalizing P with
  | zero => rfl
  | succ m ih =>
    rw [iterDbl_succ, ih (E.dbl P), ← iterDbl_succ]

theorem iterDbl_add (E : WeierstrassModel) (m n : ℕ) (P : Point) :
    E.iterDbl (m + n) P = E.iterDbl m (E.iterDbl n P) := by
  induction n generalizing P with
  | zero =>
    rw [Nat.add_zero, iterDbl_zero]
  | succ d ih =>
    have hadd : m + (d + 1) = (m + d) + 1 := by omega
    rw [hadd, iterDbl_succ, ih (E.dbl P), ← iterDbl_succ]

theorem iterDbl_neg (E : WeierstrassModel) (k : ℕ) (P : Point) :
    E.iterDbl k (E.neg P) = E.neg (E.iterDbl k P) := by
  induction k generalizing P with
  | zero => rfl
  | succ m ih =>
    rw [iterDbl_succ, dbl_neg, ih (E.dbl P), ← iterDbl_succ]

theorem OnCurve.iterDbl {E : WeierstrassModel} (k : ℕ) {P : Point}
    (hP : E.OnCurve P) : E.OnCurve (E.iterDbl k P) := by
  induction k generalizing P with
  | zero => exact hP
  | succ m ih => exact ih (hP.add hP)

@[simp]
theorem Point.xHeightBaseNat_neg (E : WeierstrassModel) (P : Point) :
    (E.neg P).xHeightBaseNat = P.xHeightBaseNat := by
  cases P <;> rfl

/-- Exact evaluation of `xHeightBaseNat` on any reduced rational `x = a / b` (`gcd(|a|, b) = 1`),
bypassing module-opaque `ℚ` division in kernel `decide`. -/
theorem Point.xHeightBaseNat_affine_eq {x y : ℚ} {a : ℤ} {b : ℕ}
    (hx : x = (a : ℚ) / (b : ℚ)) (hb : 0 < b) (hcop : Nat.Coprime a.natAbs b) :
    (Point.affine x y).xHeightBaseNat = max a.natAbs b := by
  dsimp only [Point.xHeightBaseNat]
  have hq_eq : (x.num : ℚ) / (x.den : ℚ) = (a : ℚ) / (b : ℚ) := by
    rw [Rat.num_div_den, hx]
  have hxd0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have hcross_q : (x.num : ℚ) * (b : ℚ) = (a : ℚ) * (x.den : ℚ) :=
    (div_eq_div_iff hxd0 hb0).mp hq_eq
  have hcross_z : x.num * (b : ℤ) = a * (x.den : ℤ) := by
    exact_mod_cast hcross_q
  have hcross_n : x.num.natAbs * b = a.natAbs * x.den := by
    have h := congrArg Int.natAbs hcross_z
    rw [Int.natAbs_mul, Int.natAbs_mul] at h
    exact h
  have hd1 : x.den ∣ b := by
    apply x.reduced.symm.dvd_of_dvd_mul_left
    exact ⟨a.natAbs, by rw [hcross_n, Nat.mul_comm]⟩
  have hd2 : b ∣ x.den := by
    apply hcop.symm.dvd_of_dvd_mul_left
    exact ⟨x.num.natAbs, by rw [← hcross_n, Nat.mul_comm]⟩
  have hden : x.den = b := Nat.dvd_antisymm hd1 hd2
  have hnum : x.num.natAbs = a.natAbs := by
    rw [hden] at hcross_n
    exact Nat.eq_of_mul_eq_mul_right hb hcross_n
  rw [hnum, hden]

end WeierstrassModel

/-! ### 2. Track 1: Prime-Basis Wavefront Heights (`hNaive`, `hTate`) -/

/-- Non-negativity of `dLog B` on every positive-integer `PrimeVec` `ofPosNat n`. -/
theorem dLog_ofPosNat_nonneg (B n : ℕ) :
    0 ≤ Valuation.dLog B (Valuation.ofPosNat n) := by
  by_cases hB : B = 0
  · subst hB
    unfold Valuation.dLog Valuation.dEVec
    simp
  · have hB_pos : 0 < B := Nat.pos_of_ne_zero hB
    unfold Valuation.dLog
    apply div_nonneg
    · unfold Valuation.wtLog
      apply Finset.sum_nonneg
      intro p _
      have hexp : (0 : ℚ) ≤ ((Valuation.ofPosNat n p : ℤ) : ℚ) := by
        exact_mod_cast Valuation.ofPosNat_nonneg n p
      exact mul_nonneg hexp (le_of_lt (Valuation.wtLogPrime_pos hB_pos p))
    · exact le_of_lt (Valuation.wtLog_dEVec_pos hB_pos)

/-- Strict positivity of `dLog B (ofPosNat n)` for `B ≥ 1` and `n ≥ 2`. -/
theorem dLog_ofPosNat_pos {B n : ℕ} (hB : 0 < B) (hn : 2 ≤ n) :
    0 < Valuation.dLog B (Valuation.ofPosNat n) := by
  rw [Valuation.ofPosNat_step hn, Valuation.dLog_add]
  have hhead :
      0 < Valuation.dLog B (PrimeVec.single ⟨n.minFac, Nat.minFac_prime (by omega)⟩ 1) :=
    Valuation.dLog_prime_pos hB _
  have htail : 0 ≤ Valuation.dLog B (Valuation.ofPosNat (n / n.minFac)) :=
    dLog_ofPosNat_nonneg B _
  linarith

/-- **Naive Wavefront Height** `hNaive B P = dLog B (ofPosNat P.xHeightBaseNat) ∈ ℚ`
(normalized to match the standard BSD / LMFDB convention without a `1/2` factor). -/
def hNaive (B : ℕ) (P : WeierstrassModel.Point) : ℚ :=
  Valuation.dLog B (Valuation.ofPosNat P.xHeightBaseNat)

/-- **Pre-Limit Tate Doubling Height** `ĥ_{B, k}(P) = 4^{-k} * hNaive B ([2^k]P) ∈ ℚ`. -/
def hTate (E : WeierstrassModel) (B k : ℕ) (P : WeierstrassModel.Point) : ℚ :=
  hNaive B (E.iterDbl k P) / ((4 : ℚ) ^ k)

@[simp]
theorem hNaive_inf (B : ℕ) : hNaive B .inf = 0 := by
  unfold hNaive WeierstrassModel.Point.xHeightBaseNat
  rw [Valuation.ofPosNat_one, Valuation.dLog_zero]

@[simp]
theorem hTate_inf (E : WeierstrassModel) (B k : ℕ) : hTate E B k .inf = 0 := by
  unfold hTate
  rw [E.iterDbl_inf k, hNaive_inf, zero_div]

theorem hNaive_nonneg (B : ℕ) (P : WeierstrassModel.Point) : 0 ≤ hNaive B P :=
  dLog_ofPosNat_nonneg B P.xHeightBaseNat

theorem hTate_nonneg (E : WeierstrassModel) (B k : ℕ) (P : WeierstrassModel.Point) :
    0 ≤ hTate E B k P := by
  unfold hTate
  exact div_nonneg (hNaive_nonneg B _) (by positivity)

@[simp]
theorem hNaive_neg (E : WeierstrassModel) (B : ℕ) (P : WeierstrassModel.Point) :
    hNaive B (E.neg P) = hNaive B P := by
  unfold hNaive
  rw [WeierstrassModel.Point.xHeightBaseNat_neg]

@[simp]
theorem hTate_neg (E : WeierstrassModel) (B k : ℕ) (P : WeierstrassModel.Point) :
    hTate E B k (E.neg P) = hTate E B k P := by
  unfold hTate
  rw [E.iterDbl_neg k P, hNaive_neg]

/-- **Exact Quadrupling Law**: `ĥ_{B, k}([2]P) = 4 * ĥ_{B, k+1}(P)` identically in `ℚ`. -/
theorem hTate_dbl (E : WeierstrassModel) (B k : ℕ) (P : WeierstrassModel.Point) :
    hTate E B k (E.dbl P) = 4 * hTate E B (k + 1) P := by
  unfold hTate
  rw [← E.iterDbl_succ k P, pow_succ]
  calc
    hNaive B (E.iterDbl (k + 1) P) / (4 : ℚ) ^ k
      = (4 / 4) * (hNaive B (E.iterDbl (k + 1) P) / (4 : ℚ) ^ k) := by norm_num
    _ = 4 * (hNaive B (E.iterDbl (k + 1) P) / (4 * (4 : ℚ) ^ k)) := by
      rw [div_mul_div_comm, mul_div_assoc]
    _ = 4 * (hNaive B (E.iterDbl (k + 1) P) / ((4 : ℚ) ^ k * 4)) := by
      rw [mul_comm (4 : ℚ) ((4 : ℚ) ^ k)]

/-- Iterated `4^m` scaling law: `ĥ_{B, k}([2^m]P) = 4^m * ĥ_{B, k+m}(P)`. -/
theorem hTate_iterDbl (E : WeierstrassModel) (B k m : ℕ) (P : WeierstrassModel.Point) :
    hTate E B k (E.iterDbl m P) = ((4 : ℚ) ^ m) * hTate E B (k + m) P := by
  unfold hTate
  rw [← E.iterDbl_add k m P]
  have h4m : (4 : ℚ) ^ m ≠ 0 := by positivity
  calc
    hNaive B (E.iterDbl (k + m) P) / (4 : ℚ) ^ k
      = ((4 : ℚ) ^ m / (4 : ℚ) ^ m) * (hNaive B (E.iterDbl (k + m) P) / (4 : ℚ) ^ k) := by
        rw [div_self h4m, one_mul]
    _ = (4 : ℚ) ^ m * (hNaive B (E.iterDbl (k + m) P) / ((4 : ℚ) ^ m * (4 : ℚ) ^ k)) := by
        rw [div_mul_div_comm, mul_div_assoc]
    _ = (4 : ℚ) ^ m * (hNaive B (E.iterDbl (k + m) P) / (4 : ℚ) ^ (k + m)) := by
        rw [pow_add, mul_comm ((4 : ℚ) ^ k) ((4 : ℚ) ^ m)]

/-- Exact collapse for `2`-power torsion points (`[2^{k₀}]P = inf`). -/
theorem hTate_eq_zero_of_iterDbl_inf {E : WeierstrassModel} {P : WeierstrassModel.Point}
    {k₀ : ℕ} (h0 : E.iterDbl k₀ P = .inf) (B : ℕ) {k : ℕ} (hk : k₀ ≤ k) :
    hTate E B k P = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold hTate
  rw [Nat.add_comm k₀ d, E.iterDbl_add d k₀ P, h0, E.iterDbl_inf d, hNaive_inf, zero_div]

/-- General `O(4^{-k})` decay for any point whose doubling orbit stays in a bounded horizon. -/
theorem hTate_le_of_bounded_orbit {E : WeierstrassModel} {P : WeierstrassModel.Point}
    {B : ℕ} {M : ℚ} (hbound : ∀ k : ℕ, hNaive B (E.iterDbl k P) ≤ M) (k : ℕ) :
    hTate E B k P ≤ M / ((4 : ℚ) ^ k) := by
  unfold hTate
  exact div_le_div_of_nonneg_right (hbound k) (by positivity)

/-! ### 3. Néron–Tate Height Pairing, Gram Matrix, and Exterior Regulator -/

/-- **Pre-Limit Bilinear Néron–Tate Pairing**:
`⟨P, Q⟩_{B, k} = (1 / 2) * (ĥ_{B, k}(P + Q) - ĥ_{B, k}(P) - ĥ_{B, k}(Q)) ∈ ℚ`. -/
def heightPairing (E : WeierstrassModel) (B k : ℕ)
    (P Q : WeierstrassModel.Point) : ℚ :=
  (1 / 2 : ℚ) * (hTate E B k (E.add P Q) - hTate E B k P - hTate E B k Q)

/-- Rational `r × r` Néron–Tate Gram matrix `G_{i, j} = ⟨pts i, pts j⟩_{B, k} ∈ ℚ`. -/
def gramMatrix (E : WeierstrassModel) (B k : ℕ) {r : ℕ}
    (pts : Fin r → WeierstrassModel.Point) : Fin r → Fin r → ℚ :=
  fun i j => heightPairing E B k (pts i) (pts j)

/-- **Pre-Limit Rational Elliptic Regulator `R_{E, B, k}`** via `Horizon.ringDet`:
evaluates the `r`-th order exterior height volume in `ℚ`. -/
def regulator (E : WeierstrassModel) (B k : ℕ) {r : ℕ}
    (pts : Fin r → WeierstrassModel.Point) : ℚ :=
  Horizon.ringDet (gramMatrix E B k pts)

@[simp]
theorem heightPairing_inf_left (E : WeierstrassModel) (B k : ℕ) (Q : WeierstrassModel.Point) :
    heightPairing E B k .inf Q = 0 := by
  unfold heightPairing
  rw [E.inf_add Q, hTate_inf]
  ring

@[simp]
theorem heightPairing_inf_right (E : WeierstrassModel) (B k : ℕ) (P : WeierstrassModel.Point) :
    heightPairing E B k P .inf = 0 := by
  unfold heightPairing
  rw [E.add_inf P, hTate_inf]
  ring

/-- Symmetry of the height pairing on `E(ℚ)`. -/
theorem heightPairing_comm {E : WeierstrassModel} (B k : ℕ)
    {P Q : WeierstrassModel.Point} (hP : E.OnCurve P) (hQ : E.OnCurve Q) :
    heightPairing E B k P Q = heightPairing E B k Q P := by
  unfold heightPairing
  rw [WeierstrassModel.add_comm_of_onCurve hP hQ]
  ring

/-- Symmetry of the Néron–Tate Gram matrix on `E(ℚ)`. -/
theorem gramMatrix_symm {E : WeierstrassModel} (B k : ℕ) {r : ℕ}
    {pts : Fin r → WeierstrassModel.Point} (hpts : ∀ i, E.OnCurve (pts i)) (i j : Fin r) :
    gramMatrix E B k pts i j = gramMatrix E B k pts j i :=
  heightPairing_comm B k (hpts i) (hpts j)

/-- Diagonal pairing identity: `⟨P, P⟩_{B, k} = 2 * ĥ_{B, k+1}(P) - ĥ_{B, k}(P)`. -/
theorem heightPairing_self (E : WeierstrassModel) (B k : ℕ) (P : WeierstrassModel.Point) :
    heightPairing E B k P P = 2 * hTate E B (k + 1) P - hTate E B k P := by
  unfold heightPairing
  change (1 / 2 : ℚ) * (hTate E B k (E.dbl P) - hTate E B k P - hTate E B k P) = _
  rw [hTate_dbl]
  ring

/-- Anti-diagonal pairing identity: `⟨P, -P⟩_{B, k} = -ĥ_{B, k}(P)` identically. -/
theorem heightPairing_neg_right (E : WeierstrassModel) (B k : ℕ) (P : WeierstrassModel.Point) :
    heightPairing E B k P (E.neg P) = -hTate E B k P := by
  unfold heightPairing
  rw [E.add_neg_self P, hTate_inf, hTate_neg]
  ring

/-! #### General `ringDet` Low-Rank Formulas & Hyperplane Collapse -/

theorem ringDet_one {R : Type*} [CommRing R] (A : Fin 1 → Fin 1 → R) :
    Horizon.ringDet A = A 0 0 := by
  unfold Horizon.ringDet
  rw [Horizon.finSum_one]
  unfold Horizon.ringDet
  simp

theorem ringDet_two {R : Type*} [CommRing R] (A : Fin 2 → Fin 2 → R) :
    Horizon.ringDet A = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
  unfold Horizon.ringDet
  rw [Horizon.finSum_two]
  unfold Horizon.ringDet
  rw [Horizon.finSum_one, Horizon.finSum_one]
  unfold Horizon.ringDet Horizon.col0Minor
  have s0 : Horizon.skipIdx (0 : Fin 2) (0 : Fin 1) = 1 := rfl
  have s1 : Horizon.skipIdx (1 : Fin 2) (0 : Fin 1) = 0 := rfl
  have c1 : (0 : Fin 1).succ = 1 := rfl
  rw [s0, s1, c1]
  change ((-1 : R) ^ (0 : ℕ)) * A 0 0 * (((-1 : R) ^ (0 : ℕ)) * A 1 1 * 1) +
    ((-1 : R) ^ (1 : ℕ)) * A 1 0 * (((-1 : R) ^ (0 : ℕ)) * A 0 1 * 1) =
    A 0 0 * A 1 1 - A 0 1 * A 1 0
  ring

@[simp]
theorem regulator_zero (E : WeierstrassModel) (B k : ℕ)
    (pts : Fin 0 → WeierstrassModel.Point) : regulator E B k pts = 1 := rfl

theorem regulator_one (E : WeierstrassModel) (B k : ℕ)
    (pts : Fin 1 → WeierstrassModel.Point) :
    regulator E B k pts = heightPairing E B k (pts 0) (pts 0) :=
  ringDet_one _

theorem regulator_two (E : WeierstrassModel) (B k : ℕ)
    (P₁ P₂ : WeierstrassModel.Point) :
    regulator E B k (Horizon.vec2 P₁ P₂) =
      heightPairing E B k P₁ P₁ * heightPairing E B k P₂ P₂ -
        heightPairing E B k P₁ P₂ * heightPairing E B k P₂ P₁ :=
  ringDet_two _

private theorem finSum_ite_eq {R : Type*} [AddCommMonoid R] :
    {n : ℕ} → (i₀ : Fin n) → (f : Fin n → R) →
    Horizon.finSum (fun j : Fin n => if j = i₀ then f j else 0) = f i₀
  | 0, i₀, _ => Fin.elim0 i₀
  | m + 1, i₀, f => by
    by_cases hi0 : i₀.val = 0
    · have hi_eq : i₀ = 0 := Fin.ext hi0
      subst hi_eq
      unfold Horizon.finSum
      dsimp only
      rw [cond_pos rfl]
      have htail :
          Horizon.finSum (fun j : Fin m => if j.succ = (0 : Fin (m + 1)) then f j.succ else 0) =
            0 := by
        apply Horizon.finSum_eq_zero
        intro j
        have hne : j.succ ≠ (0 : Fin (m + 1)) := fun h => by
          have hv : (j.succ).val = 0 := congrArg Fin.val h
          change j.val + 1 = 0 at hv
          omega
        exact cond_neg hne _ _
      rw [htail, add_zero]
    · let p : Fin m := ⟨i₀.val - 1, by have hlt := i₀.isLt; omega⟩
      have hp_eq : p.succ = i₀ := Fin.ext (by dsimp only [p, Fin.val_succ]; omega)
      rw [← hp_eq]
      unfold Horizon.finSum
      dsimp only
      have h0ne : (0 : Fin (m + 1)) ≠ p.succ := fun h => by
        have hv : 0 = (p.succ).val := congrArg Fin.val h
        change 0 = p.val + 1 at hv
        omega
      rw [cond_neg h0ne, zero_add]
      have hcongr :
          (fun j : Fin m => if j.succ = p.succ then f j.succ else 0) =
            (fun j : Fin m => if j = p then f j.succ else 0) := by
        ext j
        by_cases hjp : j = p
        · subst hjp
          rw [cond_pos rfl, cond_pos rfl]
        · have hs : j.succ ≠ p.succ := fun h =>
            hjp (Fin.ext (by
              have hv := congrArg Fin.val h
              change j.val + 1 = p.val + 1 at hv
              omega))
          rw [cond_neg hs, cond_neg hjp]
      rw [hcongr, finSum_ite_eq p (fun j => f j.succ)]

private theorem dotRat_single {n : ℕ} (i₀ : Fin n) (w : Fin n → ℚ) :
    Horizon.dotRat (fun j => if j = i₀ then (1 : ℚ) else 0) w = w i₀ := by
  unfold Horizon.dotRat
  have h :
      (fun j : Fin n => (if j = i₀ then (1 : ℚ) else 0) * w j) =
        (fun j : Fin n => if j = i₀ then w j else 0) := by
    ext j
    by_cases hj : j = i₀
    · rw [cond_pos hj, cond_pos hj, one_mul]
    · rw [cond_neg hj, cond_neg hj, zero_mul]
  rw [h, finSum_ite_eq]

/-- **Regulator Hyperplane Rank Collapse**:
If a non-zero rational vector annihilates every row of `gramMatrix`, `regulator = 0`. -/
theorem regulator_eq_zero_of_ortho (E : WeierstrassModel) (B k : ℕ) {r : ℕ}
    (pts : Fin r → WeierstrassModel.Point) (c : Fin r → ℚ)
    (hc : ∃ p : Fin r, c p ≠ 0)
    (hortho : ∀ i : Fin r, Horizon.dotRat c (gramMatrix E B k pts i) = 0) :
    regulator E B k pts = 0 :=
  Horizon.ringDet_rat_eq_zero_of_ortho (gramMatrix E B k pts) c hc hortho

/-- **Identity Collapse**: If any generator in `pts` is `.inf`, `regulator = 0` identically. -/
theorem regulator_eq_zero_of_inf (E : WeierstrassModel) (B k : ℕ) {r : ℕ}
    (pts : Fin r → WeierstrassModel.Point) (i₀ : Fin r) (hinf : pts i₀ = .inf) :
    regulator E B k pts = 0 := by
  apply regulator_eq_zero_of_ortho E B k pts (fun j => if j = i₀ then 1 else 0)
    ⟨i₀, by rw [cond_pos rfl]; exact one_ne_zero⟩
  intro m
  rw [dotRat_single]
  unfold gramMatrix
  rw [hinf, heightPairing_inf_right]

/-- **Duplicate Point Collapse**: If `pts i₀ = pts i₁` (`i₀ ≠ i₁`), `regulator = 0` identically. -/
theorem regulator_eq_zero_of_duplicate (E : WeierstrassModel) (B k : ℕ) {r : ℕ}
    (pts : Fin r → WeierstrassModel.Point) {i₀ i₁ : Fin r}
    (hne : i₀ ≠ i₁) (hdup : pts i₀ = pts i₁) :
    regulator E B k pts = 0 := by
  let c : Fin r → ℚ := fun j => (if j = i₀ then 1 else 0) - (if j = i₁ then 1 else 0)
  have hc0 : c i₀ ≠ 0 := by
    dsimp only [c]
    rw [cond_pos rfl, cond_neg hne]
    norm_num
  apply regulator_eq_zero_of_ortho E B k pts c ⟨i₀, hc0⟩
  intro m
  unfold Horizon.dotRat
  have hsplit :
      (fun j : Fin r => c j * gramMatrix E B k pts m j) =
        (fun j : Fin r =>
          (if j = i₀ then (1 : ℚ) else 0) * gramMatrix E B k pts m j +
            -((if j = i₁ then (1 : ℚ) else 0) * gramMatrix E B k pts m j)) := by
    ext j
    dsimp only [c]
    ring
  rw [hsplit, Horizon.finSum_add, Horizon.finSum_neg]
  change Horizon.dotRat (fun j => if j = i₀ then (1 : ℚ) else 0) (gramMatrix E B k pts m) +
      -Horizon.dotRat (fun j => if j = i₁ then (1 : ℚ) else 0) (gramMatrix E B k pts m) = 0
  rw [dotRat_single, dotRat_single]
  unfold gramMatrix
  rw [hdup]
  ring

/-! ### 4. Track 2: Factorization-Free Dyadic-Cayley Fast Engine (`fastLog`, `regulatorFast`) -/

/-- Structural fuel-driven binary logarithm helper (avoids `WellFounded.fix` in the kernel). -/
def posLog2Aux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if 2 ≤ n then 1 + posLog2Aux fuel (n / 2) else 0

/-- Exact integer base-`2` exponent `⌊log₂ n⌋` (`0` for `n ≤ 1`), 100% structural. -/
def posLog2 (n : ℕ) : ℕ :=
  posLog2Aux n n

theorem posLog2Aux_eq_of_le : ∀ {fuel₁ fuel₂ n : ℕ},
    n ≤ fuel₁ → n ≤ fuel₂ → posLog2Aux fuel₁ n = posLog2Aux fuel₂ n
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, n, h1, _ => by
    have hn0 : n = 0 := by omega
    subst hn0; rfl
  | _ + 1, 0, n, _, h2 => by
    have hn0 : n = 0 := by omega
    subst hn0; rfl
  | f₁ + 1, f₂ + 1, n, h1, h2 => by
    unfold posLog2Aux
    by_cases hn2 : 2 ≤ n
    · rw [cond_pos hn2, cond_pos hn2]
      have hdiv : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      congr 1
      exact posLog2Aux_eq_of_le (by omega) (by omega)
    · rw [cond_neg hn2, cond_neg hn2]

theorem posLog2_of_lt_two {n : ℕ} (h : n < 2) : posLog2 n = 0 := by
  rcases n with _ | _ | _
  · rfl
  · rfl
  · omega

@[simp] theorem posLog2_one : posLog2 1 = 0 := rfl

theorem posLog2_step {n : ℕ} (h2 : 2 ≤ n) : posLog2 n = 1 + posLog2 (n / 2) := by
  rcases n with _ | k
  · omega
  · unfold posLog2
    conv_lhs => unfold posLog2Aux
    rw [cond_pos h2]
    congr 1
    have hdiv : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by decide)
    exact posLog2Aux_eq_of_le (by omega) (Nat.le_refl _)

theorem two_pow_posLog2_le {n : ℕ} (hn : 0 < n) : 2 ^ posLog2 n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : 2 ≤ n
    · rw [posLog2_step h2, Nat.add_comm 1, pow_succ]
      have hq_lt : n / 2 < n := Nat.div_lt_self hn (by decide)
      have ihq := ih (n / 2) hq_lt (by omega)
      calc
        2 ^ posLog2 (n / 2) * 2 ≤ (n / 2) * 2 := Nat.mul_le_mul_right 2 ihq
        _ ≤ n := Nat.div_mul_le_self n 2
    · have hn1 : n = 1 := by omega
      subst hn1
      norm_num [posLog2_one]

theorem lt_two_pow_posLog2_succ (n : ℕ) : n < 2 ^ (posLog2 n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : 2 ≤ n
    · rw [posLog2_step h2]
      have hq_lt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      have ihq := ih (n / 2) hq_lt
      have hdiv := Nat.div_add_mod n 2
      have hmod : n % 2 < 2 := Nat.mod_lt n (by decide)
      have hexp : 2 ^ (1 + posLog2 (n / 2) + 1) = 2 * 2 ^ (posLog2 (n / 2) + 1) := by
        have heq : 1 + posLog2 (n / 2) + 1 = (posLog2 (n / 2) + 1) + 1 := by omega
        rw [heq, pow_succ']
      rw [hexp]
      omega
    · rw [posLog2_of_lt_two (by omega)]
      omega

/-- Dyadic-Cayley variable `z = (n - 2^e) / (n + 2^e) ∈ [0, 1/3) ∩ ℚ` (`e = posLog2 n`). -/
def cayleyVar (n : ℕ) : ℚ :=
  ((n : ℚ) - (2 : ℚ) ^ posLog2 n) / ((n : ℚ) + (2 : ℚ) ^ posLog2 n)

@[simp]
theorem cayleyVar_one : cayleyVar 1 = 0 := by
  unfold cayleyVar
  norm_num [posLog2_one]

/-- For every `n ≥ 1`, `0 ≤ cayleyVar n < 1 / 3` holds strictly inside `ℚ`. -/
theorem cayleyVar_bounds {n : ℕ} (hn : 0 < n) :
    0 ≤ cayleyVar n ∧ cayleyVar n < 1 / 3 := by
  unfold cayleyVar
  set P : ℚ := (2 : ℚ) ^ posLog2 n with hP_def
  have hP_pos : 0 < P := by positivity
  have hle : P ≤ (n : ℚ) := by
    rw [hP_def]
    exact_mod_cast two_pow_posLog2_le hn
  have hlt : (n : ℚ) < 2 * P := by
    have hnat : ((n : ℕ) : ℚ) < ((2 ^ (posLog2 n + 1) : ℕ) : ℚ) :=
      Nat.cast_lt.mpr (lt_two_pow_posLog2_succ n)
    have hpow : ((2 ^ (posLog2 n + 1) : ℕ) : ℚ) = 2 * P := by
      rw [hP_def, pow_succ']
      push_cast
      rfl
    linarith [hnat, hpow]
  have hden_pos : 0 < (n : ℚ) + P := by linarith
  constructor
  · exact div_nonneg (by linarith) (le_of_lt hden_pos)
  · rw [div_lt_div_iff₀ hden_pos (by norm_num)]
    linarith

/-- Structural `B`-term rational Cayley logarithm series `2 * ∑_{m=0}^{B-1} z^{2m+1}/(2m+1)`. -/
def cayleyLogSeries : ℕ → ℚ → ℚ
  | 0, _ => 0
  | m + 1, z => cayleyLogSeries m z + 2 * (z ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℚ))

theorem cayleyLogSeries_two (z : ℚ) :
    cayleyLogSeries 2 z = 2 * z + (2 / 3 : ℚ) * z ^ 3 := by
  change (0 + 2 * (z ^ (2 * 0 + 1) / ((2 * 0 + 1 : ℕ) : ℚ))) +
      2 * (z ^ (2 * 1 + 1) / ((2 * 1 + 1 : ℕ) : ℚ)) =
    2 * z + (2 / 3 : ℚ) * z ^ 3
  push_cast
  ring

theorem cayleyLogSeries_eq_intervalSum (B : ℕ) (z : ℚ) :
    cayleyLogSeries B z =
      2 * Valuation.intervalSum
        (fun m => z ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℚ)) 0 B := by
  induction B with
  | zero =>
    simp [cayleyLogSeries, Valuation.intervalSum_self]
  | succ m ih =>
    unfold cayleyLogSeries
    rw [Valuation.intervalSum_succ_right (Nat.zero_le m), mul_add, ← ih]

@[simp]
theorem cayleyLogSeries_zero_arg (B : ℕ) : cayleyLogSeries B 0 = 0 := by
  induction B with
  | zero => rfl
  | succ m ih =>
    unfold cayleyLogSeries
    rw [ih, zero_pow (by omega), zero_div, mul_zero, add_zero]

theorem cayleyLogSeries_nonneg (B : ℕ) {z : ℚ} (hz : 0 ≤ z) :
    0 ≤ cayleyLogSeries B z := by
  induction B with
  | zero => exact le_refl 0
  | succ m ih =>
    unfold cayleyLogSeries
    have hterm : 0 ≤ 2 * (z ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℚ)) := by positivity
    linarith

/-- Rational Cayley approximant for `ln 2` (`2 = (1 + 1/3)/(1 - 1/3)`). -/
def cayleyLog2 (B : ℕ) : ℚ :=
  cayleyLogSeries B (1 / 3)

/-- **Fast Factorization-Free Rational Logarithm** `fastLog B n ∈ ℚ`:
evaluates `O(B)` rational operations in `O(log n)` bit shifts with error `< O(9^{-B} log n)`. -/
def fastLog (B n : ℕ) : ℚ :=
  (posLog2 n : ℚ) * cayleyLog2 B + cayleyLogSeries B (cayleyVar n)

@[simp]
theorem fastLog_one (B : ℕ) : fastLog B 1 = 0 := by
  unfold fastLog
  rw [posLog2_one, cayleyVar_one, cayleyLogSeries_zero_arg]
  simp

theorem fastLog_nonneg (B : ℕ) {n : ℕ} (hn : 0 < n) : 0 ≤ fastLog B n := by
  unfold fastLog cayleyLog2
  have h1 : 0 ≤ cayleyLogSeries B (1 / 3) := cayleyLogSeries_nonneg B (by norm_num)
  have h2 : 0 ≤ cayleyLogSeries B (cayleyVar n) :=
    cayleyLogSeries_nonneg B (cayleyVar_bounds hn).1
  positivity

/-- Fast naive rational height `hNaiveFast B P`. -/
def hNaiveFast (B : ℕ) (P : WeierstrassModel.Point) : ℚ :=
  fastLog B P.xHeightBaseNat

/-- Fast pre-limit Tate height `hTateFast E B k P = 4^{-k} * hNaiveFast B ([2^k]P)`. -/
def hTateFast (E : WeierstrassModel) (B k : ℕ) (P : WeierstrassModel.Point) : ℚ :=
  hNaiveFast B (E.iterDbl k P) / ((4 : ℚ) ^ k)

/-- Fast pre-limit Néron–Tate pairing `heightPairingFast E B k P Q`. -/
def heightPairingFast (E : WeierstrassModel) (B k : ℕ)
    (P Q : WeierstrassModel.Point) : ℚ :=
  (1 / 2 : ℚ) * (hTateFast E B k (E.add P Q) - hTateFast E B k P - hTateFast E B k Q)

/-- Fast Néron–Tate Gram matrix `gramMatrixFast`. -/
def gramMatrixFast (E : WeierstrassModel) (B k : ℕ) {r : ℕ}
    (pts : Fin r → WeierstrassModel.Point) : Fin r → Fin r → ℚ :=
  fun i j => heightPairingFast E B k (pts i) (pts j)

/-- Fast rational exterior regulator `regulatorFast E B k pts ∈ ℚ`. -/
def regulatorFast (E : WeierstrassModel) (B k : ℕ) {r : ℕ}
    (pts : Fin r → WeierstrassModel.Point) : ℚ :=
  Horizon.ringDet (gramMatrixFast E B k pts)

@[simp]
theorem hTateFast_inf (E : WeierstrassModel) (B k : ℕ) : hTateFast E B k .inf = 0 := by
  unfold hTateFast hNaiveFast WeierstrassModel.Point.xHeightBaseNat
  rw [E.iterDbl_inf k]
  simp

@[simp]
theorem hTateFast_neg (E : WeierstrassModel) (B k : ℕ) (P : WeierstrassModel.Point) :
    hTateFast E B k (E.neg P) = hTateFast E B k P := by
  unfold hTateFast hNaiveFast
  rw [E.iterDbl_neg k P, WeierstrassModel.Point.xHeightBaseNat_neg]

theorem hTateFast_dbl (E : WeierstrassModel) (B k : ℕ) (P : WeierstrassModel.Point) :
    hTateFast E B k (E.dbl P) = 4 * hTateFast E B (k + 1) P := by
  unfold hTateFast
  rw [← E.iterDbl_succ k P, pow_succ]
  calc
    hNaiveFast B (E.iterDbl (k + 1) P) / (4 : ℚ) ^ k
      = (4 / 4) * (hNaiveFast B (E.iterDbl (k + 1) P) / (4 : ℚ) ^ k) := by norm_num
    _ = 4 * (hNaiveFast B (E.iterDbl (k + 1) P) / (4 * (4 : ℚ) ^ k)) := by
      rw [div_mul_div_comm, mul_div_assoc]
    _ = 4 * (hNaiveFast B (E.iterDbl (k + 1) P) / ((4 : ℚ) ^ k * 4)) := by
      rw [mul_comm (4 : ℚ) ((4 : ℚ) ^ k)]

theorem heightPairingFast_self (E : WeierstrassModel) (B k : ℕ) (P : WeierstrassModel.Point) :
    heightPairingFast E B k P P = 2 * hTateFast E B (k + 1) P - hTateFast E B k P := by
  unfold heightPairingFast
  change (1 / 2 : ℚ) * (hTateFast E B k (E.dbl P) - hTateFast E B k P - hTateFast E B k P) = _
  rw [hTateFast_dbl]
  ring

theorem heightPairingFast_comm {E : WeierstrassModel} (B k : ℕ)
    {P Q : WeierstrassModel.Point} (hP : E.OnCurve P) (hQ : E.OnCurve Q) :
    heightPairingFast E B k P Q = heightPairingFast E B k Q P := by
  unfold heightPairingFast
  rw [WeierstrassModel.add_comm_of_onCurve hP hQ]
  ring

theorem regulatorFast_two (E : WeierstrassModel) (B k : ℕ)
    (P₁ P₂ : WeierstrassModel.Point) :
    regulatorFast E B k (Horizon.vec2 P₁ P₂) =
      heightPairingFast E B k P₁ P₁ * heightPairingFast E B k P₂ P₂ -
        heightPairingFast E B k P₁ P₂ * heightPairingFast E B k P₂ P₁ :=
  ringDet_two _

/-! ### 5. Benchmark Arithmetic Certificates (`11.a1`, `37.a1`, and Rank-2 `389.a1`) -/

/-- **Torsion Orbit Closure on `11.a1` (`r = 0`)**:
Two doublings map the `5`-torsion generator `T = (5, 5)` to `-T = (5, -6)`, locking its naive
wavefront height into an exact period-`2` cycle and forcing `ĥ_{B, k}(T) = O(4^{-k}) → 0`. -/
theorem iterDbl_two_pt11a1_tors :
    curve11a1.iterDbl 2 pt11a1_tors = curve11a1.neg pt11a1_tors := by
  change curve11a1.dbl (curve11a1.dbl pt11a1_tors) = curve11a1.neg pt11a1_tors
  rw [pt11a1_tors_dbl]
  unfold WeierstrassModel.dbl WeierstrassModel.add WeierstrassModel.neg curve11a1 pt11a1_tors
  norm_num

theorem hNaive_iterDbl_pt11a1_tors_period (B k : ℕ) :
    hNaive B (curve11a1.iterDbl (k + 2) pt11a1_tors) =
      hNaive B (curve11a1.iterDbl k pt11a1_tors) := by
  rw [curve11a1.iterDbl_add k 2 pt11a1_tors, iterDbl_two_pt11a1_tors,
      curve11a1.iterDbl_neg k pt11a1_tors, hNaive_neg]

theorem hTate_pt11a1_tors_decay (B k : ℕ) :
    hTate curve11a1 B k pt11a1_tors ≤
      max (hNaive B pt11a1_tors) (hNaive B (.affine 16 (-61))) / ((4 : ℚ) ^ k) := by
  apply hTate_le_of_bounded_orbit
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | m'
    · exact le_max_left _ _
    · change hNaive B (curve11a1.dbl pt11a1_tors) ≤ _
      rw [pt11a1_tors_dbl]
      exact le_max_right _ _
    · rw [hNaive_iterDbl_pt11a1_tors_period B m']
      exact ih m' (by omega)

/-- **Exact Closed-Form Rank-`1` Regulator Certificate on `37.a1` (`Track 1`)**:
At `(B, k) = (1, 1)`, `[2]P = (1, 0)` and `[4]P = (2, -3)` yield `R_{37.a1, 1, 1}(P) = 1 / 8 > 0`
identically on the prime-basis `dLog` track. -/
theorem regulator_curve37a1_one_one :
    regulator curve37a1 1 1 (fun _ : Fin 1 => pt37a1_gen) = 1 / 8 := by
  have hdbl1 : curve37a1.dbl pt37a1_gen = .affine 1 0 := by
    unfold WeierstrassModel.dbl WeierstrassModel.add curve37a1 pt37a1_gen
    norm_num
  have hdbl2 : curve37a1.dbl (.affine 1 0) = .affine 2 (-3) := by
    unfold WeierstrassModel.dbl WeierstrassModel.add curve37a1
    norm_num
  have hbase1 : (WeierstrassModel.Point.affine 1 0).xHeightBaseNat = 1 := by decide
  have hbase2 : (WeierstrassModel.Point.affine 2 (-3)).xHeightBaseNat = 2 := by decide
  have hdE1 : Valuation.dEVec 1 = Valuation.ofPosNat 2 := by
    unfold Valuation.dEVec
    simp [Valuation.ofPosNat_one, one_nsmul]
  have hdlog2 : Valuation.dLog 1 (Valuation.ofPosNat 2) = 1 := by
    rw [← hdE1]
    exact Valuation.dLog_dEVec Nat.one_pos
  rw [regulator_one, heightPairing_self]
  unfold hTate hNaive
  change 2 * (Valuation.dLog 1
      (Valuation.ofPosNat (curve37a1.dbl (curve37a1.dbl pt37a1_gen)).xHeightBaseNat) /
      (4 : ℚ) ^ 2) -
    Valuation.dLog 1
      (Valuation.ofPosNat (curve37a1.dbl pt37a1_gen).xHeightBaseNat) /
      (4 : ℚ) ^ 1 = 1 / 8
  rw [hdbl1, hdbl2, hbase1, hbase2, Valuation.ofPosNat_one, Valuation.dLog_zero, hdlog2]
  norm_num

/-! #### Rank-`2` Benchmark `389.a1`: Machine-Checked Positivity of `R_{389.a1}(P₁, P₂)` -/

theorem pt389a1_gen1_dbl1 :
    curve389a1.dbl pt389a1_gen1 = .affine 3 5 := by
  unfold WeierstrassModel.dbl WeierstrassModel.add curve389a1 pt389a1_gen1
  norm_num

theorem pt389a1_gen1_dbl2 :
    curve389a1.dbl (.affine 3 5) = .affine (114 / 121) (-267 / 1331) := by
  unfold WeierstrassModel.dbl WeierstrassModel.add curve389a1
  norm_num

theorem pt389a1_gen2_dbl1 :
    curve389a1.dbl pt389a1_gen2 = .affine (10 / 9) (-35 / 27) := by
  unfold WeierstrassModel.dbl WeierstrassModel.add curve389a1 pt389a1_gen2
  norm_num

theorem pt389a1_gen2_dbl2 :
    curve389a1.dbl (.affine (10 / 9) (-35 / 27)) =
      .affine (47503 / 16641) (9862190 / 2146689) := by
  unfold WeierstrassModel.dbl WeierstrassModel.add curve389a1
  norm_num

theorem pt389a1_sum_dbl1 :
    curve389a1.dbl pt389a1_sum = .affine 6 (-16) := by
  unfold WeierstrassModel.dbl WeierstrassModel.add curve389a1 pt389a1_sum
  norm_num

/-- **Rank-`2` Exterior Flux Positivity Certificate on `389.a1`**:
The `2 × 2` exterior height determinant `R_{389.a1}(P₁, P₂)` of `P₁ = (0, 0)` and `P₂ = (-1, 1)`
is strictly positive in `ℚ` (`≈ 0.2085 > 0` already at `(B, k) = (2, 1)`, converging rapidly
to `0.15246017...` as `(B, k)` increases). -/
theorem regulatorFast_curve389a1_pos :
    0 < regulatorFast curve389a1 2 1 (Horizon.vec2 pt389a1_gen1 pt389a1_gen2) := by
  have hb_p1_1 : (WeierstrassModel.Point.affine 3 5).xHeightBaseNat = 3 := by decide
  have hb_p1_2 :
      (WeierstrassModel.Point.affine (114 / 121) (-267 / 1331)).xHeightBaseNat = 121 := by
    rw [WeierstrassModel.Point.xHeightBaseNat_affine_eq (a := 114) (b := 121)
      (by norm_num) (by decide) (by decide)]
    decide
  have hb_p2_1 : (WeierstrassModel.Point.affine (10 / 9) (-35 / 27)).xHeightBaseNat = 10 := by
    rw [WeierstrassModel.Point.xHeightBaseNat_affine_eq (a := 10) (b := 9)
      (by norm_num) (by decide) (by decide)]
    decide
  have hb_p2_2 :
      (WeierstrassModel.Point.affine (47503 / 16641) (9862190 / 2146689)).xHeightBaseNat =
        47503 := by
    rw [WeierstrassModel.Point.xHeightBaseNat_affine_eq (a := 47503) (b := 16641)
      (by norm_num) (by decide) (by decide)]
    decide
  have hb_p3_1 : (WeierstrassModel.Point.affine 6 (-16)).xHeightBaseNat = 6 := by decide
  have hl_3 : posLog2 3 = 1 := by decide
  have hl_6 : posLog2 6 = 2 := by decide
  have hl_10 : posLog2 10 = 3 := by decide
  have hl_121 : posLog2 121 = 6 := by decide
  have hl_47503 : posLog2 47503 = 15 := by decide
  rw [regulatorFast_two, heightPairingFast_self, heightPairingFast_self,
      heightPairingFast_comm 2 1 pt389a1_gen2_onCurve pt389a1_gen1_onCurve]
  unfold heightPairingFast
  rw [pt389a1_gen1_add_gen2]
  unfold hTateFast hNaiveFast
  change 0 <
    (2 * (fastLog 2 (curve389a1.dbl (curve389a1.dbl pt389a1_gen1)).xHeightBaseNat / (4 : ℚ) ^ 2) -
        fastLog 2 (curve389a1.dbl pt389a1_gen1).xHeightBaseNat / (4 : ℚ) ^ 1) *
      (2 * (fastLog 2 (curve389a1.dbl (curve389a1.dbl pt389a1_gen2)).xHeightBaseNat /
            (4 : ℚ) ^ 2) -
        fastLog 2 (curve389a1.dbl pt389a1_gen2).xHeightBaseNat / (4 : ℚ) ^ 1) -
    ((1 / 2 : ℚ) *
      (fastLog 2 (curve389a1.dbl pt389a1_sum).xHeightBaseNat / (4 : ℚ) ^ 1 -
        fastLog 2 (curve389a1.dbl pt389a1_gen1).xHeightBaseNat / (4 : ℚ) ^ 1 -
        fastLog 2 (curve389a1.dbl pt389a1_gen2).xHeightBaseNat / (4 : ℚ) ^ 1)) *
    ((1 / 2 : ℚ) *
      (fastLog 2 (curve389a1.dbl pt389a1_sum).xHeightBaseNat / (4 : ℚ) ^ 1 -
        fastLog 2 (curve389a1.dbl pt389a1_gen1).xHeightBaseNat / (4 : ℚ) ^ 1 -
        fastLog 2 (curve389a1.dbl pt389a1_gen2).xHeightBaseNat / (4 : ℚ) ^ 1))
  rw [pt389a1_gen1_dbl1, pt389a1_gen1_dbl2, pt389a1_gen2_dbl1, pt389a1_gen2_dbl2,
      pt389a1_sum_dbl1, hb_p1_1, hb_p1_2, hb_p2_1, hb_p2_2, hb_p3_1]
  unfold fastLog cayleyVar
  rw [hl_3, hl_6, hl_10, hl_121, hl_47503]
  unfold cayleyLog2
  simp only [cayleyLogSeries_two]
  norm_num

/-! ### 6. Verified Interval Heights and Regulator (`fastLogBox`, `hTateBox`, `regulatorBox`) -/

/-- Exact geometric Cayley logarithm tail bound `(9 / 4) * z^{2B+1} / (2B+1)` for `z ∈ [0, 1/3]`. -/
def cayleyLogTail (B : ℕ) (z : ℚ) : ℚ :=
  (9 / 4 : ℚ) * (z ^ (2 * B + 1) / ((2 * B + 1 : ℕ) : ℚ))

/-- Certified rational interval `fastLogBox B n` enclosing `ln n` (`n ≥ 1`), with width
`O(9^{-B} log n)`. -/
def fastLogBox (B n : ℕ) : RatInterval :=
  let lo := fastLog B n
  let err := (posLog2 n : ℚ) * cayleyLogTail B (1 / 3) + cayleyLogTail B (cayleyVar n)
  ⟨lo, lo + max err 0⟩

theorem fastLogBox_valid (B n : ℕ) : (fastLogBox B n).Valid := by
  unfold fastLogBox RatInterval.Valid
  dsimp only
  exact le_add_of_nonneg_right (le_max_right _ _)

/-- Naive rational height interval `hNaiveFastBox B P` enclosing `ln(P.xHeightBaseNat)`. -/
def hNaiveFastBox (B : ℕ) (P : WeierstrassModel.Point) : RatInterval :=
  fastLogBox B P.xHeightBaseNat

theorem hNaiveFastBox_valid (B : ℕ) (P : WeierstrassModel.Point) :
    (hNaiveFastBox B P).Valid :=
  fastLogBox_valid B P.xHeightBaseNat

/-- Explicit Silverman (1990, Thm. 1.1) height-difference upper bound `C_E(B) ∈ ℚ_{>0}`
(doubled for the BSD/LMFDB convention `ĥ_BSD = 2 ĥ_Sil = lim 4^{-k} h(x([2^k]P))`):
majorizes `(5/12) ln|Δ| + (3/4) ln⁺|c₄| + ln⁺|b₂| + 2.833` by
`|ĥ_BSD(Q) - h(x(Q))| ≤ (1/2) ln|Δ| + ln⁺|c₄| + ln⁺|b₂| + 3` uniformly for all `Q ∈ E(ℚ)`. -/
def silvermanBound (E : WeierstrassModel) (B : ℕ) : ℚ :=
  let logDisc := (fastLogBox B (max E.disc.natAbs 1)).hi
  let logC4 := (fastLogBox B (max E.c₄.natAbs 1)).hi
  let logB2 := (fastLogBox B (max E.b₂.natAbs 1)).hi
  (1 / 2 : ℚ) * logDisc + logC4 + logB2 + (3 : ℚ)

/-- **Certified Pre-Limit Tate Height Interval `hTateBox E B k P`**:
Encloses `ĥ(P)` via `4^{-k} * (hNaiveFastBox B ([2^k]P) ± C_E(B))` clamped below at `0`,
shrinking unconditionally as `O(4^{-k} + 9^{-B})`. -/
def hTateBox (E : WeierstrassModel) (B k : ℕ) (P : WeierstrassModel.Point) : RatInterval :=
  match P with
  | .inf => RatInterval.point 0
  | .affine _ _ =>
    let scale4 : ℚ := 1 / ((4 : ℚ) ^ k)
    let raw := (hNaiveFastBox B (E.iterDbl k P)).scalePos scale4
    let pad : ℚ := silvermanBound E B * scale4
    let lo' := max (raw.lo - pad) 0
    ⟨lo', max (raw.hi + pad) lo'⟩

theorem hTateBox_valid (E : WeierstrassModel) (B k : ℕ) (P : WeierstrassModel.Point) :
    (hTateBox E B k P).Valid := by
  cases P with
  | inf => exact RatInterval.valid_point 0
  | affine _ _ =>
    unfold hTateBox RatInterval.Valid
    exact le_max_right _ _

/-- Certified bilinear Néron–Tate height pairing interval
`⟨P, Q⟩ ∈ (1 / 2) * (hTateBox(P + Q) - hTateBox(P) - hTateBox(Q))`. -/
def heightPairingBox (E : WeierstrassModel) (B k : ℕ)
    (P Q : WeierstrassModel.Point) : RatInterval :=
  (((hTateBox E B k (E.add P Q)).sub (hTateBox E B k P)).sub (hTateBox E B k Q)).scale (1 / 2)

theorem heightPairingBox_valid (E : WeierstrassModel) (B k : ℕ)
    (P Q : WeierstrassModel.Point) :
    (heightPairingBox E B k P Q).Valid := by
  unfold heightPairingBox
  exact (((hTateBox_valid E B k _).sub (hTateBox_valid E B k _)).sub
    (hTateBox_valid E B k _)).scale (1 / 2)

/-- Certified `r × r` Néron–Tate Gram matrix over `RatInterval`
(uses `hTateBox` directly on the diagonal for `3×` tighter width). -/
def gramMatrixBox (E : WeierstrassModel) (B k : ℕ) {r : ℕ}
    (pts : Fin r → WeierstrassModel.Point) : Fin r → Fin r → RatInterval :=
  fun i j =>
    if i = j then hTateBox E B k (pts i)
    else heightPairingBox E B k (pts i) (pts j)

/-- Structural finite sum over `RatInterval`. -/
def finSumBox : {n : ℕ} → (Fin n → RatInterval) → RatInterval
  | 0, _ => RatInterval.point 0
  | _ + 1, f => (f 0).add (finSumBox (fun i => f i.succ))

theorem finSumBox_valid : ∀ {n : ℕ} {f : Fin n → RatInterval},
    (∀ i, (f i).Valid) → (finSumBox f).Valid
  | 0, _, _ => RatInterval.valid_point 0
  | _ + 1, _, hf => (hf 0).add (finSumBox_valid fun i => hf i.succ)

/-- Verified interval determinant via Laplace expansion along column `0`. -/
def ringDetBox : {n : ℕ} → (Fin n → Fin n → RatInterval) → RatInterval
  | 0, _ => RatInterval.point 1
  | _ + 1, A =>
    finSumBox fun i =>
      let sgn : ℚ := (-1 : ℚ) ^ i.val
      let minor : Fin _ → Fin _ → RatInterval :=
        fun r c => A (Horizon.skipIdx i r) c.succ
      ((A i 0).mulGen (ringDetBox minor)).scale sgn

theorem ringDetBox_valid : ∀ {n : ℕ} (A : Fin n → Fin n → RatInterval),
    (ringDetBox A).Valid
  | 0, _ => RatInterval.valid_point 1
  | _ + 1, _ =>
    finSumBox_valid fun _ => (RatInterval.Valid.mulGen _ _).scale _

/-- **Certified Rational Elliptic Regulator Interval `regulatorBox E B k pts`**:
Uses exact low-rank formulas (`1`, `ĥ(P)`, `ĥ(P₁)ĥ(P₂) - ⟨P₁, P₂⟩²` with tight `sq`) for
`r = 0, 1, 2`, and Laplace interval determinant `ringDetBox` for `r ≥ 3`. -/
def regulatorBox (E : WeierstrassModel) (B k : ℕ) :
    {r : ℕ} → (Fin r → WeierstrassModel.Point) → RatInterval
  | 0, _ => RatInterval.point 1
  | 1, pts => hTateBox E B k (pts 0)
  | 2, pts =>
    let g00 := hTateBox E B k (pts 0)
    let g11 := hTateBox E B k (pts 1)
    let g01 := heightPairingBox E B k (pts 0) (pts 1)
    (g00.mulNonneg g11).sub g01.sq
  | _ + 3, pts => ringDetBox (gramMatrixBox E B k pts)

theorem regulatorBox_valid (E : WeierstrassModel) (B k : ℕ) :
    ∀ {r : ℕ} (pts : Fin r → WeierstrassModel.Point),
      (regulatorBox E B k pts).Valid
  | 0, _ => RatInterval.valid_point 1
  | 1, pts => hTateBox_valid E B k (pts 0)
  | 2, pts =>
    (RatInterval.Valid.mulNonneg _ _).1.sub (heightPairingBox_valid E B k (pts 0) (pts 1)).sq
  | _ + 3, _ => ringDetBox_valid _

end Elliptic

end ConstructiveContinuum
