/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

public import ConstructiveContinuum.Expr.QPoly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical Computable Rational Functions and Difference Kernel (`QRatFunc`)

File path: `ConstructiveContinuum/Expr/QRatFunc.lean`

Second layer of the computable expression-algebra engine (`ConstructiveContinuum/Expr/`):

1. **Leading-Coefficient & Degree Laws on `QPoly`**: Multiplicativity of `leadingCoeff` and exact
   degree additivity, plus fuel-free Bézout `xgcd` on `QPoly`.
2. **Canonical `QRatFunc` (`ℚ(B)`)**: Reduced rational functions `num / den` with `den` monic and
   Bézout-coprime to `num`. Without invoking UFD, Bézout's identity yields **Cross-Multiplication
   Extensionality** (`eq_of_mul_eq : f.num * g.den = g.num * f.den → f = g`), giving `DecidableEq`,
   `CommRing`, `IsDomain`, and exact field inversion `f⁻¹` (`f * f⁻¹ = 1` for `f ≠ 0`).
3. **Asymptotic Sequence Identity (`eq_iff_eventually_eval_eq`)**: `f = g` iff `f(B) = g(B)` for
   all `B ≥ B₀`.
4. **Difference Operators (`shiftBy`, `shift`, `delta`) & Kernel Constancy**: Proves
   `delta f = 0 ↔ ∃ c : ℚ, f = const c`.
-/

@[expose] public section

namespace ConstructiveContinuum

namespace Expr

/-! ### 1. Leading Coefficient Laws and Bézout `xgcd` on `QPoly` -/

namespace QPoly

theorem mul_ne_zero_ring {p q : QPoly} (hp : p ≠ 0) (hq : q ≠ 0) : p * q ≠ 0 :=
  mul_ne_zero hp hq

theorem one_ne_zero_ring : (1 : QPoly) ≠ 0 := one_ne_zero

private theorem taylorShift_ne_zero (a : ℚ) {p : QPoly} (hp : p ≠ 0) :
    taylorShift a p ≠ 0 :=
  mt (taylorShift_eq_zero_iff a p).mp hp

private theorem coeffs_length_pos {p : QPoly} (hp : p ≠ 0) : 1 ≤ p.coeffs.length := by
  have hne : p.coeffs ≠ [] := mt (coeffs_eq_nil_iff p).mp hp
  cases h : p.coeffs with
  | nil => exact absurd h hne
  | cons _ _ => simp

private theorem listCoeff_listMul_eq_zero :
    ∀ (xs ys : List ℚ) (i : ℕ), xs.length + ys.length - 1 ≤ i →
      listCoeff (listMul xs ys) i = 0
  | [], _, _, _ => rfl
  | a :: rest, ys, i, hi => by
    have hlen : rest.length + ys.length ≤ i := by simp at hi; omega
    unfold listMul
    rw [listCoeff_listAdd, listCoeff_listSmul,
        listCoeff_eq_zero_of_ge ys i (by omega)]
    have h0 : a * 0 + listCoeff (0 :: listMul rest ys) i =
        listCoeff (0 :: listMul rest ys) i := by ring
    rw [h0]
    cases i with
    | zero => rfl
    | succ j =>
      exact listCoeff_listMul_eq_zero rest ys j (by omega)

private theorem listCoeff_listMul_top :
    ∀ {xs ys : List ℚ}, xs ≠ [] → ys ≠ [] →
      listCoeff (listMul xs ys) ((xs.length - 1) + (ys.length - 1)) =
        listLast xs * listLast ys
  | [], _, hxs, _ => absurd rfl hxs
  | [a], ys, _, hys => by
    have hidx : ([a].length - 1) + (ys.length - 1) = ys.length - 1 := by simp
    have hz : ∀ k, listCoeff [0] k = 0 := fun k => by cases k <;> rfl
    rw [hidx]
    unfold listMul
    rw [listCoeff_listAdd, listCoeff_listSmul, listCoeff_length_sub_one hys]
    have hnil : listMul [] ys = [] := rfl
    rw [hnil, hz]
    simp [listLast]
  | a :: b :: tail, ys, _, hys => by
    have hys_pos : 1 ≤ ys.length := by
      cases ys with
      | nil => exact absurd rfl hys
      | cons _ _ => simp
    have hlen1 : (a :: b :: tail).length - 1 = (b :: tail).length := by simp
    have hidx : (b :: tail).length + (ys.length - 1) =
        (((b :: tail).length - 1) + (ys.length - 1)) + 1 := by simp; omega
    rw [hlen1]
    unfold listMul
    rw [listCoeff_listAdd, listCoeff_listSmul,
        listCoeff_eq_zero_of_ge ys _ (by simp; omega)]
    have h0 : a * 0 + listCoeff (0 :: listMul (b :: tail) ys)
            ((b :: tail).length + (ys.length - 1)) =
        listCoeff (0 :: listMul (b :: tail) ys) ((b :: tail).length + (ys.length - 1)) := by ring
    rw [h0, hidx]
    change listCoeff (listMul (b :: tail) ys) (((b :: tail).length - 1) + (ys.length - 1)) =
      listLast (b :: tail) * listLast ys
    exact listCoeff_listMul_top (by simp) hys

theorem leadingCoeff_zero : (0 : QPoly).leadingCoeff = 0 := rfl

theorem const_leadingCoeff (c : ℚ) : (const c).leadingCoeff = c := by
  unfold const leadingCoeff ofList
  dsimp only [trimRight]
  split <;> simp_all [listLast]

theorem const_eq_zero_iff (c : ℚ) : const c = 0 ↔ c = 0 := by
  constructor
  · intro h
    have hev := congrArg (fun p : QPoly => p.eval 0) h
    simpa using hev
  · intro hc; subst hc
    exact eq_of_eval_eq fun x => by simp

theorem const_ne_zero {c : ℚ} (hc : c ≠ 0) : const c ≠ 0 :=
  mt (const_eq_zero_iff c).mp hc

theorem eq_const_of_length_le_one {p : QPoly} (h : p.coeffs.length ≤ 1) :
    p = const p.leadingCoeff := by
  cases hcs : p.coeffs with
  | nil =>
    have hp0 : p = 0 := (coeffs_eq_nil_iff p).mp hcs
    subst hp0
    exact ((const_eq_zero_iff 0).mpr rfl).symm
  | cons c rest =>
    rw [hcs] at h
    have hnil : rest = [] := by cases rest <;> simp at h ⊢
    subst hnil
    have hlc : p.leadingCoeff = c := by unfold leadingCoeff; rw [hcs]; rfl
    rw [hlc]
    apply eq_of_eval_eq
    intro x
    rw [eval_const]
    unfold eval
    rw [hcs]
    simp [hornerEval]

theorem mul_coeffs_length {p q : QPoly} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).coeffs.length = p.coeffs.length + q.coeffs.length - 1 := by
  have hxs : p.coeffs ≠ [] := mt (coeffs_eq_nil_iff p).mp hp
  have hys : q.coeffs ≠ [] := mt (coeffs_eq_nil_iff q).mp hq
  have hp_pos : 1 ≤ p.coeffs.length := coeffs_length_pos hp
  have hq_pos : 1 ≤ q.coeffs.length := coeffs_length_pos hq
  let top := (p.coeffs.length - 1) + (q.coeffs.length - 1)
  have htop_succ : top + 1 = p.coeffs.length + q.coeffs.length - 1 := by dsimp [top]; omega
  have hle : (p * q).coeffs.length ≤ top + 1 := by
    apply length_le_of_coeff_eq_zero
    intro i hi
    change (ofList (listMul p.coeffs q.coeffs)).coeff i = 0
    rw [coeff_ofList]
    exact listCoeff_listMul_eq_zero p.coeffs q.coeffs i (by omega)
  have htop_nz : (p * q).coeff top ≠ 0 := by
    change (ofList (listMul p.coeffs q.coeffs)).coeff top ≠ 0
    rw [coeff_ofList, listCoeff_listMul_top hxs hys]
    exact _root_.mul_ne_zero (leadingCoeff_ne_zero hp) (leadingCoeff_ne_zero hq)
  have hgt : top < (p * q).coeffs.length := by
    by_contra hnot
    exact htop_nz (coeff_eq_zero_of_ge (p * q) (by omega))
  omega

theorem leadingCoeff_mul {p q : QPoly} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).leadingCoeff = p.leadingCoeff * q.leadingCoeff := by
  have hxs : p.coeffs ≠ [] := mt (coeffs_eq_nil_iff p).mp hp
  have hys : q.coeffs ≠ [] := mt (coeffs_eq_nil_iff q).mp hq
  have hp_pos : 1 ≤ p.coeffs.length := coeffs_length_pos hp
  have hq_pos : 1 ≤ q.coeffs.length := coeffs_length_pos hq
  have hpq : p * q ≠ 0 := mul_ne_zero_ring hp hq
  rw [← coeff_natDegree hpq]
  unfold natDegree
  rw [mul_coeffs_length hp hq]
  have hdeg : p.coeffs.length + q.coeffs.length - 1 - 1 =
      (p.coeffs.length - 1) + (q.coeffs.length - 1) := by omega
  rw [hdeg]
  change (ofList (listMul p.coeffs q.coeffs)).coeff
    ((p.coeffs.length - 1) + (q.coeffs.length - 1)) = _
  rw [coeff_ofList]
  exact listCoeff_listMul_top hxs hys

theorem leadingCoeff_pow_of_monic {p : QPoly} (hp : p.leadingCoeff = 1) (m : ℕ) :
    (p ^ m).leadingCoeff = 1 := by
  have hp_ne : p ≠ 0 := fun h0 => by
    rw [h0, leadingCoeff_zero] at hp
    norm_num at hp
  induction m with
  | zero => exact const_leadingCoeff 1
  | succ k ih =>
    change ((p ^ k) * p).leadingCoeff = 1
    have hpk_ne : p ^ k ≠ 0 := pow_ne_zero hp_ne k
    rw [leadingCoeff_mul hpk_ne hp_ne, ih, hp, _root_.mul_one]

theorem div_mul_cancel_of_dvd {p g : QPoly} (hg : g ≠ 0) (hdvd : ∃ k : QPoly, p = k * g) :
    div p g * g = p := by
  obtain ⟨k, hk⟩ := hdvd
  have hdiv : p = div p g * g + mod p g := divMod_eq p g
  have hmod_eq : mod p g = (k - div p g) * g := by
    calc
      mod p g = p - div p g * g := by
        apply eq_of_eval_eq; intro x
        have hx := congrArg (fun u : QPoly => u.eval x) hdiv
        simp at hx ⊢; linarith
      _ = (k - div p g) * g := by rw [hk]; ring
  have hmod0 : mod p g = 0 := by
    by_contra hr
    have hkq : k - div p g ≠ 0 := fun h0 => hr (by rw [hmod_eq, h0]; ring)
    have hkq_pos : 1 ≤ (k - div p g).coeffs.length := coeffs_length_pos hkq
    have hlen : (mod p g).coeffs.length = (k - div p g).coeffs.length + g.coeffs.length - 1 := by
      rw [hmod_eq]
      exact mul_coeffs_length hkq hg
    have hlt := mod_length_lt (p := p) hg
    omega
  rw [hmod0, _root_.add_zero] at hdiv
  exact hdiv.symm

/-- Computable Extended Euclidean Algorithm returning `(g, u, v)` with `g` monic and
`u * a + v * b = g`. -/
def xgcd (a b : QPoly) : QPoly × QPoly × QPoly :=
  if _hb : b = 0 then
    if a = 0 then (0, 0, 0)
    else
      let invLc := const a.leadingCoeff⁻¹
      (invLc * a, invLc, 0)
  else
    let q := div a b
    let r := mod a b
    let res := xgcd b r
    (res.1, res.2.2, res.2.1 - res.2.2 * q)
termination_by b.coeffs.length
decreasing_by exact mod_length_lt _hb

theorem xgcd_spec (a b : QPoly) (hab : a ≠ 0 ∨ b ≠ 0) :
    (xgcd a b).1 ≠ 0 ∧
      (xgcd a b).1.leadingCoeff = 1 ∧
      (xgcd a b).2.1 * a + (xgcd a b).2.2 * b = (xgcd a b).1 ∧
      (∃ a' : QPoly, a = a' * (xgcd a b).1) ∧
      (∃ b' : QPoly, b = b' * (xgcd a b).1) := by
  by_cases hb : b = 0
  · have ha : a ≠ 0 := hab.resolve_right (not_not.mpr hb)
    rw [xgcd, dite_eq_left hb]
    simp only [ha, ↓reduceIte]
    have hc : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero ha
    have hcinv : a.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero hc
    have hconst_ne : const a.leadingCoeff⁻¹ ≠ 0 := const_ne_zero hcinv
    refine ⟨mul_ne_zero_ring hconst_ne ha, ?_, ?_, ?_, ?_⟩
    · rw [leadingCoeff_mul hconst_ne ha, const_leadingCoeff]
      exact inv_mul_cancel₀ hc
    · subst hb; ring
    · refine ⟨const a.leadingCoeff, ?_⟩
      apply eq_of_eval_eq; intro x
      simp only [eval_mul_ring, eval_const]
      rw [← _root_.mul_assoc, mul_inv_cancel₀ hc, _root_.one_mul]
    · refine ⟨0, ?_⟩
      subst hb; ring
  · rw [xgcd, dite_eq_right hb]
    dsimp only
    obtain ⟨hg_ne, hg_lc, hbez, ⟨b', hb'⟩, ⟨r', hr'⟩⟩ :=
      xgcd_spec b (mod a b) (Or.inl hb)
    have hdiv : a = div a b * b + mod a b := divMod_eq a b
    refine ⟨hg_ne, hg_lc, ?_, ?_, ⟨b', hb'⟩⟩
    · calc
        (xgcd b (mod a b)).2.2 * a +
            ((xgcd b (mod a b)).2.1 - (xgcd b (mod a b)).2.2 * div a b) * b
          = (xgcd b (mod a b)).2.2 * (div a b * b + mod a b) +
              ((xgcd b (mod a b)).2.1 - (xgcd b (mod a b)).2.2 * div a b) * b := by
              conv_lhs => arg 1; arg 2; rw [hdiv]
        _ = (xgcd b (mod a b)).2.1 * b + (xgcd b (mod a b)).2.2 * mod a b := by ring
        _ = (xgcd b (mod a b)).1 := hbez
    · refine ⟨div a b * b' + r', ?_⟩
      calc
        a = div a b * b + mod a b := hdiv
        _ = div a b * (b' * (xgcd b (mod a b)).1) + r' * (xgcd b (mod a b)).1 :=
            congrArg₂ (· + ·) (congrArg (div a b * ·) hb') hr'
        _ = (div a b * b' + r') * (xgcd b (mod a b)).1 := by ring
termination_by b.coeffs.length
decreasing_by exact mod_length_lt hb

end QPoly

/-! ### 2. Canonical Reduced Rational Functions (`QRatFunc`) & Field Operations -/

/-- Bézout coprimality certificate in `ℚ[B]`. -/
def IsCoprimePair (n d : QPoly) : Prop :=
  ∃ u v : QPoly, u * n + v * d = 1

/-- Canonical computable rational function `num(B) / den(B) ∈ ℚ(B)` in lowest monic terms. -/
structure QRatFunc where
  num : QPoly
  den : QPoly
  den_ne_zero : den ≠ 0
  den_monic : den.leadingCoeff = 1
  coprime : IsCoprimePair num den

namespace QRatFunc

@[ext]
theorem ext {f g : QRatFunc} (hn : f.num = g.num) (hd : f.den = g.den) : f = g := by
  cases f; cases g; cases hn; cases hd; rfl

instance instDecidableEq : DecidableEq QRatFunc := fun f g =>
  if h : f.num = g.num ∧ f.den = g.den then
    isTrue (ext h.1 h.2)
  else
    isFalse fun heq => h ⟨congrArg num heq, congrArg den heq⟩

/-- **Cross-Multiplication Extensionality (UFD-Free)**:
Two canonical rational functions agree iff `f.num * g.den = g.num * f.den`. -/
theorem eq_of_mul_eq {f g : QRatFunc} (h : f.num * g.den = g.num * f.den) : f = g := by
  obtain ⟨u₁, v₁, hb₁⟩ := f.coprime
  obtain ⟨u₂, v₂, hb₂⟩ := g.coprime
  let q₁ : QPoly := u₁ * g.num + v₁ * g.den
  let q₂ : QPoly := u₂ * f.num + v₂ * f.den
  have hdiv1 : g.den = q₁ * f.den := by
    dsimp [q₁]
    calc
      g.den = (u₁ * f.num + v₁ * f.den) * g.den := by rw [hb₁, _root_.one_mul]
      _ = u₁ * (f.num * g.den) + v₁ * g.den * f.den := by ring
      _ = u₁ * (g.num * f.den) + v₁ * g.den * f.den := by rw [h]
      _ = (u₁ * g.num + v₁ * g.den) * f.den := by ring
  have hdiv2 : f.den = q₂ * g.den := by
    dsimp [q₂]
    calc
      f.den = (u₂ * g.num + v₂ * g.den) * f.den := by rw [hb₂, _root_.one_mul]
      _ = u₂ * (g.num * f.den) + v₂ * f.den * g.den := by ring
      _ = u₂ * (f.num * g.den) + v₂ * f.den * g.den := by rw [← h]
      _ = (u₂ * f.num + v₂ * f.den) * g.den := by ring
  have hunit : q₂ * q₁ = 1 := by
    apply mul_right_cancel₀ f.den_ne_zero
    calc
      (q₂ * q₁) * f.den = q₂ * (q₁ * f.den) := by ring
      _ = q₂ * g.den := by rw [← hdiv1]
      _ = 1 * f.den := by rw [← hdiv2, _root_.one_mul]
  have hq₁_ne : q₁ ≠ 0 := fun h0 => QPoly.one_ne_zero_ring (by rw [← hunit, h0]; ring)
  have hq₂_ne : q₂ ≠ 0 := fun h0 => QPoly.one_ne_zero_ring (by rw [← hunit, h0]; ring)
  have hq₂_pos : 1 ≤ q₂.coeffs.length := QPoly.coeffs_length_pos hq₂_ne
  have hlen1 : (1 : QPoly).coeffs.length = 1 := by
    change (QPoly.ofList [1]).coeffs.length = 1
    simp [QPoly.ofList, trimRight]
  have hq₁_len : q₁.coeffs.length ≤ 1 := by
    have hm := QPoly.mul_coeffs_length hq₂_ne hq₁_ne
    rw [hunit, hlen1] at hm
    omega
  have hq₁_lc : q₁.leadingCoeff = 1 := by
    have hlc := congrArg QPoly.leadingCoeff hdiv1
    rw [g.den_monic, QPoly.leadingCoeff_mul hq₁_ne f.den_ne_zero,
        f.den_monic, _root_.mul_one] at hlc
    exact hlc.symm
  have hq₁_eq : q₁ = 1 := by
    rw [QPoly.eq_const_of_length_le_one hq₁_len, hq₁_lc]
    rfl
  have hden_eq : f.den = g.den := by
    rw [hdiv1, hq₁_eq, _root_.one_mul]
  have hnum_eq : f.num = g.num := by
    apply mul_right_cancel₀ f.den_ne_zero
    simpa [← hden_eq] using h
  exact ext hnum_eq hden_eq

def ofPoly (p : QPoly) : QRatFunc :=
  ⟨p, 1, QPoly.one_ne_zero_ring, QPoly.const_leadingCoeff 1, ⟨0, 1, by ring⟩⟩

def zero : QRatFunc := ofPoly 0
def one : QRatFunc := ofPoly 1
def const (c : ℚ) : QRatFunc := ofPoly (QPoly.const c)
def X : QRatFunc := ofPoly QPoly.X

def mkRatAux (n d : QPoly) (hd : d ≠ 0) : QRatFunc :=
  let res := QPoly.xgcd n d
  let g := res.1
  let n₁ := QPoly.div n g
  let d₁ := QPoly.div d g
  let c := d₁.leadingCoeff
  let invC := QPoly.const c⁻¹
  have hspec := QPoly.xgcd_spec n d (Or.inr hd)
  have hg_ne : g ≠ 0 := hspec.1
  have hd_eq : d₁ * g = d := QPoly.div_mul_cancel_of_dvd hg_ne hspec.2.2.2.2
  have hn_eq : n₁ * g = n := QPoly.div_mul_cancel_of_dvd hg_ne hspec.2.2.2.1
  have hd₁_ne : d₁ ≠ 0 := fun h0 => hd (by rw [← hd_eq, h0]; ring)
  have hc_ne : c ≠ 0 := QPoly.leadingCoeff_ne_zero hd₁_ne
  have hinvC_ne : invC ≠ 0 := QPoly.const_ne_zero (inv_ne_zero hc_ne)
  { num := invC * n₁
    den := invC * d₁
    den_ne_zero := QPoly.mul_ne_zero_ring hinvC_ne hd₁_ne
    den_monic := by
      rw [QPoly.leadingCoeff_mul hinvC_ne hd₁_ne, QPoly.const_leadingCoeff]
      exact inv_mul_cancel₀ hc_ne
    coprime := by
      have hbez1 : res.2.1 * n₁ + res.2.2 * d₁ = 1 := by
        apply mul_right_cancel₀ hg_ne
        calc
          (res.2.1 * n₁ + res.2.2 * d₁) * g
            = res.2.1 * (n₁ * g) + res.2.2 * (d₁ * g) := by ring
          _ = res.2.1 * n + res.2.2 * d := by rw [hn_eq, hd_eq]
          _ = 1 * g := by rw [hspec.2.2.1, _root_.one_mul]
      have hCc : QPoly.const c * invC = 1 :=
        QPoly.eq_of_eval_eq fun x => by simp [invC, mul_inv_cancel₀ hc_ne]
      refine ⟨res.2.1 * QPoly.const c, res.2.2 * QPoly.const c, ?_⟩
      calc
        (res.2.1 * QPoly.const c) * (invC * n₁) + (res.2.2 * QPoly.const c) * (invC * d₁)
          = (res.2.1 * n₁ + res.2.2 * d₁) * (QPoly.const c * invC) := by ring
        _ = 1 * 1 := by rw [hbez1, hCc]
        _ = 1 := _root_.one_mul 1 }

/-- Canonical rational-function constructor reducing `n / d` to lowest monic terms (`n / 0 = 0`). -/
def mkRat (n d : QPoly) : QRatFunc :=
  if hd : d = 0 then zero else mkRatAux n d hd

@[simp]
theorem mkRat_zero_right (n : QPoly) : mkRat n 0 = zero := dite_eq_left rfl

/-- Fundamental cross-multiplication identity of `mkRat` (`d ≠ 0`), plus divisibility of `d`. -/
theorem mkRat_spec {n d : QPoly} (hd : d ≠ 0) :
    (mkRat n d).num * d = n * (mkRat n d).den ∧
      ∃ k : QPoly, d = k * (mkRat n d).den := by
  unfold mkRat
  rw [dite_eq_right hd]
  unfold mkRatAux
  dsimp only
  let res := QPoly.xgcd n d
  have hspec := QPoly.xgcd_spec n d (Or.inr hd)
  have hg_ne : res.1 ≠ 0 := hspec.1
  have hn_eq : QPoly.div n res.1 * res.1 = n := QPoly.div_mul_cancel_of_dvd hg_ne hspec.2.2.2.1
  have hd_eq : QPoly.div d res.1 * res.1 = d := QPoly.div_mul_cancel_of_dvd hg_ne hspec.2.2.2.2
  have hd₁_ne : QPoly.div d res.1 ≠ 0 := fun h0 => hd (by rw [← hd_eq, h0]; ring)
  have hc_ne : (QPoly.div d res.1).leadingCoeff ≠ 0 := QPoly.leadingCoeff_ne_zero hd₁_ne
  have hCc : QPoly.const (QPoly.div d res.1).leadingCoeff *
      QPoly.const (QPoly.div d res.1).leadingCoeff⁻¹ = 1 :=
    QPoly.eq_of_eval_eq fun x => by simp [mul_inv_cancel₀ hc_ne]
  constructor
  · calc
      (QPoly.const (QPoly.div d res.1).leadingCoeff⁻¹ * QPoly.div n res.1) * d
        = (QPoly.const (QPoly.div d res.1).leadingCoeff⁻¹ * QPoly.div n res.1) *
            (QPoly.div d res.1 * res.1) := by conv_lhs => arg 2; rw [← hd_eq]
      _ = (QPoly.div n res.1 * res.1) *
            (QPoly.const (QPoly.div d res.1).leadingCoeff⁻¹ * QPoly.div d res.1) := by ring
      _ = n * (QPoly.const (QPoly.div d res.1).leadingCoeff⁻¹ * QPoly.div d res.1) := by
            rw [hn_eq]
  · refine ⟨QPoly.const (QPoly.div d res.1).leadingCoeff * res.1, ?_⟩
    calc
      d = 1 * (QPoly.div d res.1 * res.1) := by rw [hd_eq, _root_.one_mul]
      _ = (QPoly.const (QPoly.div d res.1).leadingCoeff *
            QPoly.const (QPoly.div d res.1).leadingCoeff⁻¹) *
            (QPoly.div d res.1 * res.1) := by rw [hCc]
      _ = (QPoly.const (QPoly.div d res.1).leadingCoeff * res.1) *
            (QPoly.const (QPoly.div d res.1).leadingCoeff⁻¹ * QPoly.div d res.1) := by ring

theorem mkRat_num_mul_den {n d : QPoly} (hd : d ≠ 0) :
    (mkRat n d).num * d = n * (mkRat n d).den := (mkRat_spec hd).1

theorem mkRat_eq_iff {n₁ d₁ n₂ d₂ : QPoly} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) :
    mkRat n₁ d₁ = mkRat n₂ d₂ ↔ n₁ * d₂ = n₂ * d₁ := by
  have h1 := mkRat_num_mul_den (n := n₁) hd₁
  have h2 := mkRat_num_mul_den (n := n₂) hd₂
  constructor
  · intro heq
    rw [heq] at h1
    apply mul_right_cancel₀ (mkRat n₂ d₂).den_ne_zero
    calc
      (n₁ * d₂) * (mkRat n₂ d₂).den = (n₁ * (mkRat n₂ d₂).den) * d₂ := by ring
      _ = ((mkRat n₂ d₂).num * d₁) * d₂ := by rw [← h1]
      _ = ((mkRat n₂ d₂).num * d₂) * d₁ := by ring
      _ = (n₂ * (mkRat n₂ d₂).den) * d₁ := by rw [h2]
      _ = (n₂ * d₁) * (mkRat n₂ d₂).den := by ring
  · intro hcross
    apply eq_of_mul_eq
    apply mul_right_cancel₀ (QPoly.mul_ne_zero_ring hd₁ hd₂)
    calc
      ((mkRat n₁ d₁).num * (mkRat n₂ d₂).den) * (d₁ * d₂)
        = ((mkRat n₁ d₁).num * d₁) * (mkRat n₂ d₂).den * d₂ := by ring
      _ = (n₁ * d₂) * (mkRat n₁ d₁).den * (mkRat n₂ d₂).den := by rw [h1]; ring
      _ = (n₂ * d₁) * (mkRat n₁ d₁).den * (mkRat n₂ d₂).den := by rw [hcross]
      _ = (n₂ * (mkRat n₂ d₂).den) * (mkRat n₁ d₁).den * d₁ := by ring
      _ = ((mkRat n₂ d₂).num * (mkRat n₁ d₁).den) * (d₁ * d₂) := by rw [← h2]; ring

@[simp]
theorem mkRat_num_den (f : QRatFunc) : mkRat f.num f.den = f :=
  eq_of_mul_eq (mkRat_num_mul_den f.den_ne_zero)

@[simp]
theorem mkRat_one_right (p : QPoly) : mkRat p 1 = ofPoly p :=
  mkRat_num_den (ofPoly p)

private theorem zero_eq_mkRat : zero = mkRat 0 1 := (mkRat_one_right 0).symm
private theorem one_eq_mkRat : one = mkRat 1 1 := (mkRat_one_right 1).symm
private theorem const_eq_mkRat (c : ℚ) : const c = mkRat (QPoly.const c) 1 :=
  (mkRat_one_right (QPoly.const c)).symm

@[simp]
theorem mkRat_zero_left (d : QPoly) : mkRat 0 d = zero := by
  by_cases hd : d = 0
  · subst hd; rfl
  · rw [zero_eq_mkRat, mkRat_eq_iff hd QPoly.one_ne_zero_ring]
    ring

def add (f g : QRatFunc) : QRatFunc :=
  mkRat (f.num * g.den + g.num * f.den) (f.den * g.den)

def neg (f : QRatFunc) : QRatFunc :=
  { num := -f.num
    den := f.den
    den_ne_zero := f.den_ne_zero
    den_monic := f.den_monic
    coprime := by
      obtain ⟨u, v, hb⟩ := f.coprime
      refine ⟨-u, v, ?_⟩
      calc
        (-u) * (-f.num) + v * f.den = u * f.num + v * f.den := by ring
        _ = 1 := hb }

def sub (f g : QRatFunc) : QRatFunc := add f (neg g)

def mul (f g : QRatFunc) : QRatFunc :=
  mkRat (f.num * g.num) (f.den * g.den)

def smul (c : ℚ) (f : QRatFunc) : QRatFunc := mul (const c) f

def pow : QRatFunc → ℕ → QRatFunc
  | _, 0 => one
  | f, n + 1 => mul (pow f n) f

def inv (f : QRatFunc) : QRatFunc := mkRat f.den f.num

def div (f g : QRatFunc) : QRatFunc := mul f (inv g)

theorem add_mkRat {n₁ d₁ n₂ d₂ : QPoly} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) :
    add (mkRat n₁ d₁) (mkRat n₂ d₂) = mkRat (n₁ * d₂ + n₂ * d₁) (d₁ * d₂) := by
  unfold add
  have h1 := mkRat_num_mul_den (n := n₁) hd₁
  have h2 := mkRat_num_mul_den (n := n₂) hd₂
  rw [mkRat_eq_iff
      (QPoly.mul_ne_zero_ring (mkRat n₁ d₁).den_ne_zero (mkRat n₂ d₂).den_ne_zero)
      (QPoly.mul_ne_zero_ring hd₁ hd₂)]
  calc
    ((mkRat n₁ d₁).num * (mkRat n₂ d₂).den + (mkRat n₂ d₂).num * (mkRat n₁ d₁).den) * (d₁ * d₂)
      = ((mkRat n₁ d₁).num * d₁) * ((mkRat n₂ d₂).den * d₂) +
          ((mkRat n₂ d₂).num * d₂) * ((mkRat n₁ d₁).den * d₁) := by ring
    _ = (n₁ * (mkRat n₁ d₁).den) * ((mkRat n₂ d₂).den * d₂) +
          (n₂ * (mkRat n₂ d₂).den) * ((mkRat n₁ d₁).den * d₁) := by rw [h1, h2]
    _ = (n₁ * d₂ + n₂ * d₁) * ((mkRat n₁ d₁).den * (mkRat n₂ d₂).den) := by ring

theorem neg_mkRat {n d : QPoly} (hd : d ≠ 0) : neg (mkRat n d) = mkRat (-n) d := by
  rw [← mkRat_num_den (neg (mkRat n d))]
  change mkRat (-(mkRat n d).num) (mkRat n d).den = mkRat (-n) d
  rw [mkRat_eq_iff (mkRat n d).den_ne_zero hd]
  have h := mkRat_num_mul_den (n := n) hd
  calc
    -(mkRat n d).num * d = -((mkRat n d).num * d) := by ring
    _ = -(n * (mkRat n d).den) := by rw [h]
    _ = -n * (mkRat n d).den := by ring

theorem mul_mkRat {n₁ d₁ n₂ d₂ : QPoly} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) :
    mul (mkRat n₁ d₁) (mkRat n₂ d₂) = mkRat (n₁ * n₂) (d₁ * d₂) := by
  unfold mul
  have h1 := mkRat_num_mul_den (n := n₁) hd₁
  have h2 := mkRat_num_mul_den (n := n₂) hd₂
  rw [mkRat_eq_iff
      (QPoly.mul_ne_zero_ring (mkRat n₁ d₁).den_ne_zero (mkRat n₂ d₂).den_ne_zero)
      (QPoly.mul_ne_zero_ring hd₁ hd₂)]
  calc
    ((mkRat n₁ d₁).num * (mkRat n₂ d₂).num) * (d₁ * d₂)
      = ((mkRat n₁ d₁).num * d₁) * ((mkRat n₂ d₂).num * d₂) := by ring
    _ = (n₁ * (mkRat n₁ d₁).den) * (n₂ * (mkRat n₂ d₂).den) := by rw [h1, h2]
    _ = (n₁ * n₂) * ((mkRat n₁ d₁).den * (mkRat n₂ d₂).den) := by ring

private theorem poly_const_add (a b : ℚ) :
    QPoly.const (a + b) = QPoly.const a + QPoly.const b :=
  QPoly.eq_of_eval_eq fun x => by simp

private theorem poly_const_neg (a : ℚ) : QPoly.const (-a) = -QPoly.const a :=
  QPoly.eq_of_eval_eq fun x => by simp

instance instCommRing : CommRing QRatFunc where
  zero := zero
  one := one
  add := add
  neg := neg
  sub := sub
  mul := mul
  npow n f := pow f n
  nsmul n f := smul (n : ℚ) f
  zsmul z f := smul (z : ℚ) f
  natCast n := const (n : ℚ)
  intCast z := const (z : ℚ)
  add_assoc a b c := by
    change add (add a b) c = add a (add b c)
    rw [← mkRat_num_den a, ← mkRat_num_den b, ← mkRat_num_den c,
        add_mkRat a.den_ne_zero b.den_ne_zero,
        add_mkRat (QPoly.mul_ne_zero_ring a.den_ne_zero b.den_ne_zero) c.den_ne_zero,
        add_mkRat b.den_ne_zero c.den_ne_zero,
        add_mkRat a.den_ne_zero (QPoly.mul_ne_zero_ring b.den_ne_zero c.den_ne_zero),
        mkRat_eq_iff
          (QPoly.mul_ne_zero_ring
            (QPoly.mul_ne_zero_ring a.den_ne_zero b.den_ne_zero) c.den_ne_zero)
          (QPoly.mul_ne_zero_ring
            a.den_ne_zero (QPoly.mul_ne_zero_ring b.den_ne_zero c.den_ne_zero))]
    ring
  zero_add f := by
    change add zero f = f
    rw [zero_eq_mkRat, ← mkRat_num_den f, add_mkRat QPoly.one_ne_zero_ring f.den_ne_zero,
        mkRat_eq_iff (QPoly.mul_ne_zero_ring QPoly.one_ne_zero_ring f.den_ne_zero) f.den_ne_zero]
    ring
  add_zero f := by
    change add f zero = f
    rw [zero_eq_mkRat, ← mkRat_num_den f, add_mkRat f.den_ne_zero QPoly.one_ne_zero_ring,
        mkRat_eq_iff (QPoly.mul_ne_zero_ring f.den_ne_zero QPoly.one_ne_zero_ring) f.den_ne_zero]
    ring
  add_comm f g := by
    change add f g = add g f
    rw [← mkRat_num_den f, ← mkRat_num_den g,
        add_mkRat f.den_ne_zero g.den_ne_zero, add_mkRat g.den_ne_zero f.den_ne_zero,
        mkRat_eq_iff (QPoly.mul_ne_zero_ring f.den_ne_zero g.den_ne_zero)
          (QPoly.mul_ne_zero_ring g.den_ne_zero f.den_ne_zero)]
    ring
  neg_add_cancel f := by
    change add (neg f) f = zero
    rw [← mkRat_num_den f, neg_mkRat f.den_ne_zero, add_mkRat f.den_ne_zero f.den_ne_zero]
    have hz : -f.num * f.den + f.num * f.den = 0 := by ring
    rw [hz, mkRat_zero_left]
  sub_eq_add_neg _ _ := rfl
  nsmul_zero f := by
    change mul (const ((0 : ℕ) : ℚ)) f = zero
    have hc0 : QPoly.const ((0 : ℕ) : ℚ) = 0 := (QPoly.const_eq_zero_iff 0).mpr rfl
    rw [const_eq_mkRat, hc0, ← mkRat_num_den f, mul_mkRat QPoly.one_ne_zero_ring f.den_ne_zero]
    have hz : (0 : QPoly) * f.num = 0 := by ring
    rw [hz, mkRat_zero_left]
  nsmul_succ n f := by
    change mul (const ((n + 1 : ℕ) : ℚ)) f = add (mul (const (n : ℚ)) f) f
    have hcast : ((n + 1 : ℕ) : ℚ) = (n : ℚ) + 1 := by push_cast; ring
    rw [hcast, const_eq_mkRat, const_eq_mkRat, poly_const_add, ← mkRat_num_den f,
        mul_mkRat QPoly.one_ne_zero_ring f.den_ne_zero,
        mul_mkRat QPoly.one_ne_zero_ring f.den_ne_zero,
        add_mkRat (QPoly.mul_ne_zero_ring QPoly.one_ne_zero_ring f.den_ne_zero) f.den_ne_zero,
        mkRat_eq_iff (QPoly.mul_ne_zero_ring QPoly.one_ne_zero_ring f.den_ne_zero)
          (QPoly.mul_ne_zero_ring
            (QPoly.mul_ne_zero_ring QPoly.one_ne_zero_ring f.den_ne_zero) f.den_ne_zero)]
    change ((QPoly.const (n : ℚ) + 1) * f.num) * ((1 * f.den) * f.den) =
      ((QPoly.const (n : ℚ) * f.num) * f.den + f.num * (1 * f.den)) * (1 * f.den)
    ring
  zsmul_zero' f := by
    change mul (const ((0 : ℤ) : ℚ)) f = zero
    have hc0 : QPoly.const ((0 : ℤ) : ℚ) = 0 := (QPoly.const_eq_zero_iff 0).mpr rfl
    rw [const_eq_mkRat, hc0, ← mkRat_num_den f, mul_mkRat QPoly.one_ne_zero_ring f.den_ne_zero]
    have hz : (0 : QPoly) * f.num = 0 := by ring
    rw [hz, mkRat_zero_left]
  zsmul_succ' n f := by
    change mul (const ((Nat.succ n : ℤ) : ℚ)) f = add (mul (const ((n : ℤ) : ℚ)) f) f
    have hcast : ((Nat.succ n : ℤ) : ℚ) = ((n : ℤ) : ℚ) + 1 := by push_cast; ring
    rw [hcast, const_eq_mkRat, const_eq_mkRat, poly_const_add, ← mkRat_num_den f,
        mul_mkRat QPoly.one_ne_zero_ring f.den_ne_zero,
        mul_mkRat QPoly.one_ne_zero_ring f.den_ne_zero,
        add_mkRat (QPoly.mul_ne_zero_ring QPoly.one_ne_zero_ring f.den_ne_zero) f.den_ne_zero,
        mkRat_eq_iff (QPoly.mul_ne_zero_ring QPoly.one_ne_zero_ring f.den_ne_zero)
          (QPoly.mul_ne_zero_ring
            (QPoly.mul_ne_zero_ring QPoly.one_ne_zero_ring f.den_ne_zero) f.den_ne_zero)]
    change ((QPoly.const ((n : ℤ) : ℚ) + 1) * f.num) * ((1 * f.den) * f.den) =
      ((QPoly.const ((n : ℤ) : ℚ) * f.num) * f.den + f.num * (1 * f.den)) * (1 * f.den)
    ring
  zsmul_neg' n f := by
    change mul (const ((Int.negSucc n : ℤ) : ℚ)) f = neg (mul (const ((n.succ : ℤ) : ℚ)) f)
    have hcast : ((Int.negSucc n : ℤ) : ℚ) = -((n.succ : ℤ) : ℚ) := by
      simp [Int.negSucc_eq]
    rw [hcast, const_eq_mkRat, const_eq_mkRat, poly_const_neg, ← mkRat_num_den f,
        mul_mkRat QPoly.one_ne_zero_ring f.den_ne_zero,
        mul_mkRat QPoly.one_ne_zero_ring f.den_ne_zero,
        neg_mkRat (QPoly.mul_ne_zero_ring QPoly.one_ne_zero_ring f.den_ne_zero),
        mkRat_eq_iff (QPoly.mul_ne_zero_ring QPoly.one_ne_zero_ring f.den_ne_zero)
          (QPoly.mul_ne_zero_ring QPoly.one_ne_zero_ring f.den_ne_zero)]
    ring
  natCast_zero := by
    change const ((0 : ℕ) : ℚ) = zero
    have hc0 : QPoly.const ((0 : ℕ) : ℚ) = 0 := (QPoly.const_eq_zero_iff 0).mpr rfl
    exact ext hc0 rfl
  natCast_succ n := by
    change const ((n + 1 : ℕ) : ℚ) = add (const (n : ℚ)) one
    have hcast : ((n + 1 : ℕ) : ℚ) = (n : ℚ) + 1 := by push_cast; ring
    rw [hcast, const_eq_mkRat, const_eq_mkRat, one_eq_mkRat, poly_const_add,
        add_mkRat QPoly.one_ne_zero_ring QPoly.one_ne_zero_ring,
        mkRat_eq_iff QPoly.one_ne_zero_ring
          (QPoly.mul_ne_zero_ring QPoly.one_ne_zero_ring QPoly.one_ne_zero_ring)]
    change (QPoly.const (n : ℚ) + 1) * (1 * 1) = (QPoly.const (n : ℚ) * 1 + 1 * 1) * 1
    ring
  intCast_ofNat n := by
    change const ((n : ℤ) : ℚ) = const (n : ℚ)
    simp
  intCast_negSucc n := by
    change const ((Int.negSucc n : ℤ) : ℚ) = neg (const ((n + 1 : ℕ) : ℚ))
    have hcast : ((Int.negSucc n : ℤ) : ℚ) = -((n + 1 : ℕ) : ℚ) := by simp [Int.negSucc_eq]
    rw [hcast]
    exact ext (poly_const_neg _) rfl
  mul_assoc a b c := by
    change mul (mul a b) c = mul a (mul b c)
    rw [← mkRat_num_den a, ← mkRat_num_den b, ← mkRat_num_den c,
        mul_mkRat a.den_ne_zero b.den_ne_zero,
        mul_mkRat (QPoly.mul_ne_zero_ring a.den_ne_zero b.den_ne_zero) c.den_ne_zero,
        mul_mkRat b.den_ne_zero c.den_ne_zero,
        mul_mkRat a.den_ne_zero (QPoly.mul_ne_zero_ring b.den_ne_zero c.den_ne_zero),
        mkRat_eq_iff
          (QPoly.mul_ne_zero_ring
            (QPoly.mul_ne_zero_ring a.den_ne_zero b.den_ne_zero) c.den_ne_zero)
          (QPoly.mul_ne_zero_ring
            a.den_ne_zero (QPoly.mul_ne_zero_ring b.den_ne_zero c.den_ne_zero))]
    ring
  one_mul f := by
    change mul one f = f
    rw [one_eq_mkRat, ← mkRat_num_den f, mul_mkRat QPoly.one_ne_zero_ring f.den_ne_zero,
        mkRat_eq_iff (QPoly.mul_ne_zero_ring QPoly.one_ne_zero_ring f.den_ne_zero) f.den_ne_zero]
    ring
  mul_one f := by
    change mul f one = f
    rw [one_eq_mkRat, ← mkRat_num_den f, mul_mkRat f.den_ne_zero QPoly.one_ne_zero_ring,
        mkRat_eq_iff (QPoly.mul_ne_zero_ring f.den_ne_zero QPoly.one_ne_zero_ring) f.den_ne_zero]
    ring
  zero_mul f := by
    change mul zero f = zero
    rw [zero_eq_mkRat, ← mkRat_num_den f, mul_mkRat QPoly.one_ne_zero_ring f.den_ne_zero]
    have hz : (0 : QPoly) * f.num = 0 := by ring
    rw [hz, mkRat_zero_left, ← zero_eq_mkRat]
  mul_zero f := by
    change mul f zero = zero
    rw [zero_eq_mkRat, ← mkRat_num_den f, mul_mkRat f.den_ne_zero QPoly.one_ne_zero_ring]
    have hz : f.num * (0 : QPoly) = 0 := by ring
    rw [hz, mkRat_zero_left, ← zero_eq_mkRat]
  left_distrib a b c := by
    change mul a (add b c) = add (mul a b) (mul a c)
    rw [← mkRat_num_den a, ← mkRat_num_den b, ← mkRat_num_den c,
        add_mkRat b.den_ne_zero c.den_ne_zero,
        mul_mkRat a.den_ne_zero (QPoly.mul_ne_zero_ring b.den_ne_zero c.den_ne_zero),
        mul_mkRat a.den_ne_zero b.den_ne_zero, mul_mkRat a.den_ne_zero c.den_ne_zero,
        add_mkRat (QPoly.mul_ne_zero_ring a.den_ne_zero b.den_ne_zero)
          (QPoly.mul_ne_zero_ring a.den_ne_zero c.den_ne_zero),
        mkRat_eq_iff
          (QPoly.mul_ne_zero_ring
            a.den_ne_zero (QPoly.mul_ne_zero_ring b.den_ne_zero c.den_ne_zero))
          (QPoly.mul_ne_zero_ring (QPoly.mul_ne_zero_ring a.den_ne_zero b.den_ne_zero)
            (QPoly.mul_ne_zero_ring a.den_ne_zero c.den_ne_zero))]
    ring
  right_distrib a b c := by
    change mul (add a b) c = add (mul a c) (mul b c)
    rw [← mkRat_num_den a, ← mkRat_num_den b, ← mkRat_num_den c,
        add_mkRat a.den_ne_zero b.den_ne_zero,
        mul_mkRat (QPoly.mul_ne_zero_ring a.den_ne_zero b.den_ne_zero) c.den_ne_zero,
        mul_mkRat a.den_ne_zero c.den_ne_zero, mul_mkRat b.den_ne_zero c.den_ne_zero,
        add_mkRat (QPoly.mul_ne_zero_ring a.den_ne_zero c.den_ne_zero)
          (QPoly.mul_ne_zero_ring b.den_ne_zero c.den_ne_zero),
        mkRat_eq_iff
          (QPoly.mul_ne_zero_ring
            (QPoly.mul_ne_zero_ring a.den_ne_zero b.den_ne_zero) c.den_ne_zero)
          (QPoly.mul_ne_zero_ring (QPoly.mul_ne_zero_ring a.den_ne_zero c.den_ne_zero)
            (QPoly.mul_ne_zero_ring b.den_ne_zero c.den_ne_zero))]
    ring
  mul_comm f g := by
    change mul f g = mul g f
    rw [← mkRat_num_den f, ← mkRat_num_den g,
        mul_mkRat f.den_ne_zero g.den_ne_zero, mul_mkRat g.den_ne_zero f.den_ne_zero,
        mkRat_eq_iff (QPoly.mul_ne_zero_ring f.den_ne_zero g.den_ne_zero)
          (QPoly.mul_ne_zero_ring g.den_ne_zero f.den_ne_zero)]
    ring
  npow_zero _ := rfl
  npow_succ _ _ := rfl

instance instInv : Inv QRatFunc := ⟨inv⟩
instance instDiv : Div QRatFunc := ⟨div⟩

theorem num_eq_zero_iff (f : QRatFunc) : f.num = 0 ↔ f = 0 := by
  constructor
  · intro h0
    apply eq_of_mul_eq
    change f.num * 1 = 0 * f.den
    rw [h0]; ring
  · intro hf; subst hf; rfl

theorem num_ne_zero_of_ne_zero {f : QRatFunc} (hf : f ≠ 0) : f.num ≠ 0 :=
  mt (num_eq_zero_iff f).mp hf

@[simp]
theorem inv_zero : (0 : QRatFunc)⁻¹ = 0 := by
  change mkRat (0 : QRatFunc).den (0 : QRatFunc).num = zero
  exact mkRat_zero_right _

theorem mul_inv_cancel {f : QRatFunc} (hf : f ≠ 0) : f * f⁻¹ = 1 := by
  have hnum : f.num ≠ 0 := num_ne_zero_of_ne_zero hf
  change mul f (mkRat f.den f.num) = one
  conv_lhs => arg 1; rw [← mkRat_num_den f]
  rw [one_eq_mkRat, mul_mkRat f.den_ne_zero hnum,
      mkRat_eq_iff (QPoly.mul_ne_zero_ring f.den_ne_zero hnum) QPoly.one_ne_zero_ring]
  ring

theorem inv_mul_cancel {f : QRatFunc} (hf : f ≠ 0) : f⁻¹ * f = 1 := by
  rw [_root_.mul_comm, mul_inv_cancel hf]

theorem div_eq_mul_inv (f g : QRatFunc) : f / g = f * g⁻¹ := rfl

theorem one_ne_zero : (1 : QRatFunc) ≠ 0 := by
  intro h
  have hn : (1 : QRatFunc).num = 0 := (num_eq_zero_iff 1).mpr h
  exact QPoly.one_ne_zero_ring hn

instance instIsDomain : IsDomain QRatFunc where
  exists_pair_ne := ⟨0, 1, one_ne_zero.symm⟩
  mul_left_cancel_of_ne_zero {a} ha {b c} h := by
    dsimp only at h
    calc
      b = 1 * b := (_root_.one_mul b).symm
      _ = (a⁻¹ * a) * b := by rw [inv_mul_cancel ha]
      _ = a⁻¹ * (a * b) := by ring
      _ = a⁻¹ * (a * c) := by rw [h]
      _ = (a⁻¹ * a) * c := by ring
      _ = 1 * c := by rw [inv_mul_cancel ha]
      _ = c := _root_.one_mul c
  mul_right_cancel_of_ne_zero {a} ha {b c} h := by
    dsimp only at h
    calc
      b = b * 1 := (_root_.mul_one b).symm
      _ = b * (a * a⁻¹) := by rw [mul_inv_cancel ha]
      _ = (b * a) * a⁻¹ := by ring
      _ = (c * a) * a⁻¹ := by rw [h]
      _ = c * (a * a⁻¹) := by ring
      _ = c * 1 := by rw [mul_inv_cancel ha]
      _ = c := _root_.mul_one c

/-! ### 3. Elementary Polar Basis, Evaluation, and Sequence Identity Theorem -/

/-- Canonical elementary polar basis element `1 / (B - r)^m`. -/
def linPow (r : ℚ) (m : ℕ) : QRatFunc :=
  have hlin_monic : (QPoly.X - QPoly.const r).leadingCoeff = 1 := by
    have heq : QPoly.X - QPoly.const r = QPoly.ofList [-r, 1] :=
      QPoly.eq_of_eval_eq fun x => by simp [hornerEval]; ring
    rw [heq]
    unfold QPoly.leadingCoeff QPoly.ofList
    simp [trimRight, listLast]
  have hmonic : ((QPoly.X - QPoly.const r) ^ m).leadingCoeff = 1 :=
    QPoly.leadingCoeff_pow_of_monic hlin_monic m
  have hne : (QPoly.X - QPoly.const r) ^ m ≠ 0 := fun h0 => by
    rw [h0, QPoly.leadingCoeff_zero] at hmonic
    norm_num at hmonic
  ⟨1, (QPoly.X - QPoly.const r) ^ m, hne, hmonic, ⟨1, 0, by ring⟩⟩

def eval (f : QRatFunc) (x : ℚ) : ℚ := f.num.eval x / f.den.eval x

@[simp] theorem eval_zero (x : ℚ) : (0 : QRatFunc).eval x = 0 := by
  change (0 : QPoly).eval x / (1 : QPoly).eval x = 0
  simp

@[simp] theorem eval_one (x : ℚ) : (1 : QRatFunc).eval x = 1 := by
  change (1 : QPoly).eval x / (1 : QPoly).eval x = 1
  simp

@[simp] theorem eval_const (c x : ℚ) : (const c).eval x = c := by
  change (QPoly.const c).eval x / (1 : QPoly).eval x = c
  simp

@[simp] theorem eval_ofPoly (p : QPoly) (x : ℚ) : (ofPoly p).eval x = p.eval x := by
  change p.eval x / (1 : QPoly).eval x = p.eval x
  simp

@[simp] theorem eval_neg (f : QRatFunc) (x : ℚ) : (-f).eval x = -f.eval x := by
  change (-f.num).eval x / f.den.eval x = -(f.num.eval x / f.den.eval x)
  rw [QPoly.eval_neg_ring, neg_div]

@[simp]
theorem eval_linPow (r : ℚ) (m : ℕ) (x : ℚ) :
    (linPow r m).eval x = 1 / ((x - r) ^ m) := by
  unfold eval linPow
  dsimp only
  have hpow : ((QPoly.X - QPoly.const r) ^ m).eval x = (x - r) ^ m := by
    change (QPoly.pow (QPoly.X - QPoly.const r) m).eval x = (x - r) ^ m
    rw [QPoly.eval_pow, QPoly.eval_sub_ring, QPoly.eval_X, QPoly.eval_const]
  rw [QPoly.eval_one_ring, hpow]

theorem eval_mkRat_of_den_ne {n d : QPoly} {x : ℚ} (hd_ev : d.eval x ≠ 0) :
    (mkRat n d).den.eval x ≠ 0 ∧ (mkRat n d).eval x = n.eval x / d.eval x := by
  have hd : d ≠ 0 := fun h0 => hd_ev (by subst h0; simp)
  obtain ⟨hcross, ⟨k, hk⟩⟩ := mkRat_spec (n := n) hd
  have hden_ev : (mkRat n d).den.eval x ≠ 0 := by
    intro h0
    apply hd_ev
    rw [hk, QPoly.eval_mul_ring, h0]
    ring
  refine ⟨hden_ev, ?_⟩
  unfold eval
  rw [div_eq_div_iff hden_ev hd_ev]
  have hev := congrArg (fun p : QPoly => p.eval x) hcross
  simpa using hev

theorem eval_add_of_den_ne {f g : QRatFunc} {x : ℚ}
    (hf : f.den.eval x ≠ 0) (hg : g.den.eval x ≠ 0) :
    (f + g).den.eval x ≠ 0 ∧ (f + g).eval x = f.eval x + g.eval x := by
  have hfg : (f.den * g.den).eval x ≠ 0 := by
    rw [QPoly.eval_mul_ring]; exact _root_.mul_ne_zero hf hg
  obtain ⟨hden, hev⟩ := eval_mkRat_of_den_ne (n := f.num * g.den + g.num * f.den) hfg
  refine ⟨hden, ?_⟩
  change (mkRat (f.num * g.den + g.num * f.den) (f.den * g.den)).eval x = _
  rw [hev]
  simp only [QPoly.eval_add_ring, QPoly.eval_mul_ring]
  unfold eval
  rw [div_add_div _ _ hf hg]
  ring

theorem eval_sub_of_den_ne {f g : QRatFunc} {x : ℚ}
    (hf : f.den.eval x ≠ 0) (hg : g.den.eval x ≠ 0) :
    (f - g).den.eval x ≠ 0 ∧ (f - g).eval x = f.eval x - g.eval x := by
  change (f + (-g)).den.eval x ≠ 0 ∧ (f + (-g)).eval x = f.eval x - g.eval x
  have hneg_den : (-g).den.eval x ≠ 0 := hg
  obtain ⟨hden, hev⟩ := eval_add_of_den_ne (f := f) (g := -g) hf hneg_den
  rw [eval_neg] at hev
  conv_rhs at hev => rw [← _root_.sub_eq_add_neg]
  exact ⟨hden, hev⟩

theorem eval_mul_of_den_ne {f g : QRatFunc} {x : ℚ}
    (hf : f.den.eval x ≠ 0) (hg : g.den.eval x ≠ 0) :
    (f * g).den.eval x ≠ 0 ∧ (f * g).eval x = f.eval x * g.eval x := by
  have hfg : (f.den * g.den).eval x ≠ 0 := by
    rw [QPoly.eval_mul_ring]; exact _root_.mul_ne_zero hf hg
  obtain ⟨hden, hev⟩ := eval_mkRat_of_den_ne (n := f.num * g.num) hfg
  refine ⟨hden, ?_⟩
  change (mkRat (f.num * g.num) (f.den * g.den)).eval x = _
  rw [hev]
  simp only [QPoly.eval_mul_ring]
  unfold eval
  rw [div_mul_div_comm]

theorem eval_smul (c : ℚ) (f : QRatFunc) (x : ℚ) :
    (smul c f).eval x = c * f.eval x := by
  by_cases hf : f.den.eval x = 0
  · by_cases hc : c = 0
    · subst hc
      have hz : smul 0 f = 0 := by
        change const 0 * f = 0
        have hc0 : const 0 = 0 := ext ((QPoly.const_eq_zero_iff 0).mpr rfl) rfl
        rw [hc0]
        ring
      rw [hz, eval_zero]
      ring
    · have hsame_den : (smul c f).den = f.den := by
        let g : QRatFunc :=
          { num := QPoly.const c * f.num
            den := f.den
            den_ne_zero := f.den_ne_zero
            den_monic := f.den_monic
            coprime := by
              obtain ⟨u, v, hb⟩ := f.coprime
              have hcinv : QPoly.const c⁻¹ * QPoly.const c = 1 :=
                QPoly.eq_of_eval_eq fun t => by simp [inv_mul_cancel₀ hc]
              refine ⟨u * QPoly.const c⁻¹, v, ?_⟩
              calc
                (u * QPoly.const c⁻¹) * (QPoly.const c * f.num) + v * f.den
                  = u * ((QPoly.const c⁻¹ * QPoly.const c) * f.num) + v * f.den := by ring
                _ = u * f.num + v * f.den := by rw [hcinv, _root_.one_mul]
                _ = 1 := hb }
        have hgeq : smul c f = g := by
          unfold smul
          rw [const_eq_mkRat, ← mkRat_num_den f,
              mul_mkRat QPoly.one_ne_zero_ring f.den_ne_zero, ← mkRat_num_den g,
              mkRat_eq_iff (QPoly.mul_ne_zero_ring QPoly.one_ne_zero_ring f.den_ne_zero)
                g.den_ne_zero]
          dsimp [g]; ring
        rw [hgeq]
      unfold eval
      rw [hsame_den, hf, div_zero, div_zero]
      ring
  · have hden1 : (const c).den.eval x ≠ 0 := by
      change (1 : QPoly).eval x ≠ 0
      simp
    exact (eval_mul_of_den_ne (f := const c) (g := f) hden1 hf).2.trans
      (by rw [eval_const])

/-- **Asymptotic Sequence Identity Theorem**:
`f = g` in `QRatFunc` iff `f(B) = g(B)` for all sufficiently large natural numbers `B ≥ B₀`. -/
theorem eq_iff_eventually_eval_eq (f g : QRatFunc) :
    f = g ↔ ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → f.eval (B : ℚ) = g.eval (B : ℚ) := by
  constructor
  · intro heq; subst heq; exact ⟨0, fun _ _ => rfl⟩
  · rintro ⟨B₀, hB⟩
    apply eq_of_mul_eq
    let N₀ : ℕ :=
      max B₀ (max (QPoly.natUpper f.den.rootBound) (QPoly.natUpper g.den.rootBound))
    apply QPoly.eq_of_eval_eq
    have hdiff_zero : f.num * g.den - g.num * f.den = 0 := by
      apply QPoly.eq_zero_of_eventually_eval_zero (B₀ := N₀)
      intro B hBN
      have hB₀ : B₀ ≤ B := le_trans (le_max_left _ _) hBN
      have hBf : f.den.rootBound ≤ |(B : ℚ)| := by
        rw [abs_of_nonneg (Nat.cast_nonneg B)]
        exact le_of_lt (lt_of_lt_of_le (QPoly.lt_natUpper _)
          (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hBN))))
      have hBg : g.den.rootBound ≤ |(B : ℚ)| := by
        rw [abs_of_nonneg (Nat.cast_nonneg B)]
        exact le_of_lt (lt_of_lt_of_le (QPoly.lt_natUpper _)
          (Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hBN))))
      have hdf := QPoly.eval_ne_zero_of_rootBound_le f.den_ne_zero hBf
      have hdg := QPoly.eval_ne_zero_of_rootBound_le g.den_ne_zero hBg
      have hev := hB B hB₀
      unfold eval at hev
      rw [div_eq_div_iff hdf hdg] at hev
      simp [hev]
    intro x
    have hx := congrArg (fun p : QPoly => p.eval x) hdiff_zero
    simp only [QPoly.eval_sub_ring, QPoly.eval_mul_ring, QPoly.eval_zero_ring] at hx
    simp only [QPoly.eval_mul_ring]
    linarith

/-! ### 4. Shift Operator `σ`, Forward Difference `Δ`, and Kernel Constancy -/

private theorem taylorShift_one_ring (a : ℚ) : QPoly.taylorShift a 1 = 1 :=
  QPoly.taylorShift_one a

private theorem taylorShift_add_ring (a : ℚ) (p q : QPoly) :
    QPoly.taylorShift a (p + q) = QPoly.taylorShift a p + QPoly.taylorShift a q :=
  QPoly.taylorShift_add a p q

private theorem taylorShift_neg_ring (a : ℚ) (p : QPoly) :
    QPoly.taylorShift a (-p) = -QPoly.taylorShift a p :=
  QPoly.taylorShift_neg a p

private theorem taylorShift_mul_ring (a : ℚ) (p q : QPoly) :
    QPoly.taylorShift a (p * q) = QPoly.taylorShift a p * QPoly.taylorShift a q :=
  QPoly.taylorShift_mul a p q

/-- General rational shift `shiftBy a f` representing `f(a + B)`. -/
def shiftBy (a : ℚ) (f : QRatFunc) : QRatFunc :=
  mkRat (QPoly.taylorShift a f.num) (QPoly.taylorShift a f.den)

/-- Unit horizon step `σ(f)(B) = f(1 + B) = f(B + 1)`. -/
def shift (f : QRatFunc) : QRatFunc := shiftBy 1 f

/-- Forward difference operator `Δf(B) = f(B + 1) - f(B)`. -/
def delta (f : QRatFunc) : QRatFunc := shift f - f

theorem shiftBy_mkRat (a : ℚ) {n d : QPoly} (hd : d ≠ 0) :
    shiftBy a (mkRat n d) = mkRat (QPoly.taylorShift a n) (QPoly.taylorShift a d) := by
  unfold shiftBy
  have h1 : QPoly.taylorShift a (mkRat n d).den ≠ 0 :=
    QPoly.taylorShift_ne_zero a (mkRat n d).den_ne_zero
  have h2 : QPoly.taylorShift a d ≠ 0 := QPoly.taylorShift_ne_zero a hd
  rw [mkRat_eq_iff h1 h2]
  have hcross := congrArg (QPoly.taylorShift a) (mkRat_num_mul_den (n := n) hd)
  simpa [taylorShift_mul_ring] using hcross

@[simp]
theorem shiftBy_const (a c : ℚ) : shiftBy a (const c) = const c := by
  rw [const_eq_mkRat, shiftBy_mkRat a QPoly.one_ne_zero_ring,
      QPoly.taylorShift_const, taylorShift_one_ring]

theorem shiftBy_add (a : ℚ) (f g : QRatFunc) :
    shiftBy a (f + g) = shiftBy a f + shiftBy a g := by
  change shiftBy a (add f g) = add (shiftBy a f) (shiftBy a g)
  rw [← mkRat_num_den f, ← mkRat_num_den g,
      add_mkRat f.den_ne_zero g.den_ne_zero,
      shiftBy_mkRat a (QPoly.mul_ne_zero_ring f.den_ne_zero g.den_ne_zero),
      shiftBy_mkRat a f.den_ne_zero, shiftBy_mkRat a g.den_ne_zero,
      add_mkRat (QPoly.taylorShift_ne_zero a f.den_ne_zero)
        (QPoly.taylorShift_ne_zero a g.den_ne_zero)]
  simp [taylorShift_add_ring, taylorShift_mul_ring]

theorem shiftBy_neg (a : ℚ) (f : QRatFunc) : shiftBy a (-f) = -shiftBy a f := by
  change shiftBy a (neg f) = neg (shiftBy a f)
  rw [← mkRat_num_den f, neg_mkRat f.den_ne_zero,
      shiftBy_mkRat a f.den_ne_zero, shiftBy_mkRat a f.den_ne_zero,
      neg_mkRat (QPoly.taylorShift_ne_zero a f.den_ne_zero)]
  simp [taylorShift_neg_ring]

theorem shiftBy_sub (a : ℚ) (f g : QRatFunc) :
    shiftBy a (f - g) = shiftBy a f - shiftBy a g := by
  change shiftBy a (f + (-g)) = shiftBy a f + (-shiftBy a g)
  rw [shiftBy_add, shiftBy_neg]

theorem shiftBy_mul (a : ℚ) (f g : QRatFunc) :
    shiftBy a (f * g) = shiftBy a f * shiftBy a g := by
  change shiftBy a (mul f g) = mul (shiftBy a f) (shiftBy a g)
  rw [← mkRat_num_den f, ← mkRat_num_den g,
      mul_mkRat f.den_ne_zero g.den_ne_zero,
      shiftBy_mkRat a (QPoly.mul_ne_zero_ring f.den_ne_zero g.den_ne_zero),
      shiftBy_mkRat a f.den_ne_zero, shiftBy_mkRat a g.den_ne_zero,
      mul_mkRat (QPoly.taylorShift_ne_zero a f.den_ne_zero)
        (QPoly.taylorShift_ne_zero a g.den_ne_zero)]
  simp [taylorShift_mul_ring]

theorem shiftBy_shiftBy (a b : ℚ) (f : QRatFunc) :
    shiftBy b (shiftBy a f) = shiftBy (a + b) f := by
  conv_lhs => arg 2; unfold shiftBy
  rw [shiftBy_mkRat b (QPoly.taylorShift_ne_zero a f.den_ne_zero),
      QPoly.taylorShift_taylorShift, QPoly.taylorShift_taylorShift]
  rfl

theorem eval_shiftBy_of_den_ne (a : ℚ) {f : QRatFunc} {x : ℚ}
    (hf : f.den.eval (a + x) ≠ 0) :
    (shiftBy a f).den.eval x ≠ 0 ∧ (shiftBy a f).eval x = f.eval (a + x) := by
  have hsh : (QPoly.taylorShift a f.den).eval x ≠ 0 := by simpa using hf
  obtain ⟨hden, hev⟩ := eval_mkRat_of_den_ne (n := QPoly.taylorShift a f.num) hsh
  refine ⟨hden, ?_⟩
  unfold shiftBy
  rw [hev, QPoly.eval_taylorShift, QPoly.eval_taylorShift]
  rfl

theorem delta_add (f g : QRatFunc) : delta (f + g) = delta f + delta g := by
  unfold delta shift
  rw [shiftBy_add]
  ring

theorem delta_sub (f g : QRatFunc) : delta (f - g) = delta f - delta g := by
  unfold delta shift
  rw [shiftBy_sub]
  ring

theorem delta_smul (c : ℚ) (f : QRatFunc) : delta (smul c f) = smul c (delta f) := by
  unfold delta shift smul
  change shiftBy 1 (const c * f) - const c * f = const c * (shiftBy 1 f - f)
  rw [shiftBy_mul, shiftBy_const]
  ring

/-- **Difference-Kernel Constancy Theorem**:
`Δf = 0` in `QRatFunc` if and only if `f = const c` for some rational constant `c ∈ ℚ`. -/
theorem delta_eq_zero_iff (f : QRatFunc) :
    delta f = 0 ↔ ∃ c : ℚ, f = const c := by
  constructor
  · intro h
    have hsh : shift f = f := sub_eq_zero.mp h
    let B₀ : ℕ := QPoly.natUpper f.den.rootBound
    refine ⟨f.eval (B₀ : ℚ), (eq_iff_eventually_eval_eq f (const (f.eval (B₀ : ℚ)))).mpr ?_⟩
    refine ⟨B₀, fun B hB => ?_⟩
    rw [eval_const]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hB
    clear hB
    induction d with
    | zero => simp
    | succ k ih =>
      have hroot : f.den.rootBound ≤ |(1 + ((B₀ + k : ℕ) : ℚ))| := by
        have hpos : (0 : ℚ) ≤ 1 + ((B₀ + k : ℕ) : ℚ) := by positivity
        rw [abs_of_nonneg hpos]
        have hlt : f.den.rootBound < (B₀ : ℚ) := QPoly.lt_natUpper _
        have hle : (B₀ : ℚ) ≤ ((B₀ + k : ℕ) : ℚ) := Nat.cast_le.mpr (Nat.le_add_right B₀ k)
        linarith
      have hden_ne := QPoly.eval_ne_zero_of_rootBound_le f.den_ne_zero hroot
      have hev := (eval_shiftBy_of_den_ne 1 (f := f) (x := ((B₀ + k : ℕ) : ℚ)) hden_ne).2
      change (shift f).eval ((B₀ + k : ℕ) : ℚ) = f.eval (1 + ((B₀ + k : ℕ) : ℚ)) at hev
      rw [hsh] at hev
      have hc : (1 : ℚ) + ((B₀ + k : ℕ) : ℚ) = ((B₀ + (k + 1) : ℕ) : ℚ) := by push_cast; ring
      rw [hc] at hev
      exact hev.symm.trans ih
  · rintro ⟨c, rfl⟩
    unfold delta shift
    rw [shiftBy_const, sub_self]

end QRatFunc

end Expr

end ConstructiveContinuum
