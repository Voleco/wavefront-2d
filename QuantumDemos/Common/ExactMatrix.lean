/-
Copyright (c) 2026 Jingwei Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingwei Chen
-/
module

/-!
# Exact Rational Matrix Engine & i-Free Cayley Unitary Propagator

File path: `QuantumDemos/Common/ExactMatrix.lean`

Provides exact arbitrary-precision `Rat` (`ℚ`) linear algebra compiled natively to C + GMP:
* Exact matrix multiplication, transposition, and binary exponentiation `QMat.pow`.
* Exact Gauss--Jordan rational inversion `QMat.invert` (zero rounding error).
* `i`-free Cayley unitary transform `U = (I - A)(I + A)⁻¹` for skew-symmetric `A = τ J H`.
-/

@[expose] public section

namespace QuantumDemos.Common

/-- Exact dense rational matrix stored in row-major `Array (Array Rat)`. -/
abbrev QMat := Array (Array Rat)

/-- Exact rational state vector `Array Rat`. -/
abbrev QVec := Array Rat

/-- Construct an `n × n` zero rational matrix. -/
def QMat.zeros (n : Nat) : QMat :=
  Array.replicate n (Array.replicate n 0)

/-- Construct the `n × n` rational identity matrix `I`. -/
def QMat.identity (n : Nat) : QMat :=
  Array.ofFn fun i : Fin n =>
    Array.ofFn fun j : Fin n =>
      if i.val == j.val then (1 : Rat) else 0

/-- Matrix addition `A + B`. -/
def QMat.add (A B : QMat) : QMat :=
  A.zipWith (fun rA rB => rA.zipWith (· + ·) rB) B

/-- Matrix subtraction `A - B`. -/
def QMat.sub (A B : QMat) : QMat :=
  A.zipWith (fun rA rB => rA.zipWith (· - ·) rB) B

/-- Scalar multiplication `c • A`. -/
def QMat.smul (c : Rat) (A : QMat) : QMat :=
  A.map fun row => row.map (c * ·)

/-- Transpose `Aᵀ` of an `n × n` matrix. -/
def QMat.transpose (A : QMat) : QMat :=
  let n := A.size
  Array.ofFn fun i : Fin n =>
    Array.ofFn fun j : Fin n =>
      (A[j.val]?.getD #[])[i.val]?.getD 0

/-- Exact matrix-vector product `A · v`. -/
def QMat.mulVec (A : QMat) (v : QVec) : QVec :=
  A.map fun row =>
    (row.zipWith (· * ·) v).foldl (· + ·) 0

/-- Exact matrix-matrix product `A · B`. -/
def QMat.mul (A B : QMat) : QMat :=
  let BT := QMat.transpose B
  A.map fun rowA =>
    BT.map fun colB =>
      (rowA.zipWith (· * ·) colB).foldl (· + ·) 0

/-- Binary matrix exponentiation `A^steps` in `O(log steps)` exact multiplications. -/
def QMat.pow (A : QMat) (steps : Nat) : QMat :=
  let n := A.size
  let rec loop (base : QMat) (acc : QMat) (k : Nat) : QMat :=
    if h : k = 0 then
      acc
    else
      let acc' := if k % 2 == 1 then QMat.mul acc base else acc
      loop (QMat.mul base base) acc' (k / 2)
  termination_by k
  decreasing_by
    exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
  loop A (QMat.identity n) steps

/-- Exact Euclidean squared norm `⟨v | v⟩ = ∑ v_i² ∈ ℚ`. -/
def QVec.normSq (v : QVec) : Rat :=
  v.foldl (fun acc x => acc + x * x) 0

/-- Base-2 bit-length of a natural number (measures exact GMP denominator growth). -/
def natBitLength (n : Nat) : Nat :=
  if n == 0 then 0 else n.log2 + 1

/-- Maximum denominator bit-length across a rational state vector. -/
def QVec.maxDenomBits (v : QVec) : Nat :=
  v.foldl (fun acc x => max acc (natBitLength x.den)) 0

/-- Format an exact `Rat` as `num/den` (prints `1/1` when integer `1` to highlight exactness). -/
def formatExactRat (q : Rat) : String :=
  s!"{q.num}/{q.den}"

/-- Convert an exact `Rat` of arbitrary GMP bit-length (even > 100,000 bits!) to `Float`
without IEEE-754 `inf / inf = NaN` overflow, via exact integer scaling by `10^12`. -/
def ratToFloat (q : Rat) : Float :=
  let scale : Int := 1000000000000
  let scaled : Int := (q.num * scale) / (Int.ofNat q.den)
  Float.ofInt scaled / 1000000000000.0

/-- Helper to locate the first non-zero pivot row at or below `col`. -/
def findPivotRow (aug : QMat) (n col r : Nat) : Option Nat :=
  if h : r < n then
    let val := (aug[r]?.getD #[])[col]?.getD 0
    if val != 0 then some r else findPivotRow aug n col (r + 1)
  else
    none
termination_by n - r

/-- Exact Gauss--Jordan matrix inversion over `ℚ`. Returns `none` iff `A` is singular. -/
def QMat.invert (A : QMat) : Option QMat :=
  let n := A.size
  let aug0 : QMat := Array.ofFn fun i : Fin n =>
    (A[i.val]?.getD #[]) ++
      Array.ofFn fun j : Fin n => if i.val == j.val then (1 : Rat) else 0
  let rec elimCols (col : Nat) (aug : QMat) : Option QMat :=
    if _ : col < n then
      match findPivotRow aug n col col with
      | none => none
      | some pRow =>
        let swapped : QMat :=
          if pRow == col then aug
          else
            let rCol := aug[col]?.getD #[]
            let rPivot := aug[pRow]?.getD #[]
            Array.ofFn fun i : Fin n =>
              if i.val == col then rPivot
              else if i.val == pRow then rCol
              else aug[i.val]?.getD #[]
        let pivot := (swapped[col]?.getD #[])[col]?.getD 1
        let pivotRow := (swapped[col]?.getD #[]).map (· / pivot)
        let nextAug : QMat := Array.ofFn fun r : Fin n =>
          if r.val == col then
            pivotRow
          else
            let curRow := swapped[r.val]?.getD #[]
            let factor := curRow[col]?.getD 0
            if factor == 0 then curRow
            else curRow.zipWith (fun a b => a - factor * b) pivotRow
        elimCols (col + 1) nextAug
    else
      some (aug.map fun row => row.extract n (2 * n))
  termination_by n - col
  elimCols 0 aug0

/-- Construct the exact `i`-free Cayley unitary operator `U = (I - A)(I + A)⁻¹`
from a skew-symmetric rational generator `A = τ J H` (`Aᵀ = -A`). -/
def cayleyUnitary (A : QMat) : Option QMat := do
  let n := A.size
  let I := QMat.identity n
  let invPlus ← QMat.invert (QMat.add I A)
  return QMat.mul (QMat.sub I A) invPlus

/-- Check exact orthogonality `Uᵀ · U == I` over `ℚ` with zero tolerance. -/
def isExactUnitary (U : QMat) : Bool :=
  QMat.mul (QMat.transpose U) U == QMat.identity U.size

end QuantumDemos.Common
