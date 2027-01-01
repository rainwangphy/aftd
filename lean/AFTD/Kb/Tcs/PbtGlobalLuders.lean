import AFTD.Prelude
import AFTD.Kb.Tcs.PbtPortSignal

/-!
# pbt_global_luders

Topic: quantum   Node: 9e8df9222c7f

Provenance: helper lemma. OP-4840, arXiv:2612.48981 Appendix C.2, Eqs. (16),(21). Matrix form of the symmetric triple construction for d>2. Relative to the first Bell isometry the other two cyclic isometries are t times the corresponding swapped isometry on spectator sign t. Thus E is its range projector and L,M are the two remaining range projectors. The common kernel correction is compressed by D. Ordered spectator pairs count each triple twice.

The scaled global Lüders operator for n+1 ports and excluded port zero is the positive square root of (n+1) times the averaged exclusion effect. For each ordered distinct pair j,k of other ports insert the Appendix C.2 triple with P the port-zero signal and F,G,W the swaps (0,j),(0,k),(j,k). Sum the effects and multiply by 3/(n(n−1)) before taking the square root. For sign t the two additional ranges use the congruences of P(I+tW)/2 by F+G−2I/d and F−G with factors d²/(2(d+2t)(d−t)) and d/(2(d−t)). Include the paper's correction on the common kernel. Intended for n ≥ 2 and d > 2.
-/

open scoped MatrixOrder ComplexOrder Matrix

noncomputable def pbt_swap {n d : ℕ} (i j : Fin n) : PbtOp n d :=
  Matrix.of fun x y => if x = (y.1 ∘ Equiv.swap i j, y.2) then 1 else 0

noncomputable def pbt_triple {n d : ℕ} (P F G W : PbtOp n d) : PbtOp n d :=
  let z : ℂ := d
  let R := F + G - (2/z) • (1 : PbtOp n d)
  let T := F - G
  let block := fun t : ℂ =>
    let E := (2 : ℂ)⁻¹ • (P * (1 + t • W))
    let L := (z^2 / (2 * (z+2*t) * (z-t))) • (R * E * R)
    let M := (z / (2 * (z-t))) • (T * E * T)
    let a := z / (2 * (z-t))
    (E + L + M, a • L + (1-a) • M)
  let D := 1 - (block 1).1 - (block (-1)).1
  let Z := W - (3 : ℂ)⁻¹ • (F + G + W)
  let δ := (z * (z^2-1) * (z^2-2))⁻¹
  (block 1).2 + (block (-1)).2 + D * ((3 : ℂ)⁻¹ • (1 : PbtOp n d) - δ • Z) * D

noncomputable def pbt_global_luders (n d : ℕ) : PbtOp (n+1) d :=
  let P := pbt_port_signal (n+1) d 0
  let H := fun j k : Fin n =>
    pbt_triple P (pbt_swap 0 j.succ) (pbt_swap 0 k.succ) (pbt_swap j.succ k.succ)
  CFC.sqrt ((3 / ((n : ℂ) * ((n : ℂ)-1))) •
    (∑ j : Fin n, ∑ k : Fin n, if j = k then 0 else H j k))
