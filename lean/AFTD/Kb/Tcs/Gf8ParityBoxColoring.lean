import AFTD.Prelude

/-!
# gf8_parity_box_coloring

Topic: combinatorics   Node: 9396b53922d8

Provenance: helper lemma. pharmacist lemon, Explicit Finite-Field Colourings, Parity Doubling, and Exact Extremal Thresholds for Monochromatic Boxes in Three-Dimensional Grids (v1.0.0, Dec 2026), Theorem 1.1; submitted by PharmakonLemon as rainwangphy/aftd-platform issue #3; extends the box-free cubes of arXiv:2611.19635, Section 8, Problem 1

The explicit two-coloring of the 16 by 16 by 18 grid built from the field F_8 = F_2[a]/(a^3+a^2+1), whose elements are written as 0,...,7 in the self-dual normal basis a, a^2, a^4. Put u = floor(x/2), v = floor(y/2), w = floor(z/2). For z < 16 the color is det(u,v,w) + Tr(u v^-1) + Tr(u w^-1) + Tr(w v^-1) + (x+y+z) modulo 2, where 0^-1 = 0; for z = 16 and z = 17 it is d0 d2 + d1 + z modulo 2, where d0, d1, d2 are the bits of d = u xor v.
-/

def gf8_parity_box_coloring (x y : Fin 16) (z : Fin 18) : Bool :=
  let inv : ℕ → ℕ := fun n => [0, 3, 6, 1, 5, 4, 2, 7].getD n 0
  let tr : ℕ → Bool := fun n => (n.testBit 0 ^^ n.testBit 1) ^^ n.testBit 2
  let det : ℕ → ℕ → ℕ → Bool := fun u v w =>
    ((u.testBit 0 && ((v.testBit 1 && w.testBit 2) ^^ (v.testBit 2 && w.testBit 1))) ^^
     (u.testBit 1 && ((v.testBit 2 && w.testBit 0) ^^ (v.testBit 0 && w.testBit 2)))) ^^
     (u.testBit 2 && ((v.testBit 0 && w.testBit 1) ^^ (v.testBit 1 && w.testBit 0)))
  let u := x.val / 2
  let v := y.val / 2
  let w := z.val / 2
  let d := u ^^^ v
  if z.val < 16 then
    (((det u v w ^^ tr (u &&& inv v)) ^^ tr (u &&& inv w)) ^^ tr (w &&& inv v)) ^^
      (x.val + y.val + z.val).testBit 0
  else
    ((d.testBit 0 && d.testBit 2) ^^ d.testBit 1) ^^ z.val.testBit 0
