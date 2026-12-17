import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.DavenportTriangleWeight

/-!
# square_triangle_envelope_values

Topic: elementary_number_theory   Node: 960bf0ca114f

Provenance: original. Related work: arXiv:2610.16562

Given natural numbers m and L, the set of values max(A,B,C) - (D - L) over triples a, b, c in [-m, m]^2 with strictly positive determinants A=det(b,c), B=det(c,a), C=det(a,b), weight gcd(A,B,C)=1, and determinant sum D=A+B+C >= L.
-/

/-- The set of triangle envelope values max(A,B,C) - (D - L) over primitive positive triangles in [-m,m]^2 with D >= L. -/
def square_triangle_envelope_values (m L : ℕ) : Set ℤ :=
  { max (davenport_det b c) (max (davenport_det c a) (davenport_det a b)) -
      (davenport_det b c + davenport_det c a + davenport_det a b - (L : ℤ)) |
    (a : ℤ × ℤ) (_ : a ∈ int_box_two m)
    (b : ℤ × ℤ) (_ : b ∈ int_box_two m)
    (c : ℤ × ℤ) (_ : c ∈ int_box_two m)
    (_ : 0 < davenport_det b c)
    (_ : 0 < davenport_det c a)
    (_ : 0 < davenport_det a b)
    (_ : davenport_triangle_weight a b c = 1)
    (_ : (L : ℤ) ≤ davenport_det b c + davenport_det c a + davenport_det a b) }
