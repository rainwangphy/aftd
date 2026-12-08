import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportDet

/-!
# davenport_triangle_weight

Topic: elementary_number_theory   Node: bd48180a17fd

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1

The cofactor gcd of three planar integer vectors.
-/

def davenport_triangle_weight (a b c : ℤ × ℤ) : ℕ := (((davenport_det b c).natAbs.gcd (davenport_det c a).natAbs).gcd (davenport_det a b).natAbs)
