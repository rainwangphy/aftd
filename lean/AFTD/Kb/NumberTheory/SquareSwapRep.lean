import AFTD.Prelude

/-!
# square_swap_rep

Topic: elementary_number_theory   Node: ce0bfa34cbbf

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1.

Two coordinate identities expressing a square lattice point as an integer combination of three specified vertices.
-/

set_option maxHeartbeats 1800000

set_option maxRecDepth 12000

def square_swap_rep (a b p z : ℤ×ℤ) (u v k : ℤ) : Prop :=
  z.1=u*a.1+v*b.1+k*p.1 ∧ z.2=u*a.2+v*b.2+k*p.2
