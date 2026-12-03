import AFTD.Prelude

/-!
# bead_count_expression

Topic: graphs   Node: 1548738e7a04

Provenance: helper lemma. Endpoint transfer for an antipodal cycle bead toward arXiv:2612.00029, Conjecture 1.

The explicit two-endpoint and one-internal-bead connected-set counting expression in integer parameters.
-/

def bead_count_expression (x y z l r q k da db : ℤ) : ℤ :=
  (2*x+1-da+l*(x+2)+l*(l-1)/2) +
  (2*y+1-db+r*(y+2)+r*(r-1)/2) +
  k*(k-1)-1+(x+l+y+r)*z+(x+l)*(y+r)*q
