import AFTD.Prelude

/-!
# carousel_dist

Topic: graphs   Node: eb662b62eafa

Provenance: formalization of a published result. Source: arXiv:2612.30319 Section 1

For a natural number k and vertices u and v in ZMod (2 * k + 1), the directed distance carousel_dist k u v from u to v is defined to be 0 if u = v, 1 if (v - u).val ∈ Finset.Icc 1 k, and 2 otherwise.
-/

/-- The directed distance from u to v in the carousel tournament on ZMod (2 * k + 1). -/
def carousel_dist (k : ℕ) (u v : ZMod (2 * k + 1)) : ℕ := if u = v then 0
  else if (v - u).val ∈ Finset.Icc 1 k then 1
  else 2
