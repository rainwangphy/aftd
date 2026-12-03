import AFTD.Prelude

/-!
# cut_end_gadget

Topic: graphs   Node: a5fc67abf045

Provenance: helper lemma. Endpoint gadget counts for the one-bead decomposition toward arXiv:2612.00029, Conjecture 1.

For n≥2 the endpoint gadget is the n-cycle except at n=3, where it is a three-vertex star rooted at its center.
-/

def cut_end_gadget (n : ℕ) (hn : 2 ≤ n) : SimpleGraph (Fin n) :=
  if n=3 then SimpleGraph.starGraph ⟨0,by omega⟩ else SimpleGraph.cycleGraph n
