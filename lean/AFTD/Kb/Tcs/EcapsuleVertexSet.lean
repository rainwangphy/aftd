import AFTD.Prelude

/-!
# ecapsule_vertex_set

Topic: combinatorics   Node: 7497ac288fe5

Provenance: helper lemma. step towards op_4225_capsule_trade_even_lower_bound

The vertex set of the extended capsule (e-capsule) with centre pair P is the set of vertices of Q_N adjacent to (at Hamming distance 1 from) at least one centre in P.
-/

/-- Vertex set of the e-capsule whose centre pair is P: the union of the open neighbourhoods of the centres. -/
def ecapsule_vertex_set (N : ℕ) (P : Finset (Fin N → ZMod 2)) : Finset (Fin N → ZMod 2) := Finset.univ.filter (fun z => ∃ a ∈ P, hammingDist a z = 1)
