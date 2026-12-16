import AFTD.Prelude

/-!
# digraph_restrict

Topic: graphs   Node: e2f4d14620a6

Provenance: helper lemma. step towards directed_cycle_length_bound_from_min_indegree

The sub-digraph of G induced on a finite vertex set S, with vertex type ↥S.
-/

/-- The sub-digraph of G induced on the finset S, as a digraph on the subtype ↥S. -/
def digraph_restrict {V : Type*} (G : Digraph V) (S : Finset V) : Digraph ↥S := ⟨fun u w => G.Adj (u : V) (w : V)⟩
