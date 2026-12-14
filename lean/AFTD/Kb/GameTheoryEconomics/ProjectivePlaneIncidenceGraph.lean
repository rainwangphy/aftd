import AFTD.Prelude

/-!
# projective_plane_incidence_graph

Topic: combinatorial_games   Node: 093f9755e950

Provenance: original. Related work: arXiv:2611.38026 Section 4

The point-line incidence graph of a configuration with points P and lines L is the bipartite simple graph on P ⊕ L where Sum.inl p and Sum.inr l are adjacent if and only if p ∈ l.
-/

/-- The bipartite point-line incidence graph of a configuration with points P and lines L. -/
def projective_plane_incidence_graph (P L : Type*) [Membership P L] : SimpleGraph (P ⊕ L) := {
  Adj := fun
    | Sum.inl p, Sum.inr l => p ∈ l
    | Sum.inr l, Sum.inl p => p ∈ l
    | _, _ => False
  symm := ⟨by
    rintro (p | l) (p' | l') h
    · contradiction
    · exact h
    · exact h
    · contradiction⟩
  loopless := ⟨by
    rintro (p | l) h <;> contradiction⟩
}
