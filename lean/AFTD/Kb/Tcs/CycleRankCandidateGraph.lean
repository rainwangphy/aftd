import AFTD.Prelude
import AFTD.Kb.Tcs.MissingStarCore
import AFTD.Kb.Tcs.TreeAttachPendantPath

/-!
# cycle_rank_candidate_graph

Topic: graphs   Node: ae3f829f3154

Provenance: formalization of a published result. Source: OP-3187; arXiv:2611.34295

Given core parameters p and r with 2 ≤ p, cycle_rank_candidate_graph p r a b is the graph obtained from the missing-star core on Fin p by attaching a pendant path of length b at vertex 1 and a pendant path of length a at vertex 0.
-/

/-- Two-arm graph with pendant paths of lengths a and b attached at roots 0 and 1 of the missing-star core. -/
def cycle_rank_candidate_graph (p r a b : ℕ) (hp : 2 ≤ p) :
    SimpleGraph (Fin a ⊕ (Fin b ⊕ Fin p)) := tree_attach_pendant_path a
    (tree_attach_pendant_path b (missing_star_core p r) ⟨1, hp⟩)
    (Sum.inr ⟨0, by omega⟩)
