import AFTD.Prelude
import AFTD.Kb.Tcs.Op309CubicOutsideEdgeCount

/-!
# op309_cubic_leaf_two_outside_edges

Topic: graphs   Node: c7009a008589

Provenance: helper lemma. Helper for op309_acyclic_leaf_interaction_acyclic_source (OP-309 almost-star port route).

In a cubic graph, a vertex on exactly one edge of R lies on two distinct edges outside R.
-/

theorem op309_cubic_leaf_two_outside_edges
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset G.edgeSet) (hcub : ∀ v, (G.neighborSet v).ncard = 3) (z : V)
    (hz : (R.filter fun e => z ∈ e.1).card = 1) :
    ∃ p p' : G.edgeSet, p ≠ p' ∧ p ∉ R ∧ p' ∉ R ∧ z ∈ p.1 ∧ z ∈ p'.1 := by
  classical
  have h := op309_cubic_outside_edge_count G R hcub z
  have h2 : ((G.incidenceFinset z).filter (fun s => s ∉ R.image Subtype.val)).card = 2 := by omega
  obtain ⟨s₁, s₂, hne, heq⟩ := Finset.card_eq_two.1 h2
  have m1 : s₁ ∈ (G.incidenceFinset z).filter (fun s => s ∉ R.image Subtype.val) := by
    rw [heq]; simp
  have m2 : s₂ ∈ (G.incidenceFinset z).filter (fun s => s ∉ R.image Subtype.val) := by
    rw [heq]; simp
  rw [Finset.mem_filter, SimpleGraph.mem_incidenceFinset] at m1 m2
  refine ⟨⟨s₁, m1.1.1⟩, ⟨s₂, m2.1.1⟩, fun h => hne (congrArg Subtype.val h), ?_, ?_, m1.1.2, m2.1.2⟩
  · exact fun h => m1.2 (Finset.mem_image.2 ⟨_, h, rfl⟩)
  · exact fun h => m2.2 (Finset.mem_image.2 ⟨_, h, rfl⟩)
