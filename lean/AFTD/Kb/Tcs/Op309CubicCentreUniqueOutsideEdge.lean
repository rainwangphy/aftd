import AFTD.Prelude
import AFTD.Kb.Tcs.Op309CubicOutsideEdgeCount

/-!
# op309_cubic_centre_unique_outside_edge

Topic: graphs   Node: 39bb511e09df

Provenance: helper lemma. Helper for op309_acyclic_leaf_interaction_acyclic_source (OP-309 almost-star port route).

In a cubic graph, a vertex on exactly two edges of R lies on exactly one edge outside R.
-/

theorem op309_cubic_centre_unique_outside_edge
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset G.edgeSet) (hcub : ∀ v, (G.neighborSet v).ncard = 3) (z : V)
    (hz : (R.filter fun e => z ∈ e.1).card = 2) :
    ∃ p : G.edgeSet, p ∉ R ∧ z ∈ p.1 ∧ ∀ p' : G.edgeSet, p' ∉ R → z ∈ p'.1 → p' = p := by
  classical
  have h := op309_cubic_outside_edge_count G R hcub z
  have h1 : ((G.incidenceFinset z).filter (fun s => s ∉ R.image Subtype.val)).card = 1 := by omega
  obtain ⟨s₁, heq⟩ := Finset.card_eq_one.1 h1
  have m1 : s₁ ∈ (G.incidenceFinset z).filter (fun s => s ∉ R.image Subtype.val) := by
    rw [heq]; simp
  rw [Finset.mem_filter, SimpleGraph.mem_incidenceFinset] at m1
  refine ⟨⟨s₁, m1.1.1⟩, fun h => m1.2 (Finset.mem_image.2 ⟨_, h, rfl⟩), m1.1.2, ?_⟩
  intro p' hp' hzp'
  have : p'.1 ∈ (G.incidenceFinset z).filter (fun s => s ∉ R.image Subtype.val) := by
    rw [Finset.mem_filter, SimpleGraph.mem_incidenceFinset]
    refine ⟨⟨p'.2, hzp'⟩, fun h => ?_⟩
    obtain ⟨g, hg, hgp⟩ := Finset.mem_image.1 h
    exact hp' (Subtype.ext hgp ▸ hg)
  rw [heq, Finset.mem_singleton] at this
  exact Subtype.ext this
