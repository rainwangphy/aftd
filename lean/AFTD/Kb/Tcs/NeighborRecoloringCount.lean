import AFTD.Prelude

/-!
# neighbor_recoloring_count

Topic: graphs   Node: f57996ca5ae7

Provenance: formalization of a published result. Source: arXiv:2612.08268 Lemma 1

Given a simple graph G on vertex type V, a designated vertex v : V, and a recoloring sequence σ' of colorings V → C, the number of steps in σ' that recolor an open neighbor of v is the count of consecutive transitions (c₁, c₂) in σ' where some neighbor u ∈ G.neighborSet v changes color (c₁ u ≠ c₂ u).
-/

/-- The number of steps in a recoloring sequence that recolor an open neighbor of vertex v. -/
noncomputable def neighbor_recoloring_count {V C : Type*}
    (G : SimpleGraph V) (v : V) (σ' : List (V → C)) : ℕ := haveI : ∀ p : Prop, Decidable p := fun _ => Classical.propDecidable _
  (σ'.zip σ'.tail).countP (fun ⟨c₁, c₂⟩ => decide (∃ u ∈ G.neighborSet v, c₁ u ≠ c₂ u))
