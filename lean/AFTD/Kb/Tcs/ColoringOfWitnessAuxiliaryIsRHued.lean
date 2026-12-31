import AFTD.Prelude
import AFTD.Kb.Tcs.LeWitnessAuxiliaryGraph
import AFTD.Kb.Tcs.IsRHuedColoring
import AFTD.Kb.Tcs.WitnessAuxiliaryGraph
import AFTD.Kb.Tcs.IsWitnessSystem

/-!
# coloring_of_witness_auxiliary_is_r_hued

Topic: graphs   Node: 539cbe0e0c36

Provenance: formalization of a published result. Source: arXiv:2612.46373 Proposition 2.2(1)

Let G be a finite simple graph, let k and r be natural numbers, and let W be a witness system of G with parameter r. For every proper k-coloring c of the witness auxiliary graph witness_auxiliary_graph G W, the restriction of c to G via the canonical inclusion is an r-hued coloring of G.
-/

/-- Every proper k-coloring of the witness auxiliary graph is an r-hued coloring of G under restriction. -/
theorem coloring_of_witness_auxiliary_is_r_hued
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k r : ℕ) (W : V → Finset V) (hW : is_witness_system G r W)
    (c : (witness_auxiliary_graph G W).Coloring (Fin k)) :
    is_r_hued_coloring G r (c.comp (SimpleGraph.Hom.ofLE (le_witness_auxiliary_graph G W))) := by
  intro v
  rw [← hW.2 v]
  have hsub : (W v).image (c.comp (SimpleGraph.Hom.ofLE (le_witness_auxiliary_graph G W)))
      ⊆ (G.neighborFinset v).image (c.comp (SimpleGraph.Hom.ofLE (le_witness_auxiliary_graph G W))) :=
    Finset.image_subset_image (hW.1 v)
  refine le_trans ?_ (Finset.card_le_card hsub)
  rw [Finset.card_image_of_injOn]
  intro x hx y hy hxy
  by_contra hne
  have hadj : (witness_auxiliary_graph G W).Adj x y := ⟨hne, Or.inr ⟨v, hx, hy⟩⟩
  have hcx : (c.comp (SimpleGraph.Hom.ofLE (le_witness_auxiliary_graph G W))) x = c x := rfl
  have hcy : (c.comp (SimpleGraph.Hom.ofLE (le_witness_auxiliary_graph G W))) y = c y := rfl
  have hne2 : c x ≠ c y := c.map_adj hadj
  exact hne2 (hcx ▸ hcy ▸ hxy)
