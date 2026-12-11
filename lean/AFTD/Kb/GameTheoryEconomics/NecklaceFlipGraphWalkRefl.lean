import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NecklaceFlipGraphWalk
import AFTD.Kb.GameTheoryEconomics.NecklaceFairBisection
import AFTD.Kb.GameTheoryEconomics.NecklaceFlipAdjacent
import AFTD.Kb.GameTheoryEconomics.TwoColorNecklaceCutCount

/-!
# necklace_flip_graph_walk_refl

Topic: fair_division   Node: 8573af17ef6e

Provenance: helper lemma. Sanity lemma for the definition necklace_flip_graph_walk (arXiv:2612.09956 (Fair splitting of necklaces with valued beads), Section 4.7).

Every fair bisection with at most r cuts is joined to itself by the empty walk in the flip graph G_r(N).
-/

theorem necklace_flip_graph_walk_refl {n k : ℕ} (c : Fin n → Fin k) (r : ℕ) (B : Fin n → Bool)
    (hf : necklace_fair_bisection c B) (hr : two_color_necklace_cut_count B ≤ r) :
    necklace_flip_graph_walk c r B B := by
  exact ⟨⟨hf, hr⟩, Relation.ReflTransGen.refl⟩
