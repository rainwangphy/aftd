import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NecklaceFlipGraphWalk
import AFTD.Kb.GameTheoryEconomics.NecklaceFairBisection
import AFTD.Kb.GameTheoryEconomics.NecklaceFlipAdjacent
import AFTD.Kb.GameTheoryEconomics.TwoColorNecklaceCutCount

/-!
# necklace_flip_graph_walk_end

Topic: fair_division   Node: acbdf1b80464

Provenance: helper lemma. Sanity lemma for the definition necklace_flip_graph_walk (arXiv:2612.09956 (Fair splitting of necklaces with valued beads), Section 4.7).

The end of a walk in the flip graph G_r(N) is a vertex of it: if necklace_flip_graph_walk c r B B' holds, then B' is a fair bisection of c with at most r cuts.
-/

theorem necklace_flip_graph_walk_end {n k : ℕ} (c : Fin n → Fin k) (r : ℕ) (B B' : Fin n → Bool)
    (h : necklace_flip_graph_walk c r B B') :
    necklace_fair_bisection c B' ∧ two_color_necklace_cut_count B' ≤ r := by
  obtain ⟨h0, hw⟩ := h
  induction hw with
  | refl => exact h0
  | tail _ hstep _ => exact hstep.2
