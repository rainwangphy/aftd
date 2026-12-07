import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056LiftablePairProperty
import AFTD.Kb.Tcs.Op1056BelowPlotkinPairProperty
import AFTD.Kb.Tcs.Op1056MixedPlotkinNextColoring

/-!
# op1056_plotkin_reduces_pair_bottleneck

Topic: combinatorics   Node: 4ffdca60f5ee

Provenance: helper lemma. OP-1056, well-covered powers of Cartesian products, https://arxiv.org/html/2611.03956 §5.2.

The universal replacement-pair coloring property is equivalent to its restriction to minimum distances strictly below the mixed-alphabet mean Hamming distance.
-/

theorem op1056_plotkin_reduces_pair_bottleneck :
    op1056_liftable_pair_property ↔ op1056_below_plotkin_pair_property := by
  constructor
  · intro h n a r ha _; exact h n a r ha
  · intro h n a r ha
    by_cases hl : (r:ℝ)+1 < ∑ i,(1-(a i:ℝ)⁻¹)
    · exact h n a r ha hl
    dsimp only
    rintro ⟨C,D,hC,hD,hd⟩
    obtain ⟨f,hf,_⟩ := op1056_mixed_plotkin_next_coloring n r a ha (le_of_not_gt hl) C hC.1
    obtain ⟨g,hg,_⟩ := op1056_mixed_plotkin_next_coloring n r a ha (le_of_not_gt hl) D hD.1
    exact ⟨C,D,hC,hD,hd,⟨f,hf⟩,⟨g,hg⟩⟩
