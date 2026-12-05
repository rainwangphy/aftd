import AFTD.Prelude
import AFTD.Kb.Tcs.TotallyColoredIsIrregular
import AFTD.Kb.Tcs.TotallyColoredSubgraphDegree

/-!
# totally_colored_is_irregular_of_subsingleton

Topic: graphs   Node: f50ba8e77e2e

Provenance: helper lemma. Sanity lemma for totally_colored_is_irregular (arXiv:2612.05704 (Totally colored (F, φ)-irregular graphs), Sec. 1); it is why OP-3045 asks for irregular graphs of unbounded order.

Sanity lemma: a totally coloured graph with at most one vertex is (F, φ)-irregular for every (F, φ).
-/

theorem totally_colored_is_irregular_of_subsingleton {V W C : Type*} [Subsingleton V]
    (G : SimpleGraph V) (χ : V ⊕ G.edgeSet → C) (F : SimpleGraph W) (φ : W ⊕ F.edgeSet → C) :
    totally_colored_is_irregular G χ F φ := by
  exact fun u v huv => absurd (Subsingleton.elim u v) huv
