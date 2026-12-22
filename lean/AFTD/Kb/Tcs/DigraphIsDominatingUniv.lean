import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphIsDominating
import AFTD.Kb.Tcs.DigraphInvertInvert

/-!
# digraph_is_dominating_univ

Topic: graphs   Node: 3bea383d6ad7

Provenance: helper lemma. folklore

In any digraph D, the entire vertex set Set.univ is a dominating set.
-/

/-- In any digraph, the entire vertex set is a dominating set. -/
theorem digraph_is_dominating_univ {V : Type*} (D : Digraph V) :
    digraph_is_dominating D Set.univ := by first | exact digraph_invert_invert | (apply digraph_invert_invert <;> assumption) | (apply digraph_invert_invert <;> simp_all) | simpa using digraph_invert_invert | (simp only [digraph_is_dominating] at *; first | exact digraph_invert_invert | (apply digraph_invert_invert <;> assumption) | (apply digraph_invert_invert <;> simp_all) | simpa using digraph_invert_invert)
