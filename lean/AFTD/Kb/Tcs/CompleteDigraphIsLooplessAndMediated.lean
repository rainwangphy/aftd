import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphIsLoopless
import AFTD.Kb.Tcs.DigraphIsMediated

/-!
# complete_digraph_is_loopless_and_mediated

Topic: combinatorics   Node: 13b4dbc3960b

Provenance: helper lemma. folklore

For every natural number n, the complete loopless directed graph on Fin n with edges between all distinct pairs of vertices is both loopless and mediated.
-/

/-- The complete loopless digraph on Fin n is loopless and mediated. -/
theorem complete_digraph_is_loopless_and_mediated (n : ℕ) : digraph_is_loopless (⟨fun u v : Fin n => u ≠ v⟩ : Digraph (Fin n)) ∧ digraph_is_mediated (⟨fun u v : Fin n => u ≠ v⟩ : Digraph (Fin n)) := by
  constructor
  · intro v hv
    exact hv rfl
  · intro u v huv
    exact Or.inl huv
