import AFTD.Prelude
import AFTD.Kb.Tcs.WordGraph

/-!
# word_graph_injective

Topic: information   Node: 503ed56fcbdf

Provenance: helper lemma. scout/2612-06173-asymptotically-tight-bound-for-traceability-codes-of-genera.md:176

The function mapping each word to its word graph is injective.
-/

/-- The word graph operation on words is injective. -/
theorem word_graph_injective {n q : ℕ} : Function.Injective (word_graph (n := n) (q := q)) := by
  intro v w h
  funext i
  have hmem : (i, v i) ∈ word_graph w := by
    rw [← h]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rw [word_graph, Finset.mem_image] at hmem
  obtain ⟨j, -, hj⟩ := hmem
  simp only [Prod.mk.injEq] at hj
  obtain ⟨hji, hvj⟩ := hj
  subst j
  exact hvj.symm
