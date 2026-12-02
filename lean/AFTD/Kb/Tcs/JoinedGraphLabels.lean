import AFTD.Prelude
import AFTD.Kb.Tcs.JoinedGraphEdgesEquiv

/-!
# joined_graph_labels

Topic: algorithms   Node: d1d9ea7df73a

Provenance: helper lemma. Helper for OP-2680, arXiv:2611.40522, Corollary 4; formalization of the one-point-sum comparison adversary.

For two labelled simple graphs embedded with at most one shared vertex, their joined graph has a concatenated edge labelling that maps each factor label to its embedded edge.
-/

open scoped Classical

theorem joined_graph_labels {n1 n2 N a b : ℕ}
    (G1 : SimpleGraph (Fin n1)) (G2 : SimpleGraph (Fin n2))
    (f : Fin n1 ↪ Fin N) (g : Fin n2 ↪ Fin N) (r : Fin N)
    (overlap : ∀ x y, f x = g y → f x = r)
    (labels1 : Fin a ≃ G1.edgeSet) (labels2 : Fin b ≃ G2.edgeSet) :
    ∃ labels : Fin (a+b) ≃ (G1.map f ⊔ G2.map g).edgeSet,
      (∀ i, (labels (Fin.castAdd b i)).val = (labels1 i).val.map f) ∧
      (∀ j, (labels (Fin.natAdd a j)).val = (labels2 j).val.map g) := by
  classical
  obtain ⟨E,hE1,hE2⟩ := joined_graph_edges_equiv G1 G2 f g r overlap
  let sumLabels : Fin a ⊕ Fin b ≃ G1.edgeSet ⊕ G2.edgeSet := Equiv.sumCongr labels1 labels2
  let labels : Fin (a+b) ≃ (G1.map f ⊔ G2.map g).edgeSet := finSumFinEquiv.symm.trans (sumLabels.trans E)
  refine ⟨labels, ?_, ?_⟩
  · intro i
    simpa [labels,sumLabels] using hE1 (labels1 i)
  · intro j
    simpa [labels,sumLabels] using hE2 (labels2 j)
