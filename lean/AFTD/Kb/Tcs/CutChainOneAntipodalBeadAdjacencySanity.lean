import AFTD.Prelude
import AFTD.Kb.Tcs.CutChainOneAntipodalBead

/-!
# cut_chain_one_antipodal_bead_adjacency_sanity

Topic: graphs   Node: 8d05001bdcb3

Provenance: helper lemma. Sanity check for the indexed one-bead path family.

For c=a=b=2, k=3, p=0, the indexed bead graph has the edges from zero to one and four, and has no edge from two to three.
-/

theorem cut_chain_one_antipodal_bead_adjacency_sanity :
    (cut_chain_one_antipodal_bead 5 2 2 2 3 0).Adj 0 1 ∧
    (cut_chain_one_antipodal_bead 5 2 2 2 3 0).Adj 0 4 ∧
    ¬ (cut_chain_one_antipodal_bead 5 2 2 2 3 0).Adj 2 3 := by
  constructor
  · unfold cut_chain_one_antipodal_bead; simp only [SimpleGraph.fromRel_adj]; decide
  constructor
  · unfold cut_chain_one_antipodal_bead; simp only [SimpleGraph.fromRel_adj]; decide
  · unfold cut_chain_one_antipodal_bead; simp only [SimpleGraph.fromRel_adj]; decide
