import AFTD.Prelude
import AFTD.Kb.Tcs.MultigraphCutSize
import AFTD.Kb.Tcs.Multigraph

/-!
# multigraph_cut_size_compl

Topic: combinatorics   Node: e9bdc978afe8

Provenance: helper lemma. arXiv:2612.07810, Section 5

In any finite multigraph G, the cut size of the complement Sᶜ equals the cut size of S.
-/

/-- The cut size in a multigraph is symmetric under taking complements. -/
theorem multigraph_cut_size_compl {V : Type*} [Fintype V] [DecidableEq V] (G : Multigraph V) (S : Finset V) : multigraph_cut_size G Sᶜ = multigraph_cut_size G S := by
  unfold multigraph_cut_size
  simp only [compl_compl]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  exact G.symm y x
