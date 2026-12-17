import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphOutDegree

/-!
# digraph_out_degree_sum_disjoint_parts

Topic: graphs   Node: 7c19296307fb

Provenance: helper lemma. arXiv:2612.24977 (proof of Lemma 3)

In a finite directed graph, for any family of pairwise disjoint vertex subsets indexed by Fin r, the sum over i of the number of out-neighbors of a vertex v in the i-th subset is at most the total out-degree of v.
-/

/-- The sum of out-degrees into pairwise disjoint subsets is bounded by the total out-degree. -/
lemma digraph_out_degree_sum_disjoint_parts
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    {r : ℕ} (V_parts : Fin r → Finset V)
    (hdisj : ∀ i j, i ≠ j → Disjoint (V_parts i) (V_parts j))
    (v : V) :
    (∑ i, ((V_parts i).filter (D.Adj v)).card) ≤ digraph_out_degree D v := by
  have h_disj' : (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint (fun i => (V_parts i).filter (D.Adj v)) := by
    intro i _ j _ hij
    exact Disjoint.mono (Finset.filter_subset (D.Adj v) (V_parts i)) (Finset.filter_subset (D.Adj v) (V_parts j)) (hdisj i j hij)
  rw [← Finset.card_biUnion h_disj']
  apply Finset.card_le_card
  rw [Finset.biUnion_subset]
  intro i _
  exact Finset.filter_subset_filter (D.Adj v) (Finset.subset_univ (V_parts i))
