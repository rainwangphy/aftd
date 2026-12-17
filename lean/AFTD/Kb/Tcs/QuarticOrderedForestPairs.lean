import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticTreePairCompletionSum

/-!
# quartic_ordered_forest_pairs

Topic: graphs   Node: 5fac7f147b9d

Provenance: helper lemma. OP-3798, AFTD question from op3440_pinned_tour_parity, with the tree count from arXiv:2304.05299, Theorem 5.17. Identify subgraphs of D with subsets of its edge type. A graph is acyclic iff the empty set is its only even-degree edge subset. One direction uses the edge set of a cycle, the other the degree-one property for a nonempty forest on its support. With the given edge budget complementary forests are both trees. Each unordered decomposition has precisely two orderings since the trees are nonempty and disjoint.

For a finite simple graph D on at least two vertices with 2|V|−2 edges let C be its family of even-degree edge subsets. Twice the number of unordered partitions into two spanning trees equals the number of edge subsets X for which each of X and its complement contains exactly one member of C.
-/

open Finset

theorem quartic_ordered_forest_pairs {V : Type} [Fintype V] [DecidableEq V]
    (D : SimpleGraph V) [DecidableRel D.Adj] (hv : 2 ≤ Fintype.card V)
    (size : Fintype.card D.edgeSet + 2 = 2 * Fintype.card V)
    (C : Finset (Finset D.edgeSet))
    (cycle : ∀ X : Finset D.edgeSet, X ∈ C ↔
      ∀ v : V, Even (X.filter (fun e => v ∈ e.val)).card) :
    2*Nat.card {p : Sym2 (SimpleGraph V) //
      ∃ A B : SimpleGraph V, p = s(A,B) ∧ Disjoint A B ∧ A ⊔ B = D ∧ A.IsTree ∧ B.IsTree} =
    (Finset.univ.filter fun X : Finset D.edgeSet =>
      (C.filter fun c => c ⊆ X).card=1 ∧ (C.filter fun c => c ⊆ Xᶜ).card=1).card := by
  classical
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty D.edgeSet := Fintype.card_pos_iff.mp (by omega)
  rw [Q3798Graph.fam_id D C cycle]
  rw [show 2*Nat.card {p : Sym2 (SimpleGraph V) //
      ∃ A B : SimpleGraph V, p = s(A,B) ∧ Disjoint A B ∧ A ⊔ B = D ∧ A.IsTree ∧ B.IsTree} =
    (Q3798Graph.parts D SimpleGraph.IsTree).card from
      quartic_graph_partition_count D (Classical.arbitrary _) SimpleGraph.IsTree]
  congr 1
  ext X
  rw [Q3798Graph.parts_mem,Q3798Graph.trees,Q3798Graph.trees,mem_filter_univ]
  change (_ ∧ _) ↔ Q3798.cnt (Q3798Graph.family D) X=1 ∧ Q3798.cnt (Q3798Graph.family D) Xᶜ=1
  refine ⟨fun h => ⟨h.1.1,h.2.1⟩,fun h => ?_⟩
  have a := Q3798Graph.budget D X h.1
  have b := Q3798Graph.budget D Xᶜ h.2
  have c := card_add_card_compl X
  exact ⟨⟨h.1,by omega⟩,h.2,by omega⟩
