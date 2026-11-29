import AFTD.Prelude
import AFTD.Kb.Tcs.Op1957ExceptionalPoolExampleGraph
import AFTD.Kb.Tcs.IsKExtendable
import AFTD.Kb.Tcs.ExtendibleMatchableTwoKVerticesComplementMatchable
import AFTD.Kb.Tcs.PerfectMatchingOfAdjacencyInvolution
import AFTD.Kb.Tcs.InducedPerfectMatchingNeighborsCardBound
import AFTD.Kb.Tcs.Op1957ExceptionalPoolExampleForbidden

/-!
# op1957_exceptional_pool_example_not_extendible

Topic: graphs   Node: 1045b772aa67

Provenance: helper lemma. OP-1957; exceptional 44-vertex graph, experiments 40070–40073.

The exceptional 44-vertex graph is not 11-extendible.
-/

instance op1957_exceptional_pool_example_not_extendible_forbidden_dec (u v : Fin 44) :
    Decidable (op1957_exceptional_pool_example_forbidden u v) := by
  unfold op1957_exceptional_pool_example_forbidden
  infer_instance

instance op1957_exceptional_pool_example_not_extendible_adj_dec :
    DecidableRel op1957_exceptional_pool_example_graph.Adj := by
  intro u v
  unfold op1957_exceptional_pool_example_graph
  dsimp
  infer_instance

def op1957_exceptional_pool_example_not_extendible_bad_R : Finset (Fin 44) :=
  {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22, 23, 24, 33, 34, 35, 36, 37, 38, 39}

def op1957_exceptional_pool_example_not_extendible_bad_S : Finset (Fin 44) :=
  Finset.univ \ op1957_exceptional_pool_example_not_extendible_bad_R

def op1957_exceptional_pool_example_not_extendible_bad_U : Finset (Fin 44) :=
  {6, 7, 8, 9}

def op1957_exceptional_pool_example_not_extendible_bad_T : Finset (Fin 44) :=
  {10, 11, 12}

def op1957_exceptional_pool_example_not_extendible_bad_mate : Fin 44 → Fin 44 :=
  ![43, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 42, 41, 40, 32, 31, 30, 29, 28, 27, 22, 23, 24, 26, 25, 21, 20, 19, 18, 17, 16, 33, 34, 35, 36, 37, 38, 39, 15, 14, 13, 0]

theorem op1957_exceptional_pool_example_not_extendible : ¬ is_k_extendable op1957_exceptional_pool_example_graph 11 := by
  classical
  intro hext
  let S := {v : Fin 44 | v ∈ op1957_exceptional_pool_example_not_extendible_bad_S}
  let f (v : S) : S := ⟨op1957_exceptional_pool_example_not_extendible_bad_mate v.val, by revert v; decide⟩
  have hi : Function.Involutive f := by intro v; revert v; decide
  have ha : ∀ v : S, (op1957_exceptional_pool_example_graph.induce S).Adj v (f v) := by
    intro v; revert v; decide
  have hS : ∃ P : (op1957_exceptional_pool_example_graph.induce S).Subgraph, P.IsPerfectMatching :=
    perfect_matching_of_adjacency_involution _ f hi ha
  have hsize : S.ncard = 2 * 11 := by
    change (op1957_exceptional_pool_example_not_extendible_bad_S : Set (Fin 44)).ncard = 2 * 11
    rw [Set.ncard_coe_finset]
    decide
  have hcomp : Sᶜ = {v : Fin 44 | v ∈ op1957_exceptional_pool_example_not_extendible_bad_R} := by
    ext v
    simp [S, op1957_exceptional_pool_example_not_extendible_bad_S]
  have hR := extendible_matchable_two_k_vertices_complement_matchable op1957_exceptional_pool_example_graph 11 hext S hsize hS
  rw [hcomp] at hR
  have hU : op1957_exceptional_pool_example_not_extendible_bad_U ⊆ op1957_exceptional_pool_example_not_extendible_bad_R := by decide
  have hcover : ∀ u ∈ op1957_exceptional_pool_example_not_extendible_bad_U, ∀ v ∈ op1957_exceptional_pool_example_not_extendible_bad_R,
      op1957_exceptional_pool_example_graph.Adj u v → v ∈ op1957_exceptional_pool_example_not_extendible_bad_T := by decide
  have hb := induced_perfect_matching_neighbors_card_bound op1957_exceptional_pool_example_graph op1957_exceptional_pool_example_not_extendible_bad_R
    op1957_exceptional_pool_example_not_extendible_bad_U op1957_exceptional_pool_example_not_extendible_bad_T hU hcover hR
  have hn : ¬ op1957_exceptional_pool_example_not_extendible_bad_U.card ≤ op1957_exceptional_pool_example_not_extendible_bad_T.card := by decide
  exact hn hb
