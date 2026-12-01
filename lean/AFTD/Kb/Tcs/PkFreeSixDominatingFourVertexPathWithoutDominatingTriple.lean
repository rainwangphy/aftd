import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleTwoMobileFixedBlockObstruction
import AFTD.Kb.Tcs.PkFreeSixCopBoundOfDominatingHoleWithoutAdjacentAlternatingCenters
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.G

/-!
# pk_free_six_dominating_four_vertex_path_without_dominating_triple

Topic: graphs   Node: 237fc3eca058

Provenance: helper lemma. OP-606, arXiv:1402.7213, connected domination theorem; experiment 45896.

A connected eleven-vertex graph with no induced six-vertex path has a dominating induced four-vertex path and admits capture with three cops, although no triple of vertices dominates the graph.
-/

namespace Op606DomPath

def row : Fin 11 → ℕ := ![786,1061,586,1412,1217,130,20,568,9,133,26]

def graph : SimpleGraph (Fin 11) where
  Adj x y := (row x).testBit y.val = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel graph.Adj := fun x y =>
  inferInstanceAs (Decidable ((row x).testBit y.val = true))

def rowRank : Fin 11 → ℕ := ![0,1,2,2,1,2,2,2,1,1,2]

theorem conn : graph.Connected := by
  have layer : ∀ x : Fin 11, x.val≠0 → ∃ y, graph.Adj y x ∧ ((rowRank y) < (rowRank x)) := by decide
  have root (x : Fin 11) : graph.Reachable 0 x := by
    induction hn : rowRank x using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases h : x=0
      · subst x; exact SimpleGraph.Reachable.rfl
      · obtain ⟨y,e,lt⟩ := layer x (fun h0 => h (Fin.ext h0))
        exact (ih _ (hn ▸ lt) y rfl).trans e.reachable
  exact ⟨fun x y => (root x).symm.trans (root y)⟩

def P : SimpleGraph.pathGraph 4 ↪g graph where
  toFun i := ⟨i.val,by have:=i.isLt; omega⟩
  inj' := fun _ _ h => Fin.ext (congrArg (fun v : Fin 11 => v.val) h)
  map_rel_iff' := by intro i j; rw [SimpleGraph.pathGraph_adj]; fin_cases i <;> fin_cases j <;> decide

def H : SimpleGraph.cycleGraph 6 ↪g graph where
  toFun := ![0,1,2,3,7,4]
  inj' := by decide
  map_rel_iff' := by decide

end Op606DomPath

theorem pk_free_six_dominating_four_vertex_path_without_dominating_triple :
    ∃ G : SimpleGraph (Fin 11), G.Connected ∧ IsPkFree G 6 ∧ HasCopWinStrategy G 3 ∧
    (∃ p : SimpleGraph.pathGraph 4 ↪g G, ∀ z, ∃ i, z=p i ∨ G.Adj z (p i)) ∧
    ∀ a b c, ∃ z, z≠a ∧ ¬G.Adj a z ∧ z≠b ∧ ¬G.Adj b z ∧ z≠c ∧ ¬G.Adj c z := by
  have no6 : IsPkFree Op606DomPath.graph 6 := Op606Chambers.no_path_of_dead _ (by decide) (by decide)
  refine ⟨Op606DomPath.graph,Op606DomPath.conn,no6,?_,⟨Op606DomPath.P,by decide⟩,by decide⟩
  exact pk_free_six_cop_bound_of_dominating_hole_without_adjacent_alternating_centers Op606DomPath.graph no6 Op606DomPath.H
    (by decide) (by decide)
