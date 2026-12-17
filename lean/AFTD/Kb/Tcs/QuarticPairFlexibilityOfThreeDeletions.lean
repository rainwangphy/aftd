import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticThreeEdgeParity
import AFTD.Kb.Tcs.QuarticTwoEdgeTreeMass
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.C

/-!
# quartic_pair_flexibility_of_three_deletions

Topic: graphs   Node: e135637c605c

Provenance: helper lemma. OP-3798, proposed here from op3440_pinned_tour_parity. Compare arXiv:2304.05299, Theorem 5.17 and https://www.dpmms.cam.ac.uk/~agt2/HC.pdf, Theorem 2.1. Apply the three-edge parity identity twice with different distinguished edges. An odd count supplies a partition for each required coloring.

Take three distinct edges in a connected simple quartic graph with at least five vertices. Sum the unordered two-tree partition counts after deleting each disjoint pair among them, ignoring incident pairs. If the sum is two modulo four then one Hamilton decomposition puts e with f opposite p, and another puts e with p opposite f.
-/

open Finset
set_option maxHeartbeats 4400000
set_option maxRecDepth 3600
namespace Q3798Graph
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (hc : G.Connected)

include reg hc in
lemma triple_parts (n : 5 ≤ Fintype.card I) (p e f : G.edgeSet)
    (pe : p≠e) (pf : p≠f) (ef : e≠f)
    (m : (removedTrees G p e+removedTrees G p f+removedTrees G e f)%4=2) :
    ∃ A B : SimpleGraph I, Disjoint A B ∧ A ⊔ B=G ∧ tour A ∧ tour B ∧
      e.val∈A.edgeSet ∧ f.val∈A.edgeSet ∧ p.val∈B.edgeSet := by
  have h := (quartic_three_edge_parity G reg hc n p e f pe pf ef).trans m
  obtain ⟨X,k⟩ := card_pos.mp (show 0 < (pinnedTours G p e f).card by omega)
  obtain ⟨a,b,c,d⟩ := mem_filter.mp k
  have t := (parts_mem G _ _).mp a
  have q := graph_pair G X
  exact ⟨graph G X,graph G Xᶜ,q.1,q.2,t.1,t.2,(graph_mem G X e).mpr c,
      (graph_mem G X f).mpr d,(graph_mem G Xᶜ p).mpr (mem_compl.mpr b)⟩

end
end Q3798Graph

open scoped Classical in
theorem quartic_pair_flexibility_of_three_deletions {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4)
    (hc : G.Connected) (n : 5 ≤ Fintype.card I) (p e f : G.edgeSet)
    (pe : p≠e) (pf : p≠f) (ef : e≠f)
    (m : (Q3798Graph.removedTrees G p e + Q3798Graph.removedTrees G p f +
      Q3798Graph.removedTrees G e f) % 4 = 2) :
    let pair := fun A B : SimpleGraph I =>
      Disjoint A B ∧ A ⊔ B = G ∧ A.Connected ∧ A.IsRegularOfDegree 2 ∧
        B.Connected ∧ B.IsRegularOfDegree 2
    (∃ A B : SimpleGraph I, pair A B ∧ e.val ∈ A.edgeSet ∧ f.val ∈ A.edgeSet ∧ p.val ∈ B.edgeSet) ∧
    (∃ A B : SimpleGraph I, pair A B ∧ e.val ∈ A.edgeSet ∧ p.val ∈ A.edgeSet ∧ f.val ∈ B.edgeSet) := by
  classical
  intro pair
  have z : (Q3798Graph.removedTrees G f e + Q3798Graph.removedTrees G f p +
      Q3798Graph.removedTrees G e p) % 4 = 2 := by
    rw [Q3798Graph.removed_comm G f e,Q3798Graph.removed_comm G f p,
      Q3798Graph.removed_comm G e p]
    omega
  obtain ⟨A,B,d,u,a,b,c⟩ := Q3798Graph.triple_parts G reg hc n p e f pe pf ef m
  obtain ⟨D,E,g,v,x,y,r⟩ := Q3798Graph.triple_parts G reg hc n f e p ef.symm pf.symm pe.symm z
  exact ⟨⟨A,B,⟨d,u,a.1,a.2,b.1,b.2⟩,c⟩,⟨D,E,⟨g,v,x.1,x.2,y.1,y.2⟩,r⟩⟩
