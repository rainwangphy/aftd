import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenCycleTwoEndedEscapeCounterexample
import AFTD.Kb.Tcs.SupertokenCycleFixedDirectionCounterexample
import AFTD.Kb.Tcs.SupertokenGraph

/-!
# supertoken_cycle_one_short_crossing_partner_obstruction

Topic: graphs   Node: 7405e55cbcf5

Provenance: helper lemma. Independent finite obstruction to a proposed routing criterion for arXiv:2611.06275, Conjecture 4.5 (OP-1169).

At one vacancy on the capacity-two five-cycle, eight coordinate distances are two and the ninth is one. The constrained distance is eighteen. Choosing the negative label at the exceptional label’s predecessor as the single rerouted label still fails within this budget.
-/

open SimpleGraph Finset Fin.CommRing
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem supertoken_cycle_one_short_crossing_partner_obstruction :
    let x : {g : Fin 9→Fin 5 // ∀v,(Finset.univ.filter fun i => g i=v).card ≤ 2} :=
      ⟨![0,1,2,2,3,3,4,4,0],by decide⟩
    let y : {g : Fin 9→Fin 5 // ∀v,(Finset.univ.filter fun i => g i=v).card ≤ 2} :=
      ⟨![3,3,4,4,0,1,2,2,1],by decide⟩
    let sg : Fin 9→Bool := ![false,true,true,true,true,false,false,true,true]
    (∑ i, min (x.val i-y.val i).val (y.val i-x.val i).val)=17 ∧
    (supertoken_graph (SimpleGraph.cycleGraph 5) 9 2).dist x y=18 ∧
    ∀p : (supertoken_graph (SimpleGraph.cycleGraph 5) 9 2).Walk x y, p.length ≤ 18 →
      ¬p.support.IsChain (fun a b => ∀i, a.val i≠b.val i →
        b.val i=if sg i then a.val i+1 else a.val i-1) := by
  dsimp only
  let x : SupertokenBarriers.C 5 9 2 := ⟨![0,1,2,2,3,3,4,4,0],by decide⟩
  let y : SupertokenBarriers.C 5 9 2 := ⟨![3,3,4,4,0,1,2,2,1],by decide⟩
  let sg : Fin 9→Bool := ![false,true,true,true,true,false,false,true,true]
  refine ⟨by decide,?_,?_⟩
  · obtain ⟨⟨p,hp⟩,all⟩ := SupertokenBarriers.witness (by decide) x y 17 (by decide) (by decide) (by decide)
    obtain ⟨q,hq⟩ := p.reachable.exists_walk_length_eq_dist
    have := all q
    have := SimpleGraph.dist_le p
    change (supertoken_graph (cycleGraph 5) 9 2).dist x y=18
    omega
  · intro p hp ok
    have no : SupertokenBarriers.dsearch 2 sg y.val 18 x.val=false := by decide
    have yes := SupertokenBarriers.directed_search sg y (by decide) 18 x p hp ok
    simp [no] at yes
