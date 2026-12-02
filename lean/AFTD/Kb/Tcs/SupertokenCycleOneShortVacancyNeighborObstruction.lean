import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenCycleTwoEndedEscapeCounterexample
import AFTD.Kb.Tcs.SupertokenCycleFixedDirectionCounterexample
import AFTD.Kb.Tcs.SupertokenGraph

/-!
# supertoken_cycle_one_short_vacancy_neighbor_obstruction

Topic: graphs   Node: ff3624acf6a2

Provenance: helper lemma. Independent finite obstruction to a proposed routing criterion for arXiv:2611.06275, Conjecture 4.5 (OP-1169).

On a capacity-two five-cycle with one vacancy and one short coordinate, the distance is eighteen. Flipping any one of the specified antipodal labels at the two neighbors of the vacancy fails within eighteen moves.
-/

open SimpleGraph Finset Fin.CommRing
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem supertoken_cycle_one_short_vacancy_neighbor_obstruction :
    let x : {g : Fin 9→Fin 5 // ∀v,(Finset.univ.filter fun i => g i=v).card ≤ 2} :=
      ⟨![0,1,2,2,3,3,4,4,0],by decide⟩
    let y : {g : Fin 9→Fin 5 // ∀v,(Finset.univ.filter fun i => g i=v).card ≤ 2} :=
      ⟨![3,3,4,4,0,0,2,2,1],by decide⟩
    let sg : Fin 9→Bool := ![false,true,true,true,true,true,false,false,true]
    (supertoken_graph (SimpleGraph.cycleGraph 5) 9 2).dist x y=18 ∧
    ∀i : Fin 9, i=0 ∨ i=2 ∨ i=3 →
      ∀p : (supertoken_graph (SimpleGraph.cycleGraph 5) 9 2).Walk x y, p.length ≤ 18 →
      ¬p.support.IsChain (fun a b => ∀j, a.val j≠b.val j →
        b.val j=if Function.update sg i (!(sg i)) j then a.val j+1 else a.val j-1) := by
  dsimp only
  let x : SupertokenBarriers.C 5 9 2 := ⟨![0,1,2,2,3,3,4,4,0],by decide⟩
  let y : SupertokenBarriers.C 5 9 2 := ⟨![3,3,4,4,0,0,2,2,1],by decide⟩
  let sg : Fin 9→Bool := ![false,true,true,true,true,true,false,false,true]
  constructor
  · obtain ⟨⟨p,hp⟩,all⟩ := SupertokenBarriers.witness (by decide) x y 17 (by decide) (by decide) (by decide)
    obtain ⟨q,hq⟩ := p.reachable.exists_walk_length_eq_dist
    have := all q
    have := SimpleGraph.dist_le p
    change (supertoken_graph (cycleGraph 5) 9 2).dist x y=18
    omega
  · intro i hi p hp ok
    let f (l : Fin 9) := Function.update sg l (!(sg l))
    have no : ∀l : Fin 9, l=0 ∨ l=2 ∨ l=3 → SupertokenBarriers.dsearch 2 (f l) y.val 18 x.val=false := by decide
    have lp : ∀l j (v : Fin 5), SupertokenBarriers.tax (f l) y.val j v≤
      SupertokenBarriers.tax (f l) y.val j (SupertokenBarriers.dest (f l) j v)+1 := by decide
    have yes := SupertokenBarriers.directed_search (f i) y (lp i) 18 x p hp ok
    rw [no i hi] at yes
    contradiction
