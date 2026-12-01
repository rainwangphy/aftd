import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleDominatedFarRegionOfLengthEightToTen
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.G

/-!
# pk_free_eleven_hole_complete_three_step_gates_allow_incomplete_four_step_gate

Topic: graphs   Node: 6e87bc23ab2b

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1. Experiments 46045 and 46761.

A connected 25-vertex graph with no induced eleven-vertex path contains an induced eleven-cycle and a two-vertex far component. At every pair of sites three steps apart there is a gate with exactly those contacts that meets both far vertices. A gate with exactly contacts zero and four avoids the zero–three gate and meets just one far vertex.
-/

namespace Op606LongWitness
def extend {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Nat → Fin n → List (Fin n) → Bool
  | 0, _, _ => true
  | l+1, v, available => available.any fun w => decide (G.Adj v w) &&
      extend G l w (available.filter fun t => decide (t≠w ∧ ¬G.Adj v t))

theorem follow {n k : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : SimpleGraph.pathGraph k ↪g G) (l : Nat) (i : Fin k) (room : i.val+l<k)
    (available : List (Fin n)) (includes : ∀ j : Fin k, i<j → f j∈available) :
    extend G l (f i) available=true := by
  induction l generalizing i available with
  | zero => rfl
  | succ l ih =>
    let j : Fin k := ⟨i.val+1,by omega⟩
    have val : j.val=i.val+1 := rfl
    have edge : G.Adj (f i) (f j) := by
      apply f.map_rel_iff.mpr
      rw [SimpleGraph.pathGraph_adj]
      omega
    simp only [extend,List.any_eq_true]
    refine ⟨f j,includes j (by change i.val<j.val; omega),?_⟩
    rw [Bool.and_eq_true]
    refine ⟨decide_eq_true edge,ih j (by omega) _ ?_⟩
    intro t jt
    have gt : j.val<t.val := jt
    have ne : f t≠f j := fun eq => (ne_of_gt jt) (f.injective eq)
    have non : ¬G.Adj (f i) (f t) := by
      intro h
      have bad := f.map_rel_iff.mp h
      rw [SimpleGraph.pathGraph_adj] at bad
      omega
    exact List.mem_filter.mpr ⟨includes t (by change i.val<t.val; omega),by simpa only [decide_eq_true_eq] using And.intro ne non⟩

def rows : Fin 25 → Nat := ![18883586,4210693,8421386,73748,16924712,294992,589984,1179968,2359936,4719872,9437697,33550336,16771072,16766985,33536018,33519652,33486920,33421456,33290528,33028672,32504960,31455489,29358594,25164804,16762897]
def rel (i j : Fin 25) : Prop := (rows i).testBit j.val=true
instance : DecidableRel rel := fun _ _ => inferInstanceAs (Decidable (_=true))
def graph : SimpleGraph (Fin 25) where
  Adj := rel
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel rel)
def cycle : SimpleGraph.cycleGraph 11 ↪g graph where
  toFun := fun i => ⟨i.val,by omega⟩
  inj' := fun _ _ e => Fin.ext (congrArg (fun x : Fin 25 => x.val) e)
  map_rel_iff' := by decide
def gates (i : Fin 11) : Fin 25 := ⟨13+i.val,by omega⟩
theorem connected : graph.Connected := by
  have cover : ∀ z : Fin 25, z=11 ∨ graph.Adj 11 z ∨ (∃ u, graph.Adj 11 u ∧ graph.Adj u z) ∨ ∃ u v, graph.Adj 11 u ∧ graph.Adj u v ∧ graph.Adj v z := by decide
  have hr (z : Fin 25) : graph.Reachable 11 z := by
    rcases cover z with rfl|h|⟨u,hu,uz⟩|⟨u,v,hu,uv,vz⟩
    · exact SimpleGraph.Reachable.rfl
    · exact h.reachable
    · exact hu.reachable.trans uz.reachable
    · exact (hu.reachable.trans uv.reachable).trans vz.reachable
  exact ⟨fun i j => (hr i).symm.trans (hr j)⟩


set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

theorem free : IsPkFree graph 11 := by
  rintro ⟨f⟩
  have h := follow graph f 10 0 (by decide) (List.finRange 25) (fun j _ => by simp)
  have none (x : Fin 25) : extend graph 10 x (List.finRange 25)=false := by
    fin_cases x <;> decide
  rw [none] at h
  contradiction
end Op606LongWitness

theorem pk_free_eleven_hole_complete_three_step_gates_allow_incomplete_four_step_gate :
    ∃ (G : SimpleGraph (Fin 25)) (_ : G.Connected) (_ : IsPkFree G 11)
      (f : SimpleGraph.cycleGraph 11 ↪g G) (x y q : Fin 25) (p : Fin 11 → Fin 25),
      G.Adj x y ∧ (∀ i, x≠f i ∧ y≠f i ∧ ¬G.Adj x (f i) ∧ ¬G.Adj y (f i)) ∧
      (∀ z, z≠x → z≠y → (G.Adj x z ∨ G.Adj y z) → ∃ i, G.Adj z (f i)) ∧
      (∀ j, G.Adj (p j) x ∧ G.Adj (p j) y ∧ ∀ i, G.Adj (p j) (f i) ↔ i=j ∨ i=j+3) ∧
      G.Adj q x ∧ ¬G.Adj q y ∧ ¬G.Adj q (p 0) ∧ (∀ i, G.Adj q (f i) ↔ i=0 ∨ i=4) := by
  refine ⟨Op606LongWitness.graph,Op606LongWitness.connected,Op606LongWitness.free,
    Op606LongWitness.cycle,11,12,24,Op606LongWitness.gates,?_⟩
  set_option synthInstance.maxSize 4096 in decide
