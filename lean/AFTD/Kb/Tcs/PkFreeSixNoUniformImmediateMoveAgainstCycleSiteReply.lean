import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixAlternatingGuardedReturnLeavesUncoveredReply
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossRequiresEveryAntipodalExit
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.G

/-!
# pk_free_six_no_uniform_immediate_move_against_cycle_site_reply

Topic: graphs   Node: 6e1074506242

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1. Finite counterexample to a proposed immediate continuation of the six-cycle strategy.

An eleven-vertex marked core has three connected twelve-vertex induced-path-free extensions. For every legal deployment within the core from the original robber and two pure guards against a robber at cycle site five, some extension permits a legal reply outside all three closed cop neighborhoods.
-/

namespace Op606HarvestMoves

def rows : Fin 11 → Nat := ![1186,1285,1546,1172,1320,1553,1920,73,82,100,127]
def relation (i j : Fin 11) : Prop := (rows i).testBit j.val=true
instance : DecidableRel relation := fun i j => inferInstanceAs (Decidable ((rows i).testBit j.val=true))
def graph : SimpleGraph (Fin 11) where
  Adj := relation
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
instance adjDecidable : DecidableRel graph.Adj := inferInstanceAs (DecidableRel relation)

def cycle : SimpleGraph.cycleGraph 6 ↪g graph where
  toFun := fun i => ⟨i.val,by omega⟩
  inj' := fun _ _ e => Fin.ext (congrArg (fun x : Fin 11 => x.val) e)
  map_rel_iff' := by decide
theorem connected : graph.Connected := by
  have cover : ∀ z : Fin 11, z=6 ∨ graph.Adj 6 z ∨ (∃ u, graph.Adj 6 u ∧ graph.Adj u z) ∨ ∃ u v, graph.Adj 6 u ∧ graph.Adj u v ∧ graph.Adj v z := by decide
  have hr (z : Fin 11) : graph.Reachable 6 z := by
    rcases cover z with rfl|h|⟨u,hu,uz⟩|⟨u,v,hu,uv,vz⟩
    · exact SimpleGraph.Reachable.rfl
    · exact h.reachable
    · exact hu.reachable.trans uz.reachable
    · exact (hu.reachable.trans uv.reachable).trans vz.reachable
  exact ⟨fun i j => (hr i).symm.trans (hr j)⟩

set_option synthInstance.maxSize 8192
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def inc (i : Fin 11) : Fin 12 := ⟨i.val,by omega⟩

namespace Extension0

def rows : Fin 12 → Nat := ![1186,1285,3594,1172,1320,3601,1920,2121,2130,100,127,420]
def relation (i j : Fin 12) : Prop := (rows i).testBit j.val=true
instance : DecidableRel relation := fun i j => inferInstanceAs (Decidable ((rows i).testBit j.val=true))
def graph : SimpleGraph (Fin 12) where
  Adj := relation
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
instance adjDecidable : DecidableRel graph.Adj := inferInstanceAs (DecidableRel relation)
theorem connected : graph.Connected := by
  have cover : ∀ z : Fin 12, z=6 ∨ graph.Adj 6 z ∨ (∃ u, graph.Adj 6 u ∧ graph.Adj u z) ∨ ∃ u v, graph.Adj 6 u ∧ graph.Adj u v ∧ graph.Adj v z := by decide
  have hr (z : Fin 12) : graph.Reachable 6 z := by
    rcases cover z with rfl|h|⟨u,hu,uz⟩|⟨u,v,hu,uv,vz⟩
    · exact SimpleGraph.Reachable.rfl
    · exact h.reachable
    · exact hu.reachable.trans uz.reachable
    · exact (hu.reachable.trans uv.reachable).trans vz.reachable
  exact ⟨fun i j => (hr i).symm.trans (hr j)⟩

theorem free : IsPkFree graph 6 := Op606HarvestFinite.free graph (by decide)
end Extension0

namespace Extension1

def rows : Fin 12 → Nat := ![1186,3333,3594,1172,3368,3601,1920,2121,82,100,127,182]
def relation (i j : Fin 12) : Prop := (rows i).testBit j.val=true
instance : DecidableRel relation := fun i j => inferInstanceAs (Decidable ((rows i).testBit j.val=true))
def graph : SimpleGraph (Fin 12) where
  Adj := relation
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
instance adjDecidable : DecidableRel graph.Adj := inferInstanceAs (DecidableRel relation)
theorem connected : graph.Connected := by
  have cover : ∀ z : Fin 12, z=6 ∨ graph.Adj 6 z ∨ (∃ u, graph.Adj 6 u ∧ graph.Adj u z) ∨ ∃ u v, graph.Adj 6 u ∧ graph.Adj u v ∧ graph.Adj v z := by decide
  have hr (z : Fin 12) : graph.Reachable 6 z := by
    rcases cover z with rfl|h|⟨u,hu,uz⟩|⟨u,v,hu,uv,vz⟩
    · exact SimpleGraph.Reachable.rfl
    · exact h.reachable
    · exact hu.reachable.trans uz.reachable
    · exact (hu.reachable.trans uv.reachable).trans vz.reachable
  exact ⟨fun i j => (hr i).symm.trans (hr j)⟩

theorem free : IsPkFree graph 6 := Op606HarvestFinite.free graph (by decide)
end Extension1

namespace Extension2

def rows : Fin 12 → Nat := ![3234,1285,3594,3220,1320,3601,1920,73,2130,100,127,301]
def relation (i j : Fin 12) : Prop := (rows i).testBit j.val=true
instance : DecidableRel relation := fun i j => inferInstanceAs (Decidable ((rows i).testBit j.val=true))
def graph : SimpleGraph (Fin 12) where
  Adj := relation
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
instance adjDecidable : DecidableRel graph.Adj := inferInstanceAs (DecidableRel relation)
theorem connected : graph.Connected := by
  have cover : ∀ z : Fin 12, z=6 ∨ graph.Adj 6 z ∨ (∃ u, graph.Adj 6 u ∧ graph.Adj u z) ∨ ∃ u v, graph.Adj 6 u ∧ graph.Adj u v ∧ graph.Adj v z := by decide
  have hr (z : Fin 12) : graph.Reachable 6 z := by
    rcases cover z with rfl|h|⟨u,hu,uz⟩|⟨u,v,hu,uv,vz⟩
    · exact SimpleGraph.Reachable.rfl
    · exact h.reachable
    · exact hu.reachable.trans uz.reachable
    · exact (hu.reachable.trans uv.reachable).trans vz.reachable
  exact ⟨fun i j => (hr i).symm.trans (hr j)⟩

theorem free : IsPkFree graph 6 := Op606HarvestFinite.free graph (by decide)
end Extension2

def graphs : Fin 3 → SimpleGraph (Fin 12) := ![Extension0.graph,Extension1.graph,Extension2.graph]
instance (t : Fin 3) : DecidableRel (graphs t).Adj := by
  exact Fin.cases Extension0.adjDecidable (Fin.cases Extension1.adjDecidable (Fin.cases Extension2.adjDecidable (fun i => Fin.elim0 i))) t

end Op606HarvestMoves

theorem pk_free_six_no_uniform_immediate_move_against_cycle_site_reply :
    ∃ (H : SimpleGraph (Fin 11)) (_ : H.Connected) (f : SimpleGraph.cycleGraph 6 ↪g H)
      (r p0 p1 p2 y : Fin 11) (F : Fin 3 → SimpleGraph (Fin 12)) (inc : Fin 11 → Fin 12),
      Function.Injective inc ∧ (∀ j, (F j).Connected ∧ IsPkFree (F j) 6) ∧
      (∀ j u v, (F j).Adj (inc u) (inc v) ↔ H.Adj u v) ∧
      (∀ i, r≠f i ∧ ¬H.Adj r (f i)) ∧ (∀ z, H.Adj r z → ∃ i, H.Adj z (f i)) ∧
      Op606Force.sign f p0 9 ∧ Op606Force.sign f p1 18 ∧ Op606Force.sign f p2 36 ∧ Op606Force.sign f y 63 ∧
      H.Adj r p0 ∧ H.Adj r p1 ∧ H.Adj r p2 ∧ H.Adj r y ∧ ¬H.Adj p0 p1 ∧ ¬H.Adj p0 p2 ∧
      ¬H.Adj p1 p2 ∧ ¬H.Adj y p0 ∧ ¬H.Adj y p1 ∧ ¬H.Adj y p2 ∧
      ∀ d : Fin 3 → Fin 11, (∀ i, (![r,p0,p1] i=d i ∨ H.Adj (![r,p0,p1] i) (d i))) →
        (∀ i, d i≠f 5) ∧ ∃ j z, (z=inc (f 5) ∨ (F j).Adj (inc (f 5)) z) ∧
          ∀ i, inc (d i)≠z ∧ ¬(F j).Adj (inc (d i)) z := by
  refine ⟨Op606HarvestMoves.graph,Op606HarvestMoves.connected,Op606HarvestMoves.cycle,6,7,8,9,10,
    Op606HarvestMoves.graphs,Op606HarvestMoves.inc,?_,?_,?_⟩
  · exact fun _ _ e => Fin.ext (congrArg (fun i : Fin 12 => i.val) e)
  · intro j
    fin_cases j
    · exact ⟨Op606HarvestMoves.Extension0.connected,Op606HarvestMoves.Extension0.free⟩
    · exact ⟨Op606HarvestMoves.Extension1.connected,Op606HarvestMoves.Extension1.free⟩
    · exact ⟨Op606HarvestMoves.Extension2.connected,Op606HarvestMoves.Extension2.free⟩
  · simp only [Op606Force.sign]
    refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
    intro d legal
    have check : ∀ a b c : Fin 11, (a=6 ∨ Op606HarvestMoves.graph.Adj 6 a) →
        (b=7 ∨ Op606HarvestMoves.graph.Adj 7 b) → (c=8 ∨ Op606HarvestMoves.graph.Adj 8 c) →
        (∀ i : Fin 3, (![a,b,c] i : Fin 11) ≠ 5) ∧ ∃ (j : Fin 3) (z : Fin 12),
          (z=5 ∨ (Op606HarvestMoves.graphs j).Adj 5 z) ∧
          ∀ i : Fin 3, Op606HarvestMoves.inc (![a,b,c] i) ≠ z ∧
            ¬(Op606HarvestMoves.graphs j).Adj (Op606HarvestMoves.inc (![a,b,c] i)) z := by decide
    have h := check (d 0) (d 1) (d 2) ((legal 0).imp Eq.symm id) ((legal 1).imp Eq.symm id) ((legal 2).imp Eq.symm id)
    have eq : ![d 0,d 1,d 2] = d := by funext i; fin_cases i <;> rfl
    rw [eq] at h
    exact h
