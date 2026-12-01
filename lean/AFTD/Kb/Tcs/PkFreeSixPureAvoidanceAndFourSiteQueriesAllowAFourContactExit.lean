import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixAlternatingGuardedReturnLeavesUncoveredReply
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberAntipodalExits
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossRequiresEveryAntipodalExit
import AFTD.Kb.Tcs.CopWinFromGuardedRegionWithInducedPrefix
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.G

/-!
# pk_free_six_pure_avoidance_and_four_site_queries_allow_a_four_contact_exit

Topic: graphs   Node: 7843fd75c7d8

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1, experiments 46188 and 46766.

A 14-vertex connected graph without an induced six-vertex path has a singleton far robber and a four-contact exit. For every exit there is a distinct nonadjacent exit of each pure antipodal type and, for every four cycle sites, such an exit all of whose cycle contacts lie among them. The original block wins.
-/

namespace Op606StaticExit

def rows : Fin 14 → Nat := ![8610,9733,14346,404,9768,6161,16256,73,73,82,82,100,100,87]
def relation (i j : Fin 14) : Prop := (rows i).testBit j.val=true
instance : DecidableRel relation := fun i j => inferInstanceAs (Decidable ((rows i).testBit j.val=true))
def graph : SimpleGraph (Fin 14) where
  Adj := relation
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel relation)

def cycle : SimpleGraph.cycleGraph 6 ↪g graph where
  toFun := fun i => ⟨i.val,by omega⟩
  inj' := fun _ _ e => Fin.ext (congrArg (fun x : Fin 14 => x.val) e)
  map_rel_iff' := by decide
theorem connected : graph.Connected := by
  have cover : ∀ z : Fin 14, z=6 ∨ graph.Adj 6 z ∨ (∃ u, graph.Adj 6 u ∧ graph.Adj u z) ∨ ∃ u v, graph.Adj 6 u ∧ graph.Adj u v ∧ graph.Adj v z := by decide
  have hr (z : Fin 14) : graph.Reachable 6 z := by
    rcases cover z with rfl|h|⟨u,hu,uz⟩|⟨u,v,hu,uv,vz⟩
    · exact SimpleGraph.Reachable.rfl
    · exact h.reachable
    · exact hu.reachable.trans uz.reachable
    · exact (hu.reachable.trans uv.reachable).trans vz.reachable
  exact ⟨fun i j => (hr i).symm.trans (hr j)⟩

set_option synthInstance.maxSize 8192
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem free : IsPkFree graph 6 :=
  Op606HarvestFinite.free graph (by decide)


end Op606StaticExit

theorem pk_free_six_pure_avoidance_and_four_site_queries_allow_a_four_contact_exit :
    ∃ (G : SimpleGraph (Fin 14)) (_ : G.Connected) (_ : IsPkFree G 6)
      (f : SimpleGraph.cycleGraph 6 ↪g G) (r y : Fin 14),
      (∀ i, r≠f i ∧ ¬G.Adj r (f i)) ∧ (∀ x, G.Adj r x → ∃ i, G.Adj x (f i)) ∧
      G.Adj r y ∧ Op606Force.sign f y 23 ∧
      (∀ p, G.Adj r p → ∀ a : Fin 3, ∃ q, G.Adj r q ∧ p≠q ∧ ¬G.Adj p q ∧ Op606Pure.signature f a q) ∧
      (∀ p, G.Adj r p → ∀ S : Finset (Fin 6), S.card=4 → ∃ q, G.Adj r q ∧ p≠q ∧ ¬G.Adj p q ∧
        ∀ i, G.Adj q (f i) → i∈S) ∧ CopsCanWinFrom G 3 ![f 3,f 4,f 5] r := by
  let H := Op606StaticExit.graph
  let D : Fin 3 → Fin 14 := ![8,9,11]
  let E (t : Fin 14) : Fin 3 → Fin 14 :=
    if t=12 then ![0,1,6] else if t=13 then ![0,4,11] else ![0,4,6]
  have win : CopsCanWinFrom H 3 ![3,4,5] 6 := by
    apply CopsCanWinFrom.step _ _ D (by dsimp [D,H]; decide)
    intro t mv
    have table' : ∀ t : Fin 14, (t=6 ∨ H.Adj 6 t) →
        Op606Train.covered H D t ∨ ((∀ i, E t i=D i ∨ H.Adj (D i) (E t i)) ∧
        ∀ z, (z=t ∨ H.Adj t z) → Op606Train.covered H (E t) z) := by
      simp only [Op606Train.covered,H,D,E]
      decide
    rcases table' t mv with h|⟨leg,all⟩
    · exact Op606Rotation.covered_win h
    · exact CopsCanWinFrom.step _ _ (E t) leg (fun z hz => Op606Rotation.covered_win (all z hz))
  refine ⟨H,Op606StaticExit.connected,Op606StaticExit.free,Op606StaticExit.cycle,6,13,?_,?_,?_,?_,?_,?_,win⟩
  all_goals simp only [Op606Force.sign,Op606Pure.signature,H]
  all_goals set_option synthInstance.maxSize 4096 in decide
