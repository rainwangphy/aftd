import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixUniversalGateFarComponentMeetsEveryCycleSite
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberAntipodalExits
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossRequiresEveryAntipodalExit
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# pk_free_six_alternating_guarded_return_leaves_uncovered_reply

Topic: graphs   Node: c6d184dcdb1c

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1. Finite counterexample to a proposed immediate continuation of the six-cycle strategy.

There is a connected 19-vertex graph with no induced six-vertex path, the marked universal and alternating exits, and pure avoidance for every original exit. An uncovered neighbor of the alternating vertex can move again to a vertex outside the closed neighborhoods of the original robber and the first two pure guards when the cops return there.
-/

namespace Op606HarvestFinite

def noSixTest {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Bool :=
  (List.finRange n).all (fun a => (List.finRange n).all (fun b => if G.Adj a b then (List.finRange n).all (fun c => if G.Adj b c ∧ a ≠ c ∧ ¬G.Adj a c then (List.finRange n).all (fun d => if G.Adj c d ∧ a ≠ d ∧ ¬G.Adj a d ∧ b ≠ d ∧ ¬G.Adj b d then (List.finRange n).all (fun e => if G.Adj d e ∧ a ≠ e ∧ ¬G.Adj a e ∧ b ≠ e ∧ ¬G.Adj b e ∧ c ≠ e ∧ ¬G.Adj c e then (List.finRange n).all (fun f => if G.Adj e f ∧ a ≠ f ∧ ¬G.Adj a f ∧ b ≠ f ∧ ¬G.Adj b f ∧ c ≠ f ∧ ¬G.Adj c f ∧ d ≠ f ∧ ¬G.Adj d f then false else true) else true) else true) else true) else true))

private theorem apply_all {n : Nat} {P : Fin n → Bool} (h : (List.finRange n).all P=true) (i : Fin n) : P i=true :=
  List.all_eq_true.mp h _ (by simp)

theorem free {n : Nat} (graph : SimpleGraph (Fin n)) [DecidableRel graph.Adj]
    (test : noSixTest graph = true) : IsPkFree graph 6 := by
  rintro ⟨f⟩
  have pair (i j : Fin 6) : graph.Adj (f i) (f j) ↔ (SimpleGraph.pathGraph 6).Adj i j := f.map_rel_iff
  unfold noSixTest at test
  have h0 := apply_all test (f 0)

  have c1 : graph.Adj (f 0) (f 1) := ((pair 0 1).mpr (by rw [SimpleGraph.pathGraph_adj]; decide))

  have h1 := apply_all h0 (f 1)

  simp only [if_pos c1] at h1

  have c2 : graph.Adj (f 1) (f 2) ∧ (f 0) ≠ (f 2) ∧ ¬graph.Adj (f 0) (f 2) := ⟨((pair 1 2).mpr (by rw [SimpleGraph.pathGraph_adj]; decide)),
    (fun h => (by decide : (0 : Fin 6) ≠ 2) (f.injective h)),
    (fun h => (by rw [SimpleGraph.pathGraph_adj]; decide : ¬(SimpleGraph.pathGraph 6).Adj 0 2) ((pair 0 2).mp h))⟩

  have h2 := apply_all h1 (f 2)

  simp only [if_pos c2] at h2

  have c3 : graph.Adj (f 2) (f 3) ∧ (f 0) ≠ (f 3) ∧ ¬graph.Adj (f 0) (f 3) ∧ (f 1) ≠ (f 3) ∧ ¬graph.Adj (f 1) (f 3) := ⟨((pair 2 3).mpr (by rw [SimpleGraph.pathGraph_adj]; decide)),
    (fun h => (by decide : (0 : Fin 6) ≠ 3) (f.injective h)),
    (fun h => (by rw [SimpleGraph.pathGraph_adj]; decide : ¬(SimpleGraph.pathGraph 6).Adj 0 3) ((pair 0 3).mp h)),
    (fun h => (by decide : (1 : Fin 6) ≠ 3) (f.injective h)),
    (fun h => (by rw [SimpleGraph.pathGraph_adj]; decide : ¬(SimpleGraph.pathGraph 6).Adj 1 3) ((pair 1 3).mp h))⟩

  have h3 := apply_all h2 (f 3)

  simp only [if_pos c3] at h3

  have c4 : graph.Adj (f 3) (f 4) ∧ (f 0) ≠ (f 4) ∧ ¬graph.Adj (f 0) (f 4) ∧ (f 1) ≠ (f 4) ∧ ¬graph.Adj (f 1) (f 4) ∧ (f 2) ≠ (f 4) ∧ ¬graph.Adj (f 2) (f 4) := ⟨((pair 3 4).mpr (by rw [SimpleGraph.pathGraph_adj]; decide)),
    (fun h => (by decide : (0 : Fin 6) ≠ 4) (f.injective h)),
    (fun h => (by rw [SimpleGraph.pathGraph_adj]; decide : ¬(SimpleGraph.pathGraph 6).Adj 0 4) ((pair 0 4).mp h)),
    (fun h => (by decide : (1 : Fin 6) ≠ 4) (f.injective h)),
    (fun h => (by rw [SimpleGraph.pathGraph_adj]; decide : ¬(SimpleGraph.pathGraph 6).Adj 1 4) ((pair 1 4).mp h)),
    (fun h => (by decide : (2 : Fin 6) ≠ 4) (f.injective h)),
    (fun h => (by rw [SimpleGraph.pathGraph_adj]; decide : ¬(SimpleGraph.pathGraph 6).Adj 2 4) ((pair 2 4).mp h))⟩

  have h4 := apply_all h3 (f 4)

  simp only [if_pos c4] at h4

  have c5 : graph.Adj (f 4) (f 5) ∧ (f 0) ≠ (f 5) ∧ ¬graph.Adj (f 0) (f 5) ∧ (f 1) ≠ (f 5) ∧ ¬graph.Adj (f 1) (f 5) ∧ (f 2) ≠ (f 5) ∧ ¬graph.Adj (f 2) (f 5) ∧ (f 3) ≠ (f 5) ∧ ¬graph.Adj (f 3) (f 5) := ⟨((pair 4 5).mpr (by rw [SimpleGraph.pathGraph_adj]; decide)),
    (fun h => (by decide : (0 : Fin 6) ≠ 5) (f.injective h)),
    (fun h => (by rw [SimpleGraph.pathGraph_adj]; decide : ¬(SimpleGraph.pathGraph 6).Adj 0 5) ((pair 0 5).mp h)),
    (fun h => (by decide : (1 : Fin 6) ≠ 5) (f.injective h)),
    (fun h => (by rw [SimpleGraph.pathGraph_adj]; decide : ¬(SimpleGraph.pathGraph 6).Adj 1 5) ((pair 1 5).mp h)),
    (fun h => (by decide : (2 : Fin 6) ≠ 5) (f.injective h)),
    (fun h => (by rw [SimpleGraph.pathGraph_adj]; decide : ¬(SimpleGraph.pathGraph 6).Adj 2 5) ((pair 2 5).mp h)),
    (fun h => (by decide : (3 : Fin 6) ≠ 5) (f.injective h)),
    (fun h => (by rw [SimpleGraph.pathGraph_adj]; decide : ¬(SimpleGraph.pathGraph 6).Adj 3 5) ((pair 3 5).mp h))⟩

  have h5 := apply_all h4 (f 5)

  simp only [if_pos c5] at h5
  contradiction


end Op606HarvestFinite

namespace Op606HarvestReturn

def rows : Fin 19 → Nat := ![303522,75269,47114,205204,435752,210961,114560,73,73,131154,131154,262244,262244,278655,40960,213077,295018,296504,210961]
def relation (i j : Fin 19) : Prop := (rows i).testBit j.val=true
instance : DecidableRel relation := fun i j => inferInstanceAs (Decidable ((rows i).testBit j.val=true))
def graph : SimpleGraph (Fin 19) where
  Adj := relation
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel relation)

def cycle : SimpleGraph.cycleGraph 6 ↪g graph where
  toFun := fun i => ⟨i.val,by omega⟩
  inj' := fun _ _ e => Fin.ext (congrArg (fun x : Fin 19 => x.val) e)
  map_rel_iff' := by decide
theorem connected : graph.Connected := by
  have cover : ∀ z : Fin 19, z=6 ∨ graph.Adj 6 z ∨ (∃ u, graph.Adj 6 u ∧ graph.Adj u z) ∨ ∃ u v, graph.Adj 6 u ∧ graph.Adj u v ∧ graph.Adj v z := by decide
  have hr (z : Fin 19) : graph.Reachable 6 z := by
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

end Op606HarvestReturn

theorem pk_free_six_alternating_guarded_return_leaves_uncovered_reply :
    ∃ (G : SimpleGraph (Fin 19)) (_ : G.Connected) (_ : IsPkFree G 6)
      (f : SimpleGraph.cycleGraph 6 ↪g G) (r p0 p1 p2 y q a b w t : Fin 19),
      (∀ i, r≠f i ∧ ¬G.Adj r (f i)) ∧
      (∀ x, G.Adj r x → ∃ i, G.Adj x (f i)) ∧
      Op606Force.sign f p0 9 ∧ Op606Force.sign f p1 18 ∧ Op606Force.sign f p2 36 ∧
      Op606Force.sign f y 63 ∧ Op606Force.sign f q 0 ∧
      Op606Force.sign f a 21 ∧ Op606Force.sign f b 42 ∧
      G.Adj r p0 ∧ G.Adj r p1 ∧ G.Adj r p2 ∧ G.Adj r y ∧
      ¬G.Adj p0 p1 ∧ ¬G.Adj p0 p2 ∧ ¬G.Adj p1 p2 ∧
      ¬G.Adj y p0 ∧ ¬G.Adj y p1 ∧ ¬G.Adj y p2 ∧ G.Adj y q ∧
      G.Adj q a ∧ G.Adj a b ∧ ¬G.Adj y a ∧ ¬G.Adj y b ∧
      (∀ x, G.Adj r x → ∀ c : Fin 3, ∃ z, G.Adj r z ∧ z≠x ∧ ¬G.Adj x z ∧ Op606Pure.signature f c z) ∧
      G.Adj a w ∧ (∀ u∈([y,f 0,f 1,r] : List (Fin 19)), w≠u ∧ ¬G.Adj u w) ∧
      (∀ u∈([r,p0,p1] : List (Fin 19)), w≠u) ∧
      G.Adj w t ∧ (∀ u∈([r,p0,p1] : List (Fin 19)), t≠u ∧ ¬G.Adj u t) := by
  refine ⟨Op606HarvestReturn.graph,Op606HarvestReturn.connected,Op606HarvestReturn.free,
    Op606HarvestReturn.cycle,6,7,9,11,13,14,15,16,17,18,?_⟩
  simp only [Op606Force.sign,Op606Pure.signature]
  set_option synthInstance.maxSize 8192 in decide
