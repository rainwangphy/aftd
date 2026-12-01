import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfThreeContactsWithAntipodes
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossRequiresEveryAntipodalExit
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberAntipodalExits
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# pk_free_six_hole_pure_avoidance_and_deployment_safety_do_not_force_independent_triple

Topic: graphs   Node: 7d9587fd8c6c

Provenance: helper lemma. Counterexample to an intermediate strengthening for OP-606, arXiv:2610.36290, Conjecture 1.1; experiments 46412–46416.

A connected sixteen-vertex graph without an induced six-vertex path has a singleton far robber and a mask-23 exit. Every exit has a nonadjacent pure exit of each type and every triple of pure guards has a safe reply, yet no independent triple of pure guards avoids the mask-23 exit.
-/

namespace IN1357DeploymentCounter

def mask : Fin 16 → Nat := ![33698,39941,57354,916,39976,24593,65408,22601,22601,42057,51794,9682,41426,6756,34276,22103]
def rel (x y : Fin 16) : Prop := (mask x).testBit y.val=true
instance : DecidableRel rel := fun x y => inferInstanceAs (Decidable ((mask x).testBit y.val=true))
def graph : SimpleGraph (Fin 16) where
  Adj := rel
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel rel)

def hole : SimpleGraph.cycleGraph 6 ↪g graph where
  toFun := fun i => ⟨i.val,by omega⟩
  inj' := fun _ _ h => Fin.ext (congrArg (fun i : Fin 16 => i.val) h)
  map_rel_iff' := by decide

theorem connected : graph.Connected := by
  have cover : ∀ z : Fin 16, z=6 ∨ graph.Adj 6 z ∨ ∃ u, graph.Adj 6 u ∧ graph.Adj u z := by decide
  have hr (z : Fin 16) : graph.Reachable 6 z := by
    rcases cover z with rfl|h|⟨u,hu,uz⟩
    · exact SimpleGraph.Reachable.rfl
    · exact h.reachable
    · exact hu.reachable.trans uz.reachable
  exact ⟨fun i j => (hr i).symm.trans (hr j)⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 12000000
private theorem apply_all {P : Fin 16 → Bool} (h : (List.finRange 16).all P=true) (i : Fin 16) : P i=true := List.all_eq_true.mp h _ (by simp)

theorem no_path : IsPkFree graph 6 := by
  rintro ⟨f⟩
  have pair (i j : Fin 6) : graph.Adj (f i) (f j) ↔ (SimpleGraph.pathGraph 6).Adj i j := f.map_rel_iff

  have test : (List.finRange 16).all (fun a => (List.finRange 16).all (fun b => if graph.Adj a b then (List.finRange 16).all (fun c => if graph.Adj b c ∧ a ≠ c ∧ ¬graph.Adj a c then (List.finRange 16).all (fun d => if graph.Adj c d ∧ a ≠ d ∧ ¬graph.Adj a d ∧ b ≠ d ∧ ¬graph.Adj b d then (List.finRange 16).all (fun e => if graph.Adj d e ∧ a ≠ e ∧ ¬graph.Adj a e ∧ b ≠ e ∧ ¬graph.Adj b e ∧ c ≠ e ∧ ¬graph.Adj c e then (List.finRange 16).all (fun f => if graph.Adj e f ∧ a ≠ f ∧ ¬graph.Adj a f ∧ b ≠ f ∧ ¬graph.Adj b f ∧ c ≠ f ∧ ¬graph.Adj c f ∧ d ≠ f ∧ ¬graph.Adj d f then false else true) else true) else true) else true) else true))=true := by decide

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


end IN1357DeploymentCounter

theorem pk_free_six_hole_pure_avoidance_and_deployment_safety_do_not_force_independent_triple :
    ∃ (G : SimpleGraph (Fin 16)) (_ : G.Connected) (_ : IsPkFree G 6)
      (f : SimpleGraph.cycleGraph 6 ↪g G) (r y : Fin 16),
      (∀ i, r≠f i ∧ ¬G.Adj r (f i)) ∧
      (∀ z, G.Adj r z → ∃ i, G.Adj z (f i)) ∧
      G.Adj r y ∧ Op606Force.sign f y 23 ∧
      (∀ z, G.Adj r z → ∀ a : Fin 3, ∃ q, q≠z ∧ ¬G.Adj z q ∧
        G.Adj r q ∧ Op606Pure.signature f a q) ∧
      (∀ p0 p1 p2, G.Adj r p0 → G.Adj r p1 → G.Adj r p2 →
        Op606Pure.signature f 0 p0 → Op606Pure.signature f 1 p1 → Op606Pure.signature f 2 p2 →
        ∃ z, G.Adj r z ∧ z≠p0 ∧ z≠p1 ∧ z≠p2 ∧
          ¬G.Adj z p0 ∧ ¬G.Adj z p1 ∧ ¬G.Adj z p2) ∧
      ¬∃ p0 p1 p2, G.Adj r p0 ∧ G.Adj r p1 ∧ G.Adj r p2 ∧
        Op606Pure.signature f 0 p0 ∧ Op606Pure.signature f 1 p1 ∧ Op606Pure.signature f 2 p2 ∧
        ¬G.Adj y p0 ∧ ¬G.Adj y p1 ∧ ¬G.Adj y p2 ∧
        ¬G.Adj p0 p1 ∧ ¬G.Adj p0 p2 ∧ ¬G.Adj p1 p2 := by
  refine ⟨IN1357DeploymentCounter.graph,IN1357DeploymentCounter.connected,IN1357DeploymentCounter.no_path,
    IN1357DeploymentCounter.hole,6,15,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp only [Op606Force.sign, Op606Pure.signature]
  all_goals decide
