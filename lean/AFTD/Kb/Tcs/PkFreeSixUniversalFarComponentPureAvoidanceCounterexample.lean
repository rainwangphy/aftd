import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfThreeContactsWithAntipodes
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossRequiresEveryAntipodalExit
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# pk_free_six_universal_far_component_pure_avoidance_counterexample

Topic: graphs   Node: f9b5856e8f18

Provenance: helper lemma. A finite obstruction to the universal-gate guarded-region shortcut for OP-606.

A 17-vertex path-free graph has the marked universal-gate configuration and every robber neighbor has an avoiding pure gate of each type, yet a connected far component meets all six cycle sites. The original three-cop position wins, so this does not refute the loss-based conjecture.
-/

namespace IN1367FarClosure

def mask : Fin 17 → Nat := ![41378,75269,47114,74132,42536,79889,114560,73,73,82,82,100,100,16511,40960,82005,32874]
def rel (x y : Fin 17) : Prop := (mask x).testBit y.val=true
instance : DecidableRel rel := fun x y => inferInstanceAs (Decidable ((mask x).testBit y.val=true))
def graph : SimpleGraph (Fin 17) where
  Adj := rel
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel rel)

def hole : SimpleGraph.cycleGraph 6 ↪g graph where
  toFun := fun i => ⟨i.val,by omega⟩
  inj' := fun _ _ h => Fin.ext (congrArg (fun i : Fin 17 => i.val) h)
  map_rel_iff' := by decide

theorem connected : graph.Connected := by
  have cover : ∀ z : Fin 17, z=6 ∨ graph.Adj 6 z ∨ (∃ u, graph.Adj 6 u ∧ graph.Adj u z) ∨ ∃ u v, graph.Adj 6 u ∧ graph.Adj u v ∧ graph.Adj v z := by decide
  have hr (z : Fin 17) : graph.Reachable 6 z := by
    rcases cover z with rfl|h|⟨u,hu,uz⟩|⟨u,v,hu,uv,vz⟩
    · exact SimpleGraph.Reachable.rfl
    · exact h.reachable
    · exact hu.reachable.trans uz.reachable
    · exact (hu.reachable.trans uv.reachable).trans vz.reachable
  exact ⟨fun i j => (hr i).symm.trans (hr j)⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
private theorem apply_all {P : Fin 17 → Bool} (h : (List.finRange 17).all P=true) (i : Fin 17) : P i=true := List.all_eq_true.mp h _ (by simp)

theorem no_path : IsPkFree graph 6 := by
  rintro ⟨f⟩
  have pair (i j : Fin 6) : graph.Adj (f i) (f j) ↔ (SimpleGraph.pathGraph 6).Adj i j := f.map_rel_iff

  have test : (List.finRange 17).all (fun a => (List.finRange 17).all (fun b => if graph.Adj a b then (List.finRange 17).all (fun c => if graph.Adj b c ∧ a ≠ c ∧ ¬graph.Adj a c then (List.finRange 17).all (fun d => if graph.Adj c d ∧ a ≠ d ∧ ¬graph.Adj a d ∧ b ≠ d ∧ ¬graph.Adj b d then (List.finRange 17).all (fun e => if graph.Adj d e ∧ a ≠ e ∧ ¬graph.Adj a e ∧ b ≠ e ∧ ¬graph.Adj b e ∧ c ≠ e ∧ ¬graph.Adj c e then (List.finRange 17).all (fun f => if graph.Adj e f ∧ a ≠ f ∧ ¬graph.Adj a f ∧ b ≠ f ∧ ¬graph.Adj b f ∧ c ≠ f ∧ ¬graph.Adj c f ∧ d ≠ f ∧ ¬graph.Adj d f then false else true) else true) else true) else true) else true))=true := by decide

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


end IN1367FarClosure

theorem pk_free_six_universal_far_component_pure_avoidance_counterexample :
    ∃ (G : SimpleGraph (Fin 17)) (_ : G.Connected) (_ : IsPkFree G 6)
      (f : SimpleGraph.cycleGraph 6 ↪g G) (r p0 p1 p2 y q a b : Fin 17),
      (∀ i, r≠f i ∧ ¬G.Adj r (f i)) ∧
      (∀ v, G.Adj r v → ∃ i, G.Adj v (f i)) ∧
      (∀ x, G.Adj r x → (∃ p, p≠x ∧ G.Adj r p ∧ Op606Force.sign f p 9 ∧ ¬G.Adj x p) ∧ (∃ p, p≠x ∧ G.Adj r p ∧ Op606Force.sign f p 18 ∧ ¬G.Adj x p) ∧ (∃ p, p≠x ∧ G.Adj r p ∧ Op606Force.sign f p 36 ∧ ¬G.Adj x p)) ∧
      Op606Force.sign f p0 9 ∧
      Op606Force.sign f p1 18 ∧
      Op606Force.sign f p2 36 ∧
      Op606Force.sign f y 63 ∧
      Op606Force.sign f q 0 ∧
      Op606Force.sign f a 21 ∧
      Op606Force.sign f b 42 ∧
      G.Adj r p0 ∧
      G.Adj r p1 ∧
      G.Adj r p2 ∧
      G.Adj r y ∧
      ¬G.Adj p0 p1 ∧
      ¬G.Adj p0 p2 ∧
      ¬G.Adj p1 p2 ∧
      ¬G.Adj y p0 ∧
      ¬G.Adj y p1 ∧
      ¬G.Adj y p2 ∧
      ¬G.Adj q r ∧
      ¬G.Adj q p0 ∧
      ¬G.Adj q p1 ∧
      ¬G.Adj q p2 ∧
      G.Adj y q ∧
      G.Adj q a ∧
      G.Adj a b ∧
      ¬G.Adj y a ∧
      ¬G.Adj y b ∧
      a≠b ∧
      a≠y ∧
      b≠y ∧
      (∀ v, v≠y → ¬G.Adj y v → (G.Adj a v ∨ G.Adj b v) → v=a ∨ v=b) ∧
      CopsCanWinFrom G 3 ![f 3,f 4,f 5] r := by
  have finish : ∀ v : Fin 17, (v=9 ∨ v=10) →
      CopsCanWinFrom IN1367FarClosure.graph 3 ![2,3,11] v := by
    intro v hv
    apply CopsCanWinFrom.step _ _ ![1,3,6]
    · intro i
      fin_cases i <;> first | exact .inl rfl | exact .inr (by decide)
    · intro w hw
      apply Op606Rotation.covered_win
      have cover : ∀ v w : Fin 17, (v=9 ∨ v=10) →
          (w=v ∨ IN1367FarClosure.graph.Adj v w) →
          ∃ i : Fin 3, (![1,3,6] : Fin 3 → Fin 17) i=w ∨
            IN1367FarClosure.graph.Adj ((![1,3,6] : Fin 3 → Fin 17) i) w := by decide
      exact cover v w hv hw
  have hwin : CopsCanWinFrom IN1367FarClosure.graph 3 ![3,4,5] 6 := by
    apply CopsCanWinFrom.step _ _ ![2,3,11]
    · intro i
      fin_cases i <;> exact .inr (by decide)
    · intro v hv
      have cover : ∀ v : Fin 17, (v=6 ∨ IN1367FarClosure.graph.Adj 6 v) →
          (∃ i : Fin 3, (![2,3,11] : Fin 3 → Fin 17) i=v ∨
            IN1367FarClosure.graph.Adj ((![2,3,11] : Fin 3 → Fin 17) i) v) ∨ v=9 ∨ v=10 := by decide
      rcases cover v hv with h | h
      · exact Op606Rotation.covered_win h
      · exact finish v h
  refine ⟨IN1367FarClosure.graph,IN1367FarClosure.connected,
    IN1367FarClosure.no_path,IN1367FarClosure.hole,6,7,9,11,13,14,15,16,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp only [Op606Force.sign]
  all_goals try decide
  all_goals exact hwin
