import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfThreeContactsWithAntipodes
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossRequiresEveryAntipodalExit
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberAntipodalExits

/-!
# pk_free_six_hole_mask23_far_region_module_obstruction

Topic: graphs   Node: 2d1045c4011b

Provenance: helper lemma. Counterexample to an intermediate strengthening for OP-606, arXiv:2610.36290, Conjecture 1.1; experiments 46328, 46340.

A connected fourteen-vertex graph with no induced six-vertex path has the marked mask-23 guard configuration and two adjacent vertices far from a rotated six-cycle that an outside cycle-adjacent vertex distinguishes. Thus that far component need not be a module.
-/

namespace IN1357Counter

def mask : Fin 14 → Nat := ![1186,15621,9738,148,9512,14865,10112,14409,82,100,6231,13474,3234,2294]
def rel (x y : Fin 14) : Prop := (mask x).testBit y.val=true
instance : DecidableRel rel := fun x y => inferInstanceAs (Decidable ((mask x).testBit y.val=true))
def graph : SimpleGraph (Fin 14) where
  Adj := rel
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel rel)

def hole : SimpleGraph.cycleGraph 6 ↪g graph where
  toFun := fun i => ⟨i.val,by omega⟩
  inj' := fun _ _ h => Fin.ext (congrArg (fun i : Fin 14 => i.val) h)
  map_rel_iff' := by decide

def rotated : SimpleGraph.cycleGraph 6 ↪g graph where
  toFun := ![2,3,4,8,6,9]
  inj' := by decide
  map_rel_iff' := by decide

theorem connected : graph.Connected := by
  have cover : ∀ z : Fin 14, z=6 ∨ graph.Adj 6 z ∨ ∃ u, graph.Adj 6 u ∧ graph.Adj u z := by decide
  have hr (z : Fin 14) : graph.Reachable 6 z := by
    rcases cover z with rfl|h|⟨u,hu,uz⟩
    · exact SimpleGraph.Reachable.rfl
    · exact h.reachable
    · exact hu.reachable.trans uz.reachable
  exact ⟨fun i j => (hr i).symm.trans (hr j)⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
private theorem apply_all {P : Fin 14 → Bool} (h : (List.finRange 14).all P=true) (i : Fin 14) : P i=true := List.all_eq_true.mp h _ (by simp)

theorem no_path : IsPkFree graph 6 := by
  rintro ⟨f⟩
  have pair (i j : Fin 6) : graph.Adj (f i) (f j) ↔ (SimpleGraph.pathGraph 6).Adj i j := f.map_rel_iff

  have test : (List.finRange 14).all (fun a => (List.finRange 14).all (fun b => if graph.Adj a b then (List.finRange 14).all (fun c => if graph.Adj b c ∧ a ≠ c ∧ ¬graph.Adj a c then (List.finRange 14).all (fun d => if graph.Adj c d ∧ a ≠ d ∧ ¬graph.Adj a d ∧ b ≠ d ∧ ¬graph.Adj b d then (List.finRange 14).all (fun e => if graph.Adj d e ∧ a ≠ e ∧ ¬graph.Adj a e ∧ b ≠ e ∧ ¬graph.Adj b e ∧ c ≠ e ∧ ¬graph.Adj c e then (List.finRange 14).all (fun f => if graph.Adj e f ∧ a ≠ f ∧ ¬graph.Adj a f ∧ b ≠ f ∧ ¬graph.Adj b f ∧ c ≠ f ∧ ¬graph.Adj c f ∧ d ≠ f ∧ ¬graph.Adj d f then false else true) else true) else true) else true) else true))=true := by decide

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


end IN1357Counter

theorem pk_free_six_hole_mask23_far_region_module_obstruction :
    ∃ (G : SimpleGraph (Fin 14)) (_ : G.Connected) (_ : IsPkFree G 6)
      (f g : SimpleGraph.cycleGraph 6 ↪g G) (r p0 p1 p2 y x w q : Fin 14),
      (∀ i, r≠f i ∧ ¬G.Adj r (f i)) ∧
      (∀ z, G.Adj r z → ∃ i, G.Adj z (f i)) ∧
      Op606Force.sign f p0 9 ∧ Op606Force.sign f p1 18 ∧ Op606Force.sign f p2 36 ∧
      Op606Force.sign f y 23 ∧ G.Adj r p0 ∧ G.Adj r p1 ∧ G.Adj r p2 ∧ G.Adj r y ∧
      ¬G.Adj p0 p1 ∧ ¬G.Adj p0 p2 ∧ ¬G.Adj p1 p2 ∧
      ¬G.Adj y p0 ∧ ¬G.Adj y p1 ∧ ¬G.Adj y p2 ∧
      Op606Force.sign f x 34 ∧ G.Adj x p0 ∧ G.Adj x y ∧
      ¬G.Adj x r ∧ ¬G.Adj x p1 ∧ ¬G.Adj x p2 ∧
      g 0=f 2 ∧ g 1=f 3 ∧ g 2=f 4 ∧ g 3=p1 ∧ g 4=r ∧ g 5=p2 ∧
      (∀ i, x≠g i ∧ ¬G.Adj x (g i)) ∧ (∀ i, w≠g i ∧ ¬G.Adj w (g i)) ∧
      G.Adj x w ∧ G.Adj q x ∧ ¬G.Adj q w ∧ (∃ i, G.Adj q (g i)) := by
  refine ⟨IN1357Counter.graph,IN1357Counter.connected,IN1357Counter.no_path,
    IN1357Counter.hole,IN1357Counter.rotated,6,7,8,9,10,11,12,13,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp only [Op606Force.sign, Op606Pure.signature]
  all_goals decide
