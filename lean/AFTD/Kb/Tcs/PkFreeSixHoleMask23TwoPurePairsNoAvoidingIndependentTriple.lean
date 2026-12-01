import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfThreeContactsWithAntipodes
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberAntipodalExits
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossRequiresEveryAntipodalExit
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# pk_free_six_hole_mask23_two_pure_pairs_no_avoiding_independent_triple

Topic: graphs   Node: 6aac36b369d3

Provenance: helper lemma. Counterexample to an intermediate strengthening for OP-606, arXiv:2610.36290, Conjecture 1.1; experiments 46375.

A connected fourteen-vertex graph with no induced six-vertex path has a singleton far vertex, two nonadjacent exits of each pure antipodal type, and a mask-23 exit avoiding one representative of each type, yet no independent representative triple avoiding it.
-/

namespace IN1357ChoiceCounter

def mask : Fin 14 → Nat := ![8610,9733,14346,404,9768,6161,16256,5705,10313,2258,2258,1892,8420,4439]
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


end IN1357ChoiceCounter

def IN1357ChoiceCounter.exits (a : Fin 3) (b : Bool) : Fin 14 :=
  if b then (![8,10,12] : Fin 3 → Fin 14) a else (![7,9,11] : Fin 3 → Fin 14) a

theorem pk_free_six_hole_mask23_two_pure_pairs_no_avoiding_independent_triple :
    ∃ (G : SimpleGraph (Fin 14)) (_ : G.Connected) (_ : IsPkFree G 6)
      (f : SimpleGraph.cycleGraph 6 ↪g G) (r y : Fin 14) (p : Fin 3 → Bool → Fin 14),
      (∀ i, r≠f i ∧ ¬G.Adj r (f i)) ∧
      (∀ z, G.Adj r z → ∃ i, G.Adj z (f i)) ∧
      G.Adj r y ∧ Op606Force.sign f y 23 ∧
      (∀ a b, G.Adj r (p a b) ∧ Op606Pure.signature f a (p a b)) ∧
      (∀ a, p a false ≠ p a true ∧ ¬G.Adj (p a false) (p a true)) ∧
      (∀ a, ∃ b, ¬G.Adj y (p a b)) ∧
      ¬∃ b0 b1 b2, ¬G.Adj y (p 0 b0) ∧ ¬G.Adj y (p 1 b1) ∧ ¬G.Adj y (p 2 b2) ∧
        ¬G.Adj (p 0 b0) (p 1 b1) ∧ ¬G.Adj (p 0 b0) (p 2 b2) ∧ ¬G.Adj (p 1 b1) (p 2 b2) := by
  refine ⟨IN1357ChoiceCounter.graph,IN1357ChoiceCounter.connected,IN1357ChoiceCounter.no_path,
    IN1357ChoiceCounter.hole,6,13,IN1357ChoiceCounter.exits,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp only [Op606Force.sign, Op606Pure.signature]
  all_goals decide
