import AFTD.Prelude
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# pk_free_hole_edge_neighborhood_guard_obstruction

Topic: graphs   Node: e2886d2cab30

Provenance: helper lemma. OP-606 and arXiv:2610.36290. Experiment 44743. Obstruction to extending one-cop edge-neighborhood guarding to arbitrary shortest-hole lengths.

There is a connected nine-vertex graph with no induced six-vertex path, an induced six-cycle, and a robber vertex r outside the closed neighborhood of the cycle. For every ordered pair of consecutive cycle vertices u,v, r has a neighbor adjacent to u but outside the closed neighborhood of v. At this robber position, no choice of endpoint on any cycle edge covers all one-step threats to the closed neighborhoods of both endpoints.
-/

set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000

namespace Op606Guard


def mask : Fin 9 → ℕ := ![98,133,74,148,104,145,277,298,192]

def rel (x y : Fin 9) : Prop := (mask x).testBit y.val = true

instance : DecidableRel rel := fun x y => inferInstanceAs (Decidable ((mask x).testBit y.val = true))

def graph : SimpleGraph (Fin 9) where
  Adj := rel
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel rel)

def near (i : Fin 6) : Fin 9 := ⟨i.val,by omega⟩

def hole : SimpleGraph.cycleGraph 6 ↪g graph where
  toFun := near
  inj' := fun _ _ h => Fin.ext (congrArg (fun i : Fin 9 => i.val) h)
  map_rel_iff' := by decide

theorem connected : graph.Connected := by
  have cover : ∀ z : Fin 9, z = 8 ∨ graph.Adj 8 z ∨ ∃ u, graph.Adj 8 u ∧ graph.Adj u z := by decide
  have hr (z : Fin 9) : graph.Reachable 8 z := by
    rcases cover z with rfl|h|⟨u,hu,uz⟩
    · exact SimpleGraph.Reachable.rfl
    · exact h.reachable
    · exact hu.reachable.trans uz.reachable
  exact ⟨fun i j => (hr i).symm.trans (hr j)⟩

private theorem apply_all {P : Fin 9 → Bool} (h : (List.finRange 9).all P=true) (i : Fin 9) : P i=true := List.all_eq_true.mp h _ (by simp)

theorem no_path : IsPkFree graph 6 := by
  rintro ⟨f⟩
  have pair (i j : Fin 6) : graph.Adj (f i) (f j) ↔ (SimpleGraph.pathGraph 6).Adj i j := f.map_rel_iff

  have test : (List.finRange 9).all (fun a => (List.finRange 9).all (fun b => if graph.Adj a b then (List.finRange 9).all (fun c => if graph.Adj b c ∧ a ≠ c ∧ ¬graph.Adj a c then (List.finRange 9).all (fun d => if graph.Adj c d ∧ a ≠ d ∧ ¬graph.Adj a d ∧ b ≠ d ∧ ¬graph.Adj b d then (List.finRange 9).all (fun e => if graph.Adj d e ∧ a ≠ e ∧ ¬graph.Adj a e ∧ b ≠ e ∧ ¬graph.Adj b e ∧ c ≠ e ∧ ¬graph.Adj c e then (List.finRange 9).all (fun f => if graph.Adj e f ∧ a ≠ f ∧ ¬graph.Adj a f ∧ b ≠ f ∧ ¬graph.Adj b f ∧ c ≠ f ∧ ¬graph.Adj c f ∧ d ≠ f ∧ ¬graph.Adj d f then false else true) else true) else true) else true) else true))=true := by decide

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

end Op606Guard

theorem pk_free_hole_edge_neighborhood_guard_obstruction :
    ∃ G : SimpleGraph (Fin 9), G.Connected ∧ IsPkFree G 6 ∧
      ∃ (f : SimpleGraph.cycleGraph 6 ↪g G) (r : Fin 9),
        (∀ i, r ≠ f i ∧ ¬G.Adj r (f i)) ∧
        ∀ i j, (SimpleGraph.cycleGraph 6).Adj i j →
          ∃ z, G.Adj r z ∧ G.Adj z (f i) ∧ z ≠ f j ∧ ¬G.Adj z (f j) := by
  exact ⟨Op606Guard.graph,Op606Guard.connected,Op606Guard.no_path,Op606Guard.hole,8,by decide,by decide⟩
