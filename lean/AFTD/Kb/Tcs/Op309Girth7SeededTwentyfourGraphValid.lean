import AFTD.Prelude
import AFTD.Kb.Tcs.Op309Girth7SeededTwentyfourGraph
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.C

/-!
# op309_girth7_seeded_twentyfour_graph_valid

Topic: graphs   Node: aaa9498d70c5

Provenance: helper lemma. OP-309 girth-seven fixed-factor obstruction, experiment 40454.

The displayed graph is connected, cubic, and has girth at least seven.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 200000
set_option synthInstance.maxHeartbeats 800000
private instance : DecidableRel op309_girth7_seeded_twentyfour_graph.Adj := fun _ _ => by unfold op309_girth7_seeded_twentyfour_graph; infer_instance
private abbrev in1280_seed_graph := op309_girth7_seeded_twentyfour_graph
private theorem in1280_seed_degree : ∀ v, in1280_seed_graph.degree v = 3 := by decide
private theorem in1280_seed_connected : in1280_seed_graph.Connected := by
  have r : ∀ a b : Fin 24, in1280_seed_graph.Adj a b → in1280_seed_graph.Reachable a b := fun a b h => h.reachable
  have h0 : ∀ v, in1280_seed_graph.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (r 0 1 (by decide))
    · exact ((r 0 1 (by decide))).trans (r 1 2 (by decide))
    · exact (((r 0 1 (by decide))).trans (r 1 2 (by decide))).trans (r 2 3 (by decide))
    · exact ((((r 0 1 (by decide))).trans (r 1 2 (by decide))).trans (r 2 3 (by decide))).trans (r 3 4 (by decide))
    · exact (((((r 0 1 (by decide))).trans (r 1 2 (by decide))).trans (r 2 3 (by decide))).trans (r 3 4 (by decide))).trans (r 4 5 (by decide))
    · exact ((((((r 0 1 (by decide))).trans (r 1 2 (by decide))).trans (r 2 3 (by decide))).trans (r 3 4 (by decide))).trans (r 4 5 (by decide))).trans (r 5 6 (by decide))
    · exact (((((((r 0 1 (by decide))).trans (r 1 2 (by decide))).trans (r 2 3 (by decide))).trans (r 3 4 (by decide))).trans (r 4 5 (by decide))).trans (r 5 6 (by decide))).trans (r 6 7 (by decide))
    · exact ((((((((r 0 1 (by decide))).trans (r 1 2 (by decide))).trans (r 2 3 (by decide))).trans (r 3 4 (by decide))).trans (r 4 5 (by decide))).trans (r 5 6 (by decide))).trans (r 6 7 (by decide))).trans (r 7 8 (by decide))
    · exact (((((((((r 0 1 (by decide))).trans (r 1 2 (by decide))).trans (r 2 3 (by decide))).trans (r 3 4 (by decide))).trans (r 4 5 (by decide))).trans (r 5 6 (by decide))).trans (r 6 7 (by decide))).trans (r 7 8 (by decide))).trans (r 8 9 (by decide))
    · exact ((((((((((r 0 1 (by decide))).trans (r 1 2 (by decide))).trans (r 2 3 (by decide))).trans (r 3 4 (by decide))).trans (r 4 5 (by decide))).trans (r 5 6 (by decide))).trans (r 6 7 (by decide))).trans (r 7 8 (by decide))).trans (r 8 9 (by decide))).trans (r 9 10 (by decide))
    · exact (((((((((((r 0 1 (by decide))).trans (r 1 2 (by decide))).trans (r 2 3 (by decide))).trans (r 3 4 (by decide))).trans (r 4 5 (by decide))).trans (r 5 6 (by decide))).trans (r 6 7 (by decide))).trans (r 7 8 (by decide))).trans (r 8 9 (by decide))).trans (r 9 10 (by decide))).trans (r 10 11 (by decide))
    · exact ((((((((((((r 0 1 (by decide))).trans (r 1 2 (by decide))).trans (r 2 3 (by decide))).trans (r 3 4 (by decide))).trans (r 4 5 (by decide))).trans (r 5 6 (by decide))).trans (r 6 7 (by decide))).trans (r 7 8 (by decide))).trans (r 8 9 (by decide))).trans (r 9 10 (by decide))).trans (r 10 11 (by decide))).trans (r 11 12 (by decide))
    · exact (((((((((((r 0 23 (by decide))).trans (r 23 22 (by decide))).trans (r 22 21 (by decide))).trans (r 21 20 (by decide))).trans (r 20 19 (by decide))).trans (r 19 18 (by decide))).trans (r 18 17 (by decide))).trans (r 17 16 (by decide))).trans (r 16 15 (by decide))).trans (r 15 14 (by decide))).trans (r 14 13 (by decide))
    · exact ((((((((((r 0 23 (by decide))).trans (r 23 22 (by decide))).trans (r 22 21 (by decide))).trans (r 21 20 (by decide))).trans (r 20 19 (by decide))).trans (r 19 18 (by decide))).trans (r 18 17 (by decide))).trans (r 17 16 (by decide))).trans (r 16 15 (by decide))).trans (r 15 14 (by decide))
    · exact (((((((((r 0 23 (by decide))).trans (r 23 22 (by decide))).trans (r 22 21 (by decide))).trans (r 21 20 (by decide))).trans (r 20 19 (by decide))).trans (r 19 18 (by decide))).trans (r 18 17 (by decide))).trans (r 17 16 (by decide))).trans (r 16 15 (by decide))
    · exact ((((((((r 0 23 (by decide))).trans (r 23 22 (by decide))).trans (r 22 21 (by decide))).trans (r 21 20 (by decide))).trans (r 20 19 (by decide))).trans (r 19 18 (by decide))).trans (r 18 17 (by decide))).trans (r 17 16 (by decide))
    · exact (((((((r 0 23 (by decide))).trans (r 23 22 (by decide))).trans (r 22 21 (by decide))).trans (r 21 20 (by decide))).trans (r 20 19 (by decide))).trans (r 19 18 (by decide))).trans (r 18 17 (by decide))
    · exact ((((((r 0 23 (by decide))).trans (r 23 22 (by decide))).trans (r 22 21 (by decide))).trans (r 21 20 (by decide))).trans (r 20 19 (by decide))).trans (r 19 18 (by decide))
    · exact (((((r 0 23 (by decide))).trans (r 23 22 (by decide))).trans (r 22 21 (by decide))).trans (r 21 20 (by decide))).trans (r 20 19 (by decide))
    · exact ((((r 0 23 (by decide))).trans (r 23 22 (by decide))).trans (r 22 21 (by decide))).trans (r 21 20 (by decide))
    · exact (((r 0 23 (by decide))).trans (r 23 22 (by decide))).trans (r 22 21 (by decide))
    · exact ((r 0 23 (by decide))).trans (r 23 22 (by decide))
    · exact (r 0 23 (by decide))
  exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩
private theorem in1280_seed_nocycle3 : ∀ (a b : Fin 24), in1280_seed_graph.Adj a b → ∀ c : Fin 24, in1280_seed_graph.Adj b c → c ≠ a → in1280_seed_graph.Adj c a → False := by
  intro a
  fin_cases a <;> decide
private theorem in1280_seed_nocycle4 : ∀ (a b : Fin 24), in1280_seed_graph.Adj a b → ∀ c : Fin 24, in1280_seed_graph.Adj b c → c ≠ a → ∀ d : Fin 24, in1280_seed_graph.Adj c d → d ≠ b → a ≠ c → in1280_seed_graph.Adj d a → False := by
  intro a
  fin_cases a <;> decide
private theorem in1280_seed_nocycle5 : ∀ (a b : Fin 24), in1280_seed_graph.Adj a b → ∀ c : Fin 24, in1280_seed_graph.Adj b c → c ≠ a → ∀ d : Fin 24, in1280_seed_graph.Adj c d → d ≠ b → ∀ e : Fin 24, in1280_seed_graph.Adj d e → e ≠ c → a ≠ d → in1280_seed_graph.Adj e a → False := by
  intro a
  fin_cases a <;> decide
private theorem in1280_seed_nocycle6 : ∀ (a b : Fin 24), in1280_seed_graph.Adj a b → ∀ c : Fin 24, in1280_seed_graph.Adj b c → c ≠ a → ∀ d : Fin 24, in1280_seed_graph.Adj c d → d ≠ b → ∀ e : Fin 24, in1280_seed_graph.Adj d e → e ≠ c → ∀ f : Fin 24, in1280_seed_graph.Adj e f → f ≠ d → a ≠ e → in1280_seed_graph.Adj f a → False := by
  intro a
  fin_cases a <;> decide
private theorem in1280_seed_ncard : ∀ v, (in1280_seed_graph.neighborSet v).ncard = 3 := by
  intro v
  rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset,
    SimpleGraph.card_neighborFinset_eq_degree]
  exact in1280_seed_degree v

theorem op309_girth7_seeded_twentyfour_graph_valid [DecidableRel op309_girth7_seeded_twentyfour_graph.Adj] :
  op309_girth7_seeded_twentyfour_graph.Connected ∧ (∀ v, op309_girth7_seeded_twentyfour_graph.degree v = 3) ∧ (7 : ℕ∞) ≤ op309_girth7_seeded_twentyfour_graph.egirth := by
  refine ⟨in1280_seed_connected, ?_, ?_⟩
  · intro v
    have h := in1280_seed_ncard v
    rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset,
      SimpleGraph.card_neighborFinset_eq_degree] at h
    exact h
  ·
    rw [SimpleGraph.le_egirth]
    intro a w hw
    have hl := hw.three_le_length
    by_contra hb
    have hlt : w.length < 7 := by exact_mod_cast Nat.not_le.mp (by exact_mod_cast hb)
    have hne : ∀ i j, i < w.length → j < w.length → i ≠ j → w.getVert i ≠ w.getVert j := by
      intro i j hi hj hij he
      apply hij
      apply hw.getVert_injOn' _ _ he <;> simp only [Set.mem_setOf_eq] <;> omega
    have h3 : w.length = 3 → False := by
      intro hlen
      have e0 := w.adj_getVert_succ (i := 0) (by omega)
      have e1 := w.adj_getVert_succ (i := 1) (by omega)
      have elast : in1280_seed_graph.Adj (w.getVert 2) (w.getVert 0) := by
        have h := w.adj_getVert_succ (i := 2) (by omega)
        rw [show 2 + 1 = 3 from rfl, ← hlen, w.getVert_length] at h
        simpa only [w.getVert_zero] using h
      exact in1280_seed_nocycle3 (w.getVert 0) (w.getVert 1) e0 (w.getVert 2) e1 (hne 2 0 (by omega) (by omega) (by omega)) elast
    have h4 : w.length = 4 → False := by
      intro hlen
      have e0 := w.adj_getVert_succ (i := 0) (by omega)
      have e1 := w.adj_getVert_succ (i := 1) (by omega)
      have e2 := w.adj_getVert_succ (i := 2) (by omega)
      have elast : in1280_seed_graph.Adj (w.getVert 3) (w.getVert 0) := by
        have h := w.adj_getVert_succ (i := 3) (by omega)
        rw [show 3 + 1 = 4 from rfl, ← hlen, w.getVert_length] at h
        simpa only [w.getVert_zero] using h
      exact in1280_seed_nocycle4 (w.getVert 0) (w.getVert 1) e0 (w.getVert 2) e1 (hne 2 0 (by omega) (by omega) (by omega)) (w.getVert 3) e2 (hne 3 1 (by omega) (by omega) (by omega)) (hne 0 2 (by omega) (by omega) (by omega)) elast
    have h5 : w.length = 5 → False := by
      intro hlen
      have e0 := w.adj_getVert_succ (i := 0) (by omega)
      have e1 := w.adj_getVert_succ (i := 1) (by omega)
      have e2 := w.adj_getVert_succ (i := 2) (by omega)
      have e3 := w.adj_getVert_succ (i := 3) (by omega)
      have elast : in1280_seed_graph.Adj (w.getVert 4) (w.getVert 0) := by
        have h := w.adj_getVert_succ (i := 4) (by omega)
        rw [show 4 + 1 = 5 from rfl, ← hlen, w.getVert_length] at h
        simpa only [w.getVert_zero] using h
      exact in1280_seed_nocycle5 (w.getVert 0) (w.getVert 1) e0 (w.getVert 2) e1 (hne 2 0 (by omega) (by omega) (by omega)) (w.getVert 3) e2 (hne 3 1 (by omega) (by omega) (by omega)) (w.getVert 4) e3 (hne 4 2 (by omega) (by omega) (by omega)) (hne 0 3 (by omega) (by omega) (by omega)) elast
    have h6 : w.length = 6 → False := by
      intro hlen
      have e0 := w.adj_getVert_succ (i := 0) (by omega)
      have e1 := w.adj_getVert_succ (i := 1) (by omega)
      have e2 := w.adj_getVert_succ (i := 2) (by omega)
      have e3 := w.adj_getVert_succ (i := 3) (by omega)
      have e4 := w.adj_getVert_succ (i := 4) (by omega)
      have elast : in1280_seed_graph.Adj (w.getVert 5) (w.getVert 0) := by
        have h := w.adj_getVert_succ (i := 5) (by omega)
        rw [show 5 + 1 = 6 from rfl, ← hlen, w.getVert_length] at h
        simpa only [w.getVert_zero] using h
      exact in1280_seed_nocycle6 (w.getVert 0) (w.getVert 1) e0 (w.getVert 2) e1 (hne 2 0 (by omega) (by omega) (by omega)) (w.getVert 3) e2 (hne 3 1 (by omega) (by omega) (by omega)) (w.getVert 4) e3 (hne 4 2 (by omega) (by omega) (by omega)) (w.getVert 5) e4 (hne 5 3 (by omega) (by omega) (by omega)) (hne 0 4 (by omega) (by omega) (by omega)) elast
    have hh : w.length = 3 ∨ w.length = 4 ∨ w.length = 5 ∨ w.length = 6 := by omega
    rcases hh with hh | hh | hh | hh
    · exact h3 hh
    · exact h4 hh
    · exact h5 hh
    · exact h6 hh
