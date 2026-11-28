import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.C

/-!
# op874_ten_vertex_square_suppression_always_bridged

Topic: graphs   Node: 019c87e8567b

Provenance: helper lemma. Square-reduction obstruction for OP-874; experiments 43691 and 43698.

The displayed connected simple bridgeless cubic ten-vertex graph has exactly one four-cycle, with vertices 2,8,3,9 in cyclic order. Suppressing it on opposite ports is loopless: it adds a second copy of each of edges 5--6 and 0--4. The underlying simple graph of the result is H, in which the unique edge 1--7 is a bridge. Thus allowing parallel edges still need not preserve bridgelessness.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 200000
set_option synthInstance.maxHeartbeats 800000
private def in1288b_E : Finset (Sym2 (Fin 10)) :=
  {s(0,4),s(0,7),s(0,8),s(1,5),s(1,6),s(1,7),s(2,5),s(2,8),s(2,9),s(3,6),s(3,8),s(3,9),s(4,7),s(4,9),s(5,6)}
private def in1288b_R : Finset (Sym2 (Fin 10)) :=
  {s(0,4),s(0,7),s(1,5),s(1,6),s(1,7),s(4,7),s(5,6)}
private def in1288b_G : SimpleGraph (Fin 10) := SimpleGraph.fromEdgeSet (↑in1288b_E : Set (Sym2 (Fin 10)))
private def in1288b_H : SimpleGraph (Fin 10) := SimpleGraph.fromEdgeSet (↑in1288b_R : Set (Sym2 (Fin 10)))
private instance : DecidableRel in1288b_G.Adj := fun _ _ => by unfold in1288b_G; infer_instance
private instance : DecidableRel in1288b_H.Adj := fun _ _ => by unfold in1288b_H; infer_instance
private def in1288b_C : SimpleGraph (Fin 10) := SimpleGraph.fromEdgeSet
  (↑({s(0,8),s(8,2),s(2,9),s(9,3),s(3,6),s(6,5),s(5,1),s(1,7),s(7,4),s(4,0)} : Finset (Sym2 (Fin 10))) : Set (Sym2 (Fin 10)))
private instance : DecidableRel in1288b_C.Adj := fun _ _ => by unfold in1288b_C; infer_instance
private theorem in1288b_C_le : in1288b_C ≤ in1288b_G := by
  intro u v h
  revert h
  fin_cases u <;> fin_cases v <;> decide
private theorem in1288b_C_conn : in1288b_C.Connected := by
  have r : ∀ a b : Fin 10, in1288b_C.Adj a b → in1288b_C.Reachable a b := fun a b h => h.reachable
  have h0 : ∀ v, in1288b_C.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (((r 0 4 (by decide))).trans (r 4 7 (by decide))).trans (r 7 1 (by decide))
    · exact ((r 0 8 (by decide))).trans (r 8 2 (by decide))
    · exact ((((r 0 8 (by decide))).trans (r 8 2 (by decide))).trans (r 2 9 (by decide))).trans (r 9 3 (by decide))
    · exact (r 0 4 (by decide))
    · exact ((((r 0 4 (by decide))).trans (r 4 7 (by decide))).trans (r 7 1 (by decide))).trans (r 1 5 (by decide))
    · exact (((((r 0 8 (by decide))).trans (r 8 2 (by decide))).trans (r 2 9 (by decide))).trans (r 9 3 (by decide))).trans (r 3 6 (by decide))
    · exact ((r 0 4 (by decide))).trans (r 4 7 (by decide))
    · exact (r 0 8 (by decide))
    · exact (((r 0 8 (by decide))).trans (r 8 2 (by decide))).trans (r 2 9 (by decide))
  exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩
private theorem in1288b_C_cycles : in1288b_C.IsCycles := by
  intro v _
  rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset,
    SimpleGraph.card_neighborFinset_eq_degree]
  fin_cases v <;> decide
private theorem in1288b_conn : in1288b_G.Connected := in1288b_C_conn.mono in1288b_C_le
private theorem in1288b_deg (v : Fin 10) : in1288b_G.degree v = 3 := by fin_cases v <;> decide
private theorem in1288b_ncard (v : Fin 10) : (in1288b_G.neighborSet v).ncard = 3 := by
  rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset, SimpleGraph.card_neighborFinset_eq_degree]
  exact in1288b_deg v
private theorem in1288b_nobridge (e : Sym2 (Fin 10)) : ¬ in1288b_G.IsBridge e := by
  obtain ⟨v, w⟩ := e
  rw [SimpleGraph.isBridge_iff]
  intro h
  by_cases he : s(v,w) ∈ in1288b_C.edgeSet
  · have hadj : in1288b_C.Adj v w := by simpa only [SimpleGraph.mem_edgeSet] using he
    have hr : (in1288b_C.deleteEdges {s(v,w)}).Reachable v w :=
      in1288b_C_cycles.reachable_deleteEdges hadj
    exact h (SimpleGraph.Reachable.mono (SimpleGraph.deleteEdges_mono in1288b_C_le) hr)
  · have hle : in1288b_C ≤ in1288b_G.deleteEdges {s(v,w)} := by
      intro a b hab
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨in1288b_C_le hab, ?_⟩
      intro hm
      rw [Set.mem_singleton_iff] at hm
      exact he (hm ▸ (SimpleGraph.mem_edgeSet (G := in1288b_C)).mpr hab)
    exact h (in1288b_C_conn.preconnected.mono hle v w)
private theorem in1288b_bridge : in1288b_H.IsBridge s(1,7) := by
  rw [SimpleGraph.isBridge_iff]
  decide
private theorem in1288b_squares : ∀ (a b : Fin 10), in1288b_G.Adj a b →
    ∀ c, in1288b_G.Adj b c → c ≠ a →
    ∀ d, in1288b_G.Adj c d → d ≠ b → in1288b_G.Adj d a →
    ∀ v, (v = a ∨ v = b ∨ v = c ∨ v = d) ↔ (v = 2 ∨ v = 3 ∨ v = 8 ∨ v = 9) := by
  intro a
  fin_cases a <;> decide

theorem op874_ten_vertex_square_suppression_always_bridged :
  let E : Finset (Sym2 (Fin 10)) :=
    {s(0,4),s(0,7),s(0,8),s(1,5),s(1,6),s(1,7),
     s(2,5),s(2,8),s(2,9),s(3,6),s(3,8),s(3,9),s(4,7),s(4,9),s(5,6)}
  let G : SimpleGraph (Fin 10) := SimpleGraph.fromEdgeSet (↑E : Set (Sym2 (Fin 10)))
  let R : Finset (Sym2 (Fin 10)) :=
    {s(0,4),s(0,7),s(1,5),s(1,6),s(1,7),s(4,7),s(5,6)}
  let H : SimpleGraph (Fin 10) := SimpleGraph.fromEdgeSet (↑R : Set (Sym2 (Fin 10)))
  G.Connected ∧ G.IsRegularOfDegree 3 ∧ (∀ e : Sym2 (Fin 10), ¬ G.IsBridge e) ∧
  G.Adj 2 8 ∧ G.Adj 8 3 ∧ G.Adj 3 9 ∧ G.Adj 9 2 ∧
  (∀ c : Fin 4 → Fin 10, Function.Injective c →
    (∀ i, G.Adj (c i) (c (i+1))) →
    ∀ v, (∃ i, c i = v) ↔ (v = 2 ∨ v = 3 ∨ v = 8 ∨ v = 9)) ∧
  H.IsBridge s(1,7) := by
  dsimp only
  change in1288b_G.Connected ∧ in1288b_G.IsRegularOfDegree 3 ∧
    (∀ e, ¬ in1288b_G.IsBridge e) ∧
    in1288b_G.Adj 2 8 ∧ in1288b_G.Adj 8 3 ∧ in1288b_G.Adj 3 9 ∧ in1288b_G.Adj 9 2 ∧ _ ∧ in1288b_H.IsBridge s(1,7)
  refine ⟨in1288b_conn, ?_, in1288b_nobridge, by decide, by decide, by decide, by decide, ?_, in1288b_bridge⟩
  · intro v
    have h := in1288b_ncard v
    rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset,
      SimpleGraph.card_neighborFinset_eq_degree] at h
    exact h
  · intro c hinj hcycle v
    have hadj (i : Fin 4) : in1288b_G.Adj (c i) (c (i+1)) := hcycle i
    have hs := in1288b_squares (c 0) (c 1) (by simpa using hadj 0)
      (c 2) (by simpa using hadj 1) (by intro h; exact (by decide : (2 : Fin 4) ≠ 0) (hinj h))
      (c 3) (by simpa using hadj 2) (by intro h; exact (by decide : (3 : Fin 4) ≠ 1) (hinj h))
      (by simpa using hadj 3) v
    constructor
    · rintro ⟨i,hi⟩
      apply hs.mp
      fin_cases i <;> simp_all
    · intro hv
      rcases hs.mpr hv with h | h | h | h
      · exact ⟨0,h.symm⟩
      · exact ⟨1,h.symm⟩
      · exact ⟨2,h.symm⟩
      · exact ⟨3,h.symm⟩
