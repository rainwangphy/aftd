import AFTD.Prelude
import AFTD.Kb.Tcs.C

/-!
# op874_eight_vertex_square_suppression_always_loops

Topic: graphs   Node: 583325d12ac9

Provenance: helper lemma. Square-reduction obstruction for OP-874; experiment 43691.

The displayed eight-vertex graph is connected, simple, bridgeless and cubic, and contains a four-cycle. For every four-cycle whose four vertices have outside neighbors, one opposite pair of outside neighbors is equal. Thus the standard opposite-pair square suppression necessarily creates a loop, even if parallel edges are allowed.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 200000
set_option synthInstance.maxHeartbeats 800000
private def in1288_E : Finset (Sym2 (Fin 8)) :=
  {s(0,3),s(0,5),s(0,6),s(1,4),s(1,6),s(1,7),s(2,4),s(2,6),s(2,7),s(3,5),s(3,7),s(4,5)}
private def in1288_G : SimpleGraph (Fin 8) := SimpleGraph.fromEdgeSet (↑in1288_E : Set (Sym2 (Fin 8)))
private instance : DecidableRel in1288_G.Adj := fun _ _ => by unfold in1288_G; infer_instance
private theorem in1288_conn : in1288_G.Connected := by decide
private theorem in1288_deg (v : Fin 8) : in1288_G.degree v = 3 := by fin_cases v <;> decide
private theorem in1288_ncard (v : Fin 8) : (in1288_G.neighborSet v).ncard = 3 := by
  rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset, SimpleGraph.card_neighborFinset_eq_degree]
  exact in1288_deg v
private theorem in1288_avoid : ∀ u v : Fin 8, (in1288_G.deleteEdges {s(u,v)}).Reachable u v := by
  intro u
  fin_cases u <;> decide
private theorem in1288_nobridge : ∀ e : Sym2 (Fin 8), ¬ in1288_G.IsBridge e := by
  intro e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.isBridge_iff, not_not]
    exact in1288_avoid u v
private theorem in1288_squares : ∀ (a b : Fin 8), in1288_G.Adj a b →
    ∀ c, in1288_G.Adj b c → c ≠ a →
    ∀ d, in1288_G.Adj c d → d ≠ b → in1288_G.Adj d a →
    ∀ x, in1288_G.Adj a x → x ≠ a → x ≠ b → x ≠ c → x ≠ d →
    ∀ y, in1288_G.Adj b y → y ≠ a → y ≠ b → y ≠ c → y ≠ d →
    ∀ z, in1288_G.Adj c z → z ≠ a → z ≠ b → z ≠ c → z ≠ d →
    ∀ w, in1288_G.Adj d w → w ≠ a → w ≠ b → w ≠ c → w ≠ d →
    x = z ∨ y = w := by
  intro a
  fin_cases a <;> decide

theorem op874_eight_vertex_square_suppression_always_loops :
  let E : Finset (Sym2 (Fin 8)) :=
    {s(0,3),s(0,5),s(0,6),s(1,4),s(1,6),s(1,7),
     s(2,4),s(2,6),s(2,7),s(3,5),s(3,7),s(4,5)}
  let G : SimpleGraph (Fin 8) := SimpleGraph.fromEdgeSet (↑E : Set (Sym2 (Fin 8)))
  G.Connected ∧ G.IsRegularOfDegree 3 ∧ (∀ e : Sym2 (Fin 8), ¬ G.IsBridge e) ∧
  G.Adj 1 4 ∧ G.Adj 4 2 ∧ G.Adj 2 6 ∧ G.Adj 6 1 ∧
  (∀ c t : Fin 4 → Fin 8, Function.Injective c →
    (∀ i, G.Adj (c i) (c (i+1))) →
    (∀ i, G.Adj (c i) (t i) ∧ ∀ j, t i ≠ c j) →
    t 0 = t 2 ∨ t 1 = t 3) := by
  dsimp only
  change in1288_G.Connected ∧ in1288_G.IsRegularOfDegree 3 ∧
    (∀ e, ¬ in1288_G.IsBridge e) ∧
    in1288_G.Adj 1 4 ∧ in1288_G.Adj 4 2 ∧ in1288_G.Adj 2 6 ∧ in1288_G.Adj 6 1 ∧ _
  refine ⟨in1288_conn, ?_, in1288_nobridge, by decide, by decide, by decide, by decide, ?_⟩
  · intro v
    have h := in1288_ncard v
    rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset,
      SimpleGraph.card_neighborFinset_eq_degree] at h
    exact h
  · intro c t hinj hcycle ht
    have hadj (i : Fin 4) : in1288_G.Adj (c i) (c (i+1)) := hcycle i
    have hout (i j : Fin 4) : t i ≠ c j := (ht i).2 j
    apply in1288_squares (c 0) (c 1) (by simpa using hadj 0)
      (c 2) (by simpa using hadj 1) (by intro h; exact (by decide : (2 : Fin 4) ≠ 0) (hinj h))
      (c 3) (by simpa using hadj 2) (by intro h; exact (by decide : (3 : Fin 4) ≠ 1) (hinj h))
      (by simpa using hadj 3)
      (t 0) (ht 0).1 (hout 0 0) (hout 0 1) (hout 0 2) (hout 0 3)
      (t 1) (ht 1).1 (hout 1 0) (hout 1 1) (hout 1 2) (hout 1 3)
      (t 2) (ht 2).1 (hout 2 0) (hout 2 1) (hout 2 2) (hout 2 3)
      (t 3) (ht 3).1 (hout 3 0) (hout 3 1) (hout 3 2) (hout 3 3)
