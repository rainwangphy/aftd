import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlow
import AFTD.Kb.Tcs.BidirectedMultigraphEdgeCut

/-!
# four_edge_connected_balanced_mod_six_flow_without_congruent_six_flow_lift

Topic: graphs   Node: 72e9dc020d36

Provenance: original. Related work: Second question of OP-3190 (is edge-connectivity five the exact threshold for congruent six-flow lifting?). arXiv:2612.06685 (Every flow-admissible signed graph has a nowhere-zero 8-flow), Appendix A, lifts every balanced nowhere-zero Z6-flow of a 3-edge-connected signed graph congruently with values up to 7; this shows that with values up to 5 even 4-edge-connectivity is not enough.

A bidirected (signed) multigraph with loops and parallel edges allowed is given by a vertex type V, an edge type E, maps src tgt : E → V naming the two ends of each edge (a loop has src e = tgt e) and Boolean maps srcOut tgtOut : E → Bool, true when that end is directed away from its vertex; an edge e is negative exactly when srcOut e = tgtOut e and positive otherwise. There is such a multigraph on vertex type Fin 7 and edge type Fin 6 × Fin 5 (a hub joined to each of six leaves by four parallel positive edges, with one negative loop at each leaf), together with f : Fin 6 × Fin 5 → ℤ, such that: (1) it is 4-edge-connected: every nonempty S : Finset (Fin 7) with S ≠ Finset.univ has (bidirected_multigraph_edge_cut src tgt S).card ≥ 4; (2) 1 ≤ f e ≤ 5 for every edge e; (3) f is a Z/6Z-flow: 6 divides bidirected_multigraph_net_flow src tgt srcOut tgtOut f v for every vertex v; (4) f is balanced: the number of negative edges e (srcOut e = tgtOut e) with f e odd is even; and (5) there is no φ : Fin 6 × Fin 5 → ℤ with bidirected_multigraph_net_flow src tgt srcOut tgtOut φ v = 0 for every v and, for every e, 1 ≤ |φ e| ≤ 5 and 6 ∣ φ e − f e.
-/

theorem in1728_leaf (a b c d e : ℤ)
    (ha : -5 ≤ a ∧ a ≤ 5 ∧ (6:ℤ) ∣ a - 5) (hb : -5 ≤ b ∧ b ≤ 5 ∧ (6:ℤ) ∣ b - 5)
    (hc : -5 ≤ c ∧ c ≤ 5 ∧ (6:ℤ) ∣ c - 5) (hd : -5 ≤ d ∧ d ≤ 5 ∧ (6:ℤ) ∣ d - 5)
    (he : -5 ≤ e ∧ e ≤ 5 ∧ (6:ℤ) ∣ e - 5) (h : a + a + (b + c + d + e) = 0) :
    b + c + d + e = 2 := by omega

theorem four_edge_connected_balanced_mod_six_flow_without_congruent_six_flow_lift :
    ∃ (src tgt : Fin 6 × Fin 5 → Fin 7) (srcOut tgtOut : Fin 6 × Fin 5 → Bool)
      (f : Fin 6 × Fin 5 → ℤ),
      (∀ S : Finset (Fin 7), S.Nonempty → S ≠ Finset.univ →
        4 ≤ (bidirected_multigraph_edge_cut src tgt S).card) ∧
      (∀ e, 1 ≤ f e ∧ f e ≤ 5) ∧
      (∀ v, (6 : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v) ∧
      Even (Finset.univ.filter fun e => srcOut e = tgtOut e ∧ Odd (f e)).card ∧
      ¬ ∃ φ : Fin 6 × Fin 5 → ℤ,
        (∀ v, bidirected_multigraph_net_flow src tgt srcOut tgtOut φ v = 0) ∧
        ∀ e, 1 ≤ |φ e| ∧ |φ e| ≤ 5 ∧ (6 : ℤ) ∣ φ e - f e := by
  refine ⟨fun p => p.1.succ, fun p => if p.2 = 0 then p.1.succ else 0, fun _ => true,
    fun p => decide (p.2 = 0), fun _ => 5, ?_, ?_, ?_, ?_, ?_⟩
  · unfold bidirected_multigraph_edge_cut; decide +kernel
  · intro e; norm_num
  · unfold bidirected_multigraph_net_flow; decide +kernel
  · decide +kernel
  · rintro ⟨φ, hflow, hφ⟩
    have hb : ∀ e, -5 ≤ φ e ∧ φ e ≤ 5 ∧ (6:ℤ) ∣ φ e - 5 := fun e =>
      ⟨(abs_le.1 (hφ e).2.1).1, (abs_le.1 (hφ e).2.1).2, (hφ e).2.2⟩
    have hleaf : ∀ i : Fin 6, φ (i, 1) + φ (i, 2) + φ (i, 3) + φ (i, 4) = 2 := by
      intro i
      have h := hflow i.succ
      apply in1728_leaf (φ (i, 0)) _ _ _ _ (hb _) (hb _) (hb _) (hb _) (hb _)
      rw [← h]
      unfold bidirected_multigraph_net_flow
      rw [Fintype.sum_prod_type]
      fin_cases i <;> simp [Fin.sum_univ_succ] <;> ring
    have h0 := hflow 0
    unfold bidirected_multigraph_net_flow at h0
    rw [Fintype.sum_prod_type] at h0
    simp [Fin.sum_univ_succ] at h0
    have := hleaf 0; have := hleaf 1; have := hleaf 2; have := hleaf 3; have := hleaf 4
    have := hleaf 5
    omega
