import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedSignedMultigraph
import AFTD.Kb.Tcs.BidirectedSignedMultigraphIsEdgeConnected
import AFTD.Kb.Tcs.BidirectedSignedMultigraphIsBalancedModSixFlow
import AFTD.Kb.Tcs.BidirectedSignedMultigraphHasCongruentLift
import AFTD.Kb.Tcs.FourEdgeConnectedBalancedModSixFlowWithoutCongruentSixFlowLift
import AFTD.Kb.Tcs.BidirectedSignedMultigraphIncidence

/-!
# three_edge_connected_balanced_mod_six_congruent_six_lift_refutation

Topic: graphs   Node: 7a59f0afc704

Provenance: formalization of a published result. Source: arXiv:2612.06685, Appendix A

It is not true that for all finite types V and E with decidable equality on V and E, every 3-edge-connected bidirected signed multigraph G on vertex type V and edge type E, and every balanced nowhere-zero Z/6Z flow f : E → ℤ on G, G admits a congruent integer lift phi : E → ℤ with bound B = 5.
-/

def three_edge_connected_balanced_mod_six_congruent_six_lift_refutation_G :
    BidirectedSignedMultigraph (Fin 7) (Fin 6 × Fin 5) where
  end1 p := p.1.succ
  end2 p := if p.2 = 0 then p.1.succ else 0
  isNeg p := p.2 = 0
  dir1 _ := 1
  dir2 p := if p.2 = 0 then 1 else -1
  dir1_mem _ := Or.inl rfl
  dir2_mem p := by
    split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  sign_compat p := by
    by_cases h : p.2 = 0 <;> simp [h]

def three_edge_connected_balanced_mod_six_congruent_six_lift_refutation_f :
    Fin 6 × Fin 5 → ℤ := fun _ => 5

/-- Refutation of OP-3184: not every 3-edge-connected signed multigraph with a balanced nowhere-zero Z/6Z flow admits a congruent integer 6-flow lift. -/
theorem three_edge_connected_balanced_mod_six_congruent_six_lift_refutation :
    ¬ (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (G : BidirectedSignedMultigraph V E)
        (hconn : bidirected_signed_multigraph_is_edge_connected G 3)
        (f : E → ℤ)
        (hbal : bidirected_signed_multigraph_is_balanced_mod_six_flow G f),
        bidirected_signed_multigraph_has_congruent_lift G f 5) := by
  intro H
  have hconn : bidirected_signed_multigraph_is_edge_connected
      three_edge_connected_balanced_mod_six_congruent_six_lift_refutation_G 3 := by
    unfold bidirected_signed_multigraph_is_edge_connected
    decide
  have hbal : bidirected_signed_multigraph_is_balanced_mod_six_flow
      three_edge_connected_balanced_mod_six_congruent_six_lift_refutation_G
      three_edge_connected_balanced_mod_six_congruent_six_lift_refutation_f := by
    unfold bidirected_signed_multigraph_is_balanced_mod_six_flow
    decide
  have hlift := H (Fin 7) (Fin 6 × Fin 5)
    three_edge_connected_balanced_mod_six_congruent_six_lift_refutation_G hconn
    three_edge_connected_balanced_mod_six_congruent_six_lift_refutation_f hbal
  rcases hlift with ⟨φ, hflow, hφ, hcong⟩
  have hb : ∀ e, -5 ≤ φ e ∧ φ e ≤ 5 ∧ (6:ℤ) ∣ φ e - 5 := fun e =>
    ⟨(abs_le.1 (hφ e).2).1, (abs_le.1 (hφ e).2).2, (hcong e).symm.dvd⟩
  have hleaf : ∀ i : Fin 6, φ (i, 1) + φ (i, 2) + φ (i, 3) + φ (i, 4) = 2 := by
    intro i
    have h := hflow i.succ
    apply in1728_leaf (φ (i, 0)) _ _ _ _ (hb _) (hb _) (hb _) (hb _) (hb _)
    rw [← h]
    unfold bidirected_signed_multigraph_incidence
      three_edge_connected_balanced_mod_six_congruent_six_lift_refutation_G
    dsimp
    rw [Fintype.sum_prod_type]
    fin_cases i <;> simp [Fin.sum_univ_succ] <;> ring
  have h0 := hflow 0
  unfold bidirected_signed_multigraph_incidence
    three_edge_connected_balanced_mod_six_congruent_six_lift_refutation_G at h0
  dsimp at h0
  rw [Fintype.sum_prod_type] at h0
  simp [Fin.sum_univ_succ] at h0
  have := hleaf 0; have := hleaf 1; have := hleaf 2; have := hleaf 3; have := hleaf 4
  have := hleaf 5
  omega
