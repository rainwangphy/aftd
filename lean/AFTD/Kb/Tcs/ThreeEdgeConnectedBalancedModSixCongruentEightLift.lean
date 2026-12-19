import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraph
import AFTD.Kb.Tcs.BidirectedThreeEdgeConnected
import AFTD.Kb.Tcs.BidirectedMod6Flow
import AFTD.Kb.Tcs.BidirectedBalancedMod6
import AFTD.Kb.Tcs.BidirectedCongruentEightLift
import AFTD.Kb.Tcs.PrescribedSignedFlowLiftOnFiniteTypes
import AFTD.Kb.Tcs.BidirectedBalancedMod6OrientedSumDvd
import AFTD.Kb.Tcs.BidirectedModularFlowHasBoundedLift
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlow
import AFTD.Kb.Tcs.BidirectedCutSize
import AFTD.Kb.Tcs.BidirectedIncidence
import AFTD.Kb.Tcs.BidirectedMultigraphEdgeCut

/-!
# three_edge_connected_balanced_mod_six_congruent_eight_lift

Topic: graphs   Node: 3dbc03989a1c

Provenance: formalization of a published result. Source: arXiv:2612.06685, Appendix A

For any finite types V and E with decidable equality on V, and any bidirected multigraph G on (V, E), if G is 3-edge-connected, then every nowhere-zero balanced Z/6Z flow f on G lifts congruently to an integer 8-flow phi with 1 <= |phi(e)| <= 7 for every edge.
-/

/-- A nowhere-zero balanced Z/6Z flow on a 3-edge-connected signed multigraph lifts congruently to an integer 8-flow. -/
theorem three_edge_connected_balanced_mod_six_congruent_eight_lift {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : BidirectedMultigraph V E) (h_3ec : bidirected_three_edge_connected G) (f : E → ZMod 6) (h_nz : ∀ e : E, f e ≠ 0) (h_flow : bidirected_mod6_flow G f) (h_bal : bidirected_balanced_mod6 G f) : ∃ φ : E → ℤ, bidirected_congruent_eight_lift G f φ := by
  classical
  let r:=fun e => ((f e).val : ℤ)
  have hr (e) : 1 ≤ r e ∧ r e < ((6 : ℕ) : ℤ) := by
    have ne:=(ZMod.val_ne_zero (f e)).mpr (h_nz e)
    have h:=(f e).val_lt
    unfold r
    omega
  have conn (S : Finset V) (hne:S.Nonempty) (hu:S≠Finset.univ) :
      3 ≤ (bidirected_multigraph_edge_cut G.src G.tgt S).card := by
    have h:=h_3ec (S : Set V) (by simpa using hne) (by simpa using hu)
    unfold bidirected_cut_size at h
    refine le_of_le_of_eq h (congrArg Finset.card ?_)
    ext e
    simp only [bidirected_multigraph_edge_cut,Finset.mem_filter,Finset.mem_coe]
    tauto
  obtain ⟨x,net,lim⟩:=prescribed_signed_flow_lift_on_finite_types 6 3 7 (by decide) (by decide)
    (by decide) G.src G.tgt (SignedSix.out G.srcDir) (SignedSix.out G.tgtDir) r conn hr
    (SignedSix.flow G f h_flow) (bidirected_balanced_mod6_oriented_sum_dvd G f h_flow h_bal)
  refine ⟨x,fun v => (SignedSix.net G x v).symm.trans (net v),?_,fun e => ⟨(lim e).1,(lim e).2.1⟩⟩
  intro e
  have hc:= (ZMod.intCast_eq_intCast_iff_dvd_sub (r e) (x e) 6).mpr (lim e).2.2
  simpa [r] using hc.symm
