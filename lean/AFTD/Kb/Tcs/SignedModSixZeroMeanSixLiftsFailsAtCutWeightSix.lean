import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraphCutWeight
import AFTD.Kb.Tcs.BidirectedHasZeroMeanSixFlowLift
import AFTD.Kb.Tcs.BidirectedMultigraphEdgeCut
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlow
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlowSub
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlowMulLeft
import AFTD.Kb.Tcs.Vertices
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.G

/-!
# signed_mod_six_zero_mean_six_lifts_fails_at_cut_weight_six

Topic: graphs   Node: 5e63ac5c7011

Provenance: formalization of a published result. Source: knowledgebase OP-3530

It is not the case that every finite bidirected multigraph with an edge assignment f : E → {1, 2, 3, 4, 5} whose vertex net flows are divisible by 6, having an even number of odd-f negative edges, and whose circular cut weight is at least 6 for every nonempty proper vertex subset S, admits a zero-mean six-flow lift.
-/

/-- The fifteen edge sources of the Petersen counterexample (0..9 = Petersen vertices). -/
def smsfs_ssrc : Fin 15 → Fin 10 := ![0,7,2,0,0,4,3,5,1,8,2,2,6,4,1]
/-- The fifteen edge targets of the Petersen counterexample. -/
def smsfs_stgt : Fin 15 → Fin 10 := ![1,8,4,9,6,5,7,8,5,9,3,9,7,6,3]
/-- The weight assignment: a sum of three perfect matchings of the Petersen graph. -/
def smsfs_w : Fin 15 → ℤ := ![3,2,1,2,1,2,2,2,2,2,3,2,2,3,1]
/-- Every edge is positive (both ends directed out). -/
def smsfs_sOut : Fin 15 → Bool := fun _ => true
/-- Every edge is positive (both ends directed out). -/
def smsfs_tOut : Fin 15 → Bool := fun _ => true

/-- Parity fact: any 0/1 solution of the ten Petersen vertex equations has an even number of
edges among {0, 10, 13}. -/
private lemma smsfs_par15 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : ℤ)
    (h0 : x0 + x3 + x4 = 1) (h1 : x0 + x8 + x14 = 1) (h2 : x2 + x10 + x11 = 1)
    (h3 : x6 + x10 + x14 = 1) (h4 : x2 + x5 + x13 = 1) (h5 : x5 + x7 + x8 = 1)
    (h6 : x4 + x12 + x13 = 1) (h7 : x1 + x6 + x12 = 1) (h8 : x1 + x7 + x9 = 1)
    (h9 : x3 + x9 + x11 = 1)
    (b0 : 0 ≤ x0) (b1 : 0 ≤ x1) (b2 : 0 ≤ x2) (b3 : 0 ≤ x3) (b4 : 0 ≤ x4) (b5 : 0 ≤ x5)
    (b6 : 0 ≤ x6) (b7 : 0 ≤ x7) (b8 : 0 ≤ x8) (b9 : 0 ≤ x9) (b10 : 0 ≤ x10) (b11 : 0 ≤ x11)
    (b12 : 0 ≤ x12) (b13 : 0 ≤ x13) (b14 : 0 ≤ x14)
    (c0 : x0 ≤ 1) (c1 : x1 ≤ 1) (c2 : x2 ≤ 1) (c3 : x3 ≤ 1) (c4 : x4 ≤ 1) (c5 : x5 ≤ 1)
    (c6 : x6 ≤ 1) (c7 : x7 ≤ 1) (c8 : x8 ≤ 1) (c9 : x9 ≤ 1) (c10 : x10 ≤ 1) (c11 : x11 ≤ 1)
    (c12 : x12 ≤ 1) (c13 : x13 ≤ 1) (c14 : x14 ≤ 1) :
    x0 + x10 + x13 = 0 ∨ x0 + x10 + x13 = 2 := by
  have e0 : x0 = 0 ∨ x0 = 1 := by omega
  have e10 : x10 = 0 ∨ x10 = 1 := by omega
  have e13 : x13 = 0 ∨ x13 = 1 := by omega
  rcases e0 with rfl | rfl <;> rcases e10 with rfl | rfl <;> rcases e13 with rfl | rfl <;> omega

/-- The edge cut is invariant under complementing the vertex subset. -/
private lemma smsfs_cut_symm (S : Finset (Fin 10)) :
    (bidirected_multigraph_edge_cut smsfs_ssrc smsfs_stgt S) =
      (bidirected_multigraph_edge_cut smsfs_ssrc smsfs_stgt Sᶜ) := by
  ext e; unfold bidirected_multigraph_edge_cut
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hs : smsfs_ssrc e ∈ S <;> by_cases ht : smsfs_stgt e ∈ S <;>
    simp [hs, ht, Finset.mem_compl]

/-- The Petersen counterexample admits no zero-mean six-flow lift. -/
private lemma smsfs_nolift :
    ¬ bidirected_has_zero_mean_six_flow_lift smsfs_ssrc smsfs_stgt smsfs_sOut smsfs_tOut smsfs_w := by
  rintro ⟨g, hflow, hchoice, hsum⟩
  let x : Fin 6 → Fin 15 → ℤ := fun i e => if g i e = smsfs_w e then 0 else 1
  have hxb : ∀ i e, x i e = 0 ∨ x i e = 1 := by
    intro i e; unfold x; split <;> simp
  have hgx : ∀ i e, g i e = smsfs_w e - 6 * x i e := by
    intro i e
    rcases hchoice i e with hh | hh
    · have hx : x i e = 0 := by unfold x; rw [if_pos hh]
      rw [hx, mul_zero, sub_zero]; exact hh
    · have hne : ¬ (g i e = smsfs_w e) := by rw [hh]; omega
      have hx : x i e = 1 := by unfold x; rw [if_neg hne]
      rw [hx, mul_one]; exact hh
  have hw6 : ∀ v, bidirected_multigraph_net_flow smsfs_ssrc smsfs_stgt smsfs_sOut smsfs_tOut smsfs_w v = 6 := by
    decide +kernel
  have hxnf : ∀ i v, bidirected_multigraph_net_flow smsfs_ssrc smsfs_stgt smsfs_sOut smsfs_tOut (x i) v = 1 := by
    intro i v
    have hfun : g i = (fun e => smsfs_w e - 6 * x i e) := funext (fun e => hgx i e)
    have hh : bidirected_multigraph_net_flow smsfs_ssrc smsfs_stgt smsfs_sOut smsfs_tOut
        (fun e => smsfs_w e - 6 * x i e) v = 0 := by
      rw [← hfun]; exact hflow i v
    rw [bidirected_multigraph_net_flow_sub smsfs_ssrc smsfs_stgt smsfs_sOut smsfs_tOut
          smsfs_w (fun e => 6 * x i e) v,
        bidirected_multigraph_net_flow_mul_left smsfs_ssrc smsfs_stgt smsfs_sOut smsfs_tOut
          6 (x i) v, hw6 v] at hh
    omega
  have hxsum : ∀ e, ∑ i : Fin 6, x i e = smsfs_w e := by
    intro e
    have hh : ∑ i : Fin 6, g i e = ∑ i : Fin 6, (smsfs_w e - 6 * x i e) :=
      Finset.sum_congr rfl (fun i _ => hgx i e)
    rw [hsum e] at hh
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum] at hh
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    omega
  have hpar : ∀ i, x i 0 + x i 10 + x i 13 = 0 ∨ x i 0 + x i 10 + x i 13 = 2 := by
    intro i
    have e0 : x i 0 + x i 3 + x i 4 = 1 := by
      have h := hxnf i 0; unfold bidirected_multigraph_net_flow at h
      simp [smsfs_ssrc, smsfs_stgt, smsfs_sOut, smsfs_tOut, Fin.sum_univ_succ] at h; omega
    have e1 : x i 0 + x i 8 + x i 14 = 1 := by
      have h := hxnf i 1; unfold bidirected_multigraph_net_flow at h
      simp [smsfs_ssrc, smsfs_stgt, smsfs_sOut, smsfs_tOut, Fin.sum_univ_succ] at h; omega
    have e2 : x i 2 + x i 10 + x i 11 = 1 := by
      have h := hxnf i 2; unfold bidirected_multigraph_net_flow at h
      simp [smsfs_ssrc, smsfs_stgt, smsfs_sOut, smsfs_tOut, Fin.sum_univ_succ] at h; omega
    have e3 : x i 6 + x i 10 + x i 14 = 1 := by
      have h := hxnf i 3; unfold bidirected_multigraph_net_flow at h
      simp [smsfs_ssrc, smsfs_stgt, smsfs_sOut, smsfs_tOut, Fin.sum_univ_succ] at h; omega
    have e4 : x i 2 + x i 5 + x i 13 = 1 := by
      have h := hxnf i 4; unfold bidirected_multigraph_net_flow at h
      simp [smsfs_ssrc, smsfs_stgt, smsfs_sOut, smsfs_tOut, Fin.sum_univ_succ] at h; omega
    have e5 : x i 5 + x i 7 + x i 8 = 1 := by
      have h := hxnf i 5; unfold bidirected_multigraph_net_flow at h
      simp [smsfs_ssrc, smsfs_stgt, smsfs_sOut, smsfs_tOut, Fin.sum_univ_succ] at h; omega
    have e6 : x i 4 + x i 12 + x i 13 = 1 := by
      have h := hxnf i 6; unfold bidirected_multigraph_net_flow at h
      simp [smsfs_ssrc, smsfs_stgt, smsfs_sOut, smsfs_tOut, Fin.sum_univ_succ] at h; omega
    have e7 : x i 1 + x i 6 + x i 12 = 1 := by
      have h := hxnf i 7; unfold bidirected_multigraph_net_flow at h
      simp [smsfs_ssrc, smsfs_stgt, smsfs_sOut, smsfs_tOut, Fin.sum_univ_succ] at h; omega
    have e8 : x i 1 + x i 7 + x i 9 = 1 := by
      have h := hxnf i 8; unfold bidirected_multigraph_net_flow at h
      simp [smsfs_ssrc, smsfs_stgt, smsfs_sOut, smsfs_tOut, Fin.sum_univ_succ] at h; omega
    have e9 : x i 3 + x i 9 + x i 11 = 1 := by
      have h := hxnf i 9; unfold bidirected_multigraph_net_flow at h
      simp [smsfs_ssrc, smsfs_stgt, smsfs_sOut, smsfs_tOut, Fin.sum_univ_succ] at h; omega
    have bb : ∀ e : Fin 15, 0 ≤ x i e := by intro e; rcases hxb i e with h | h <;> omega
    have cc : ∀ e : Fin 15, x i e ≤ 1 := by intro e; rcases hxb i e with h | h <;> omega
    exact smsfs_par15 (x i 0) (x i 1) (x i 2) (x i 3) (x i 4) (x i 5) (x i 6) (x i 7) (x i 8) (x i 9)
      (x i 10) (x i 11) (x i 12) (x i 13) (x i 14) e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
      (bb 0) (bb 1) (bb 2) (bb 3) (bb 4) (bb 5) (bb 6) (bb 7) (bb 8) (bb 9) (bb 10) (bb 11)
      (bb 12) (bb 13) (bb 14) (cc 0) (cc 1) (cc 2) (cc 3) (cc 4) (cc 5) (cc 6) (cc 7) (cc 8)
      (cc 9) (cc 10) (cc 11) (cc 12) (cc 13) (cc 14)
  have hsum9 : ∑ i : Fin 6, (x i 0 + x i 10 + x i 13) = 9 := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hxsum 0, hxsum 10, hxsum 13]
    simp [smsfs_w]
  have hdvd : (2:ℤ) ∣ ∑ i : Fin 6, (x i 0 + x i 10 + x i 13) := by
    apply Finset.dvd_sum
    intro i _
    rcases hpar i with h | h <;> rw [h] <;> norm_num
  rw [hsum9] at hdvd
  norm_num at hdvd

/-- Failure of zero-mean six-flow lifts at circular cut weight 6 (sharpness). -/
theorem signed_mod_six_zero_mean_six_lifts_fails_at_cut_weight_six :
    ¬ (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
        (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ),
      (∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 6 ≤ bidirected_multigraph_cut_weight src tgt f S) →
      (∀ e : E, 1 ≤ f e ∧ f e ≤ 5) →
      (∀ v : V, (6 : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v) →
      Even (Finset.univ.filter fun e => srcOut e = tgtOut e ∧ Odd (f e)).card →
      bidirected_has_zero_mean_six_flow_lift src tgt srcOut tgtOut f) := by
  intro H
  have hcut : ∀ S : Finset (Fin 10), S.Nonempty → S ≠ Finset.univ →
      6 ≤ bidirected_multigraph_cut_weight smsfs_ssrc smsfs_stgt smsfs_w S := by
    intro S hne hun
    have hsymm : bidirected_multigraph_cut_weight smsfs_ssrc smsfs_stgt smsfs_w S =
        bidirected_multigraph_cut_weight smsfs_ssrc smsfs_stgt smsfs_w Sᶜ := by
      unfold bidirected_multigraph_cut_weight; rw [smsfs_cut_symm S]
    have hhalf : ∀ T : Finset (Fin 10), T.Nonempty → T.card ≤ 5 →
        6 ≤ bidirected_multigraph_cut_weight smsfs_ssrc smsfs_stgt smsfs_w T := by decide +kernel
    by_cases h5 : S.card ≤ 5
    · exact hhalf S hne h5
    · have h5' : Sᶜ.card ≤ 5 := by
        rw [Finset.card_compl, Fintype.card_fin]; omega
      have hne' : Sᶜ.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        exact hun (by
          ext x
          have hx : x ∉ Sᶜ := by rw [h]; simp
          simpa [Finset.mem_compl] using hx)
      rw [hsymm]; exact hhalf Sᶜ hne' h5'
  have hfw : ∀ e : Fin 15, 1 ≤ smsfs_w e ∧ smsfs_w e ≤ 5 := by decide +kernel
  have hnf : ∀ v : Fin 10, (6 : ℤ) ∣ bidirected_multigraph_net_flow smsfs_ssrc smsfs_stgt smsfs_sOut smsfs_tOut smsfs_w v := by
    decide +kernel
  have hpar : Even (Finset.univ.filter fun e => smsfs_sOut e = smsfs_tOut e ∧ Odd (smsfs_w e)).card := by
    decide +kernel
  exact smsfs_nolift (H (Fin 10) (Fin 15) smsfs_ssrc smsfs_stgt smsfs_sOut smsfs_tOut smsfs_w hcut hfw hnf hpar)
