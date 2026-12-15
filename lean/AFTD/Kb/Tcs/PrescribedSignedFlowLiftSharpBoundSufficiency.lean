import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlow
import AFTD.Kb.Tcs.BidirectedMultigraphEdgeCut
import AFTD.Kb.Tcs.BidirectedOrientedNegativeSum
import AFTD.Kb.Tcs.BidirectedModularFlowHasBoundedLift
import AFTD.Kb.Tcs.PrescribedSignedFlowResidueSplit
import AFTD.Kb.Tcs.PrescribedSignedFlowWeightedBinary
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlowSub
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlowMulLeft
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# prescribed_signed_flow_lift_sharp_bound_sufficiency

Topic: graphs   Node: 7d06074dd8fe

Provenance: helper lemma. step towards prescribed_signed_flow_lift_sharp_bound_at_connectivity

For any natural numbers q ≥ 3, t ≥ 1, B ≥ 0, if B ≥ q - 1 and q - 1 ≤ t * max 1 (B + 1 - q), then every t-edge-connected bidirected multigraph on Fin n with edges Fin m and compatible modular flow admits a congruent integer lift bounded by B.
-/

theorem slift_copy_net {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (k : E → ℕ) (r : (Σ e, Fin (k e)) → ℤ) (v : V) :
    bidirected_multigraph_net_flow (fun i => src i.1) (fun i => tgt i.1) (fun i => srcOut i.1)
      (fun i => tgtOut i.1) r v =
    bidirected_multigraph_net_flow src tgt srcOut tgtOut (fun e => ∑ j, r ⟨e,j⟩) v := by
  unfold bidirected_multigraph_net_flow
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h1 : src e = v <;> by_cases h2 : tgt e = v <;>
    cases h3 : srcOut e <;> cases h4 : tgtOut e <;> simp [h1,h2,h3,h4,Finset.sum_add_distrib]

theorem slift_copy_bal {E : Type*} [Fintype E] (srcOut tgtOut : E → Bool)
    (k : E → ℕ) (r : (Σ e, Fin (k e)) → ℤ) :
    bidirected_oriented_negative_sum (fun i => srcOut i.1) (fun i => tgtOut i.1) r =
      bidirected_oriented_negative_sum srcOut tgtOut (fun e => ∑ j, r ⟨e,j⟩) := by
  unfold bidirected_oriented_negative_sum
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro e _
  cases h3 : srcOut e <;> cases h4 : tgtOut e <;> simp [h3,h4]

theorem slift_preserve_dvd {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f F : E → ℤ) (q : ℤ)
    (hd : ∀ e, q ∣ F e - f e)
    (hflow : ∀ v, q ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v)
    (hbal : q ∣ bidirected_oriented_negative_sum srcOut tgtOut f) :
    (∀ v, q ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut F v) ∧
    q ∣ bidirected_oriented_negative_sum srcOut tgtOut F := by
  constructor
  · intro v
    have h : q ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut (fun e => F e - f e) v := by
      apply Finset.dvd_sum
      intro e _
      apply dvd_add <;> split_ifs <;> first | exact hd e | exact dvd_neg.mpr (hd e) | exact dvd_zero _
    rw [bidirected_multigraph_net_flow_sub] at h
    simpa only [sub_add_cancel] using dvd_add h (hflow v)
  · have h : q ∣ bidirected_oriented_negative_sum srcOut tgtOut F -
        bidirected_oriented_negative_sum srcOut tgtOut f := by
      unfold bidirected_oriented_negative_sum
      rw [← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro e _
      split_ifs
      · exact hd e
      · rw [neg_sub_neg, dvd_sub_comm]
        exact hd e
      · simp
    simpa only [sub_add_cancel] using dvd_add h hbal

theorem slift_copy_bound {k : ℕ} (r x : Fin k → ℤ) (q B f : ℤ) (hf : 1 ≤ f ∧ f < q)
    (hx : ∀ j, x j = 0 ∨ x j = 1)
    (hd : q ∣ (∑ j, r j) - f) (h1 : (∑ j, r j) ≤ B) (h2 : q * k - (∑ j, r j) ≤ B) :
    let z := ∑ j, (r j - q * x j)
    1 ≤ |z| ∧ |z| ≤ B ∧ q ∣ z - f := by
  intro z
  have he : z = ∑ j, r j - q * ∑ j, x j := by
    dsimp only [z]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have hc : q ∣ z - f := by
    rw [he, sub_right_comm]
    exact dvd_sub hd (dvd_mul_right _ _)
  have hz : z ≠ 0 := by
    intro h
    rw [h, zero_sub, dvd_neg] at hc
    have := Int.le_of_dvd (by omega : 0 < f) hc
    omega
  refine ⟨by have := abs_pos.mpr hz; omega, abs_le.mpr ?_, hc⟩
  have h0 : 0 ≤ ∑ j, x j := Finset.sum_nonneg fun j _ => by rcases hx j with h|h <;> omega
  have hk : (∑ j, x j) ≤ (k : ℤ) := by
    calc
      _ ≤ ∑ _j : Fin k, (1 : ℤ) := Finset.sum_le_sum fun j _ => by rcases hx j with h|h <;> omega
      _ = _ := by simp
  have hq : 0 ≤ q := by omega
  have := mul_nonneg hq h0
  have := mul_le_mul_of_nonneg_left hk hq
  omega

/-- Sufficiency direction: if B ≥ q - 1 and q - 1 ≤ t * max 1 (B + 1 - q), then every t-edge-connected bidirected multigraph with a compatible mod-q flow admits a congruent integer lift bounded by B. -/
theorem prescribed_signed_flow_lift_sharp_bound_sufficiency (q t B : ℕ) (hq : 3 ≤ q) (ht : 1 ≤ t) :
    q - 1 ≤ B ∧ q - 1 ≤ t * max 1 (B + 1 - q) →
    ∀ (n m : ℕ) (src tgt : Fin m → Fin n) (srcOut tgtOut : Fin m → Bool) (f : Fin m → ℤ),
      (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → t ≤ (bidirected_multigraph_edge_cut src tgt S).card) →
      (∀ e, 1 ≤ f e ∧ f e < (q : ℤ)) →
      (∀ v, (q : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v) →
      (q : ℤ) ∣ bidirected_oriented_negative_sum srcOut tgtOut f →
      bidirected_modular_flow_has_bounded_lift src tgt srcOut tgtOut q B f := by
  rintro ⟨hB, hcap⟩ n m src tgt srcOut tgtOut f hconn hf hflow hbal
  let h := min (q - 1) (max 1 (B + 1 - q))
  have hh : 1 ≤ h ∧ h ≤ q - 1 := by unfold h; omega
  have hth : q - 1 ≤ t * h := by
    unfold h
    rcases min_choice (q - 1) (max 1 (B + 1 - q)) with he|he
    · rw [he]
      simpa only [one_mul] using Nat.mul_le_mul_right (q - 1) ht
    · rw [he]
      exact hcap
  have hs := fun e => prescribed_signed_flow_residue_split (q : ℤ) B h (f e)
    (by omega) (by omega) (by omega) (by unfold h; omega) (hf e)
  choose k r hr using hs
  let R : (Σ e, Fin (k e)) → ℤ := fun i => r i.1 i.2
  have hcut : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      (q : ℤ) - 1 ≤ ∑ i ∈ bidirected_multigraph_edge_cut (fun i : Σ e, Fin (k e) => src i.1)
        (fun i => tgt i.1) S, min (R i) (q - R i) := by
    intro S hne hu
    have hcard := (hconn S hne hu)
    have hl : (q : ℤ) - 1 ≤ ∑ _e ∈ bidirected_multigraph_edge_cut src tgt S, (h : ℤ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have := hth.trans (Nat.mul_le_mul_right h hcard)
      rw [← Nat.cast_mul]
      omega
    refine hl.trans ?_
    unfold bidirected_multigraph_edge_cut
    rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sigma]
    apply Finset.sum_le_sum
    intro e _
    by_cases hc : src e ∈ S ↔ tgt e ∈ S
    · simp [hc]
    · simpa only [if_pos hc, R] using (hr e).2.2.2.2.2.2
  obtain ⟨hd, hb⟩ := slift_preserve_dvd src tgt srcOut tgtOut f
    (fun e => ∑ j, R ⟨e,j⟩) q (fun e => (hr e).2.2.2.1) hflow hbal
  obtain ⟨x, hx, hnet⟩ := prescribed_signed_flow_weighted_binary (V := Fin n) (E := Σ e, Fin (k e)) q (by omega)
    (fun i : Σ e, Fin (k e) => src i.1) (fun i => tgt i.1)
    (fun i => srcOut i.1) (fun i => tgtOut i.1) R hcut
    (fun i => (hr i.1).2.2.1 i.2)
    (fun v => by rw [slift_copy_net]; exact hd v) (by rw [slift_copy_bal]; exact hb)
  refine ⟨fun e => ∑ j, (R ⟨e,j⟩ - q * x ⟨e,j⟩), ?_, ?_⟩
  · intro v
    rw [← slift_copy_net src tgt srcOut tgtOut k (fun i => R i - q * x i),
      bidirected_multigraph_net_flow_sub, bidirected_multigraph_net_flow_mul_left, hnet, sub_self]
  · intro e
    exact slift_copy_bound (r e) (fun j => x ⟨e,j⟩) q B (f e) (hf e) (fun j => hx ⟨e,j⟩)
      (hr e).2.2.2.1 (hr e).2.2.2.2.1 (hr e).2.2.2.2.2.1
