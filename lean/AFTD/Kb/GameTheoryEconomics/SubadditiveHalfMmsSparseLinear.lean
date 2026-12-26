import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSparseBidPacking
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsThreeInterested
import AFTD.Kb.GameTheoryEconomics.MmsShareBlocks
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks

/-!
# subadditive_half_mms_sparse_linear

Topic: fair_division   Node: e3c8038d5b82

Provenance: original. Related work: OP-4106, IN-2760. See state/campaigns/subadditive_half_mms/sparse_retry.md and experiment 78969. Two levels of adaptive bids for ordinary n-way shares. Compare the incidence-three case subadditive_half_mms_three_interested and the pair overlap bounds in subadditive_half_mms_large_popular_goods.

For any natural numbers n and m with n positive, consider n normalized monotone subadditive real valuations on the subsets of m goods. Suppose that, for each good, 40000000 times the number of agents with strictly positive value for its singleton is at most n. Then a complete allocation gives each agent at least one half of their own n-way maximin share.
-/

set_option maxHeartbeats 1400000
set_option maxRecDepth 2200

theorem subadditive_half_mms_sparse_linear {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (sparse : ∀ z, 40000000 * (Finset.univ.filter fun i => 0 < v i {z}).card ≤ n) :
    ∃ σ : Fin m → Fin n, ∀ i,
      (1 / 2 : ℝ) * maximin_share (v i) n ≤ v i (bundle_of σ i) := by
  classical
  by_cases hn' : 1000 ≤ n
  swap
  · exact subadditive_half_mms_three_interested hn v hv (fun z => by have := sparse z; omega)
  obtain ⟨C,hC⟩ := mms_share_blocks (d:=n) hn v (fun i => (hv i).2.2)
  have zero (i : Fin n) (S : Finset (Fin m)) (h : ∀ z ∈ S, ¬ 0 < v i {z}) : v i S ≤ 0 := by
    induction S using Finset.induction_on with
    | empty => exact (hv i).1.le
    | @insert z S _ ih =>
      have t := (hv i).2.2 {z} S
      rw [Finset.singleton_union] at t
      exact t.trans (add_nonpos (le_of_not_gt (h z (Finset.mem_insert_self _ _)))
        (ih (fun u q => h u (Finset.mem_insert_of_mem q))))
  have trim (i : Fin n) (S : Finset (Fin m)) : v i S ≤ v i (S.filter fun z => 0 < v i {z}) := by
    have t := (hv i).2.2 (S.filter fun z => 0 < v i {z}) (S.filter fun z => ¬ 0 < v i {z})
    rw [Finset.filter_union_filter_not_eq] at t
    exact t.trans (add_le_of_nonpos_right (zero i _ (fun z h => (Finset.mem_filter.mp h).2)))
  let D (i j : Fin n) := (C i j).filter fun z => 0 < v i {z}
  let W (i : Fin n) (S : Finset (Fin m)) := (1 / 2 : ℝ) * maximin_share (v i) n ≤ v i S
  have cut : mms_cut_blocks W D := by
    refine fun i => ⟨fun a b ne => ((hC i).1 ne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _), fun k S => ?_⟩
    rcases (hC i).2 k S with h|h
    · left
      apply LE.le.trans (h.trans (trim i _))
      apply (hv i).2.1.2
      intro e he
      obtain ⟨he,hv⟩ := Finset.mem_filter.mp he
      have t := Finset.mem_inter.mp he
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨t.1,hv⟩, t.2⟩
    · right
      apply LE.le.trans (h.trans (trim i _))
      apply (hv i).2.1.2
      intro e he
      obtain ⟨he,hv⟩ := Finset.mem_filter.mp he
      have t := Finset.mem_sdiff.mp he
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨t.1,hv⟩, t.2⟩
  have occ (e : Fin m) : (Finset.univ.filter fun i => ∃ j, e ∈ D i j).card ≤ n/40000000 := by
    refine le_trans (Finset.card_le_card ?_) ((Nat.le_div_iff_mul_le (by decide)).mpr
      (show (Finset.univ.filter fun i => 0 < v i {e}).card * 40000000 ≤ n by
        rw [Nat.mul_comm]; exact sparse e))
    intro i hi
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
  obtain ⟨S,hS,disj⟩ := mms_sparse_bid_packing (W:=W) hn' (Nat.mul_div_le n 40000000)
    (fun i A B hAB hA => LE.le.trans hA ((hv i).2.1.2 _ _ hAB)) cut occ
  let σ : Fin m → Fin n := fun e => if h : ∃ i, e ∈ S i then h.choose else ⟨0, hn⟩
  refine ⟨σ, fun i => LE.le.trans (hS i) ((hv i).2.1.2 _ _ fun e he => ?_)⟩
  have h : ∃ i, e ∈ S i := ⟨i, he⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  simp only [σ, dif_pos h]
  by_contra ne
  exact Finset.disjoint_left.mp (disj ne) h.choose_spec he
