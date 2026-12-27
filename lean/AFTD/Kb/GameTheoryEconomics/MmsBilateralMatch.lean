import AFTD.Prelude

/-!
# mms_bilateral_match

Topic: fair_division   Node: 0abfa3d3737b

Provenance: helper lemma. OP-4106, IN-2811. Helper for mms_sparse_permutation, using the plan and constants from IN-2760 in state/campaigns/subadditive_half_mms/permutation.md, experiments 78997 and 79711. Adapted from the two tiers in mms_sparse_box_escape and mms_sparse_bid_packing.

For a bipartite graph with n ≥ 100 vertices on each side, suppose on either side every set of h vertices for 1 ≤ h ≤ 51 n / 100 has neighbors outside any prescribed set of h vertices. There is a perfect matching.
-/

set_option maxHeartbeats 1200000 in
open Finset in
theorem mms_bilateral_match {n : ℕ} (hn : 100 ≤ n) (R : Fin n → Fin n → Prop)
    (L : ∀ S Y : Finset (Fin n), 0 < S.card → 100*S.card ≤ 51*n → Y.card = S.card →
      (∀ i ∈ S, ∀ j, R i j → j ∈ Y) → False)
    (K : ∀ S Y : Finset (Fin n), 0 < S.card → 100*S.card ≤ 51*n → Y.card = S.card →
      (∀ j ∈ S, ∀ i, R i j → i ∈ Y) → False) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, R i (σ i) := by
  classical
  let N (S : Finset (Fin n)) := univ.filter fun j => ∃ i ∈ S, R i j
  have hall (S : Finset (Fin n)) : S.card ≤ (N S).card := by
    by_contra! h
    have memN (i : Fin n) (hi : i ∈ S) (j : Fin n) (hr : R i j) : j ∈ N S :=
      mem_filter.mpr ⟨mem_univ j, i, hi, hr⟩
    by_cases hs : 100*S.card ≤ 51*n
    · obtain ⟨Y, sub, eq⟩ := exists_superset_card_eq h.le S.card_le_univ
      exact L S Y (by omega) hs eq fun i hi j hr => sub (memN i hi j hr)
    · have bound : S.card ≤ n := by simpa using S.card_le_univ
      have room : (Sᶜ).card + 1 ≤ ((N S)ᶜ).card := by
        rw [card_compl, card_compl, Fintype.card_fin]
        omega
      obtain ⟨U, sub, eq⟩ := exists_subset_card_eq room
      obtain ⟨Y, pad, size⟩ := exists_superset_card_eq
        (show (Sᶜ).card ≤ U.card by omega) U.card_le_univ
      have small : 100*U.card ≤ 51*n := by
        rw [eq, card_compl, Fintype.card_fin]
        omega
      refine K U Y (by omega) small size fun j hj i hr => pad (mem_compl.mpr ?_)
      exact fun hi => mem_compl.mp (sub hj) (memN i hi j hr)
  obtain ⟨f, inj, hf⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp (by
    intro S
    refine (hall S).trans (card_le_card ?_)
    intro j hj
    simpa only [N,mem_filter] using hj)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), hf⟩
