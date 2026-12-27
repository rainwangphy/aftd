import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.EjrLargestBlock

/-!
# ejr_two_level_pair_of_mixed_core

Topic: social_choice   Node: 42a3efe234ff

Provenance: helper lemma. OP-22, arXiv:2007.01795 Q2. The next step after the two-size guarantee for early level one. Compare arXiv:2302.01989 Proposition 8. Experiments 83710, 83719 and 83740 motivate leaving both cores free.

Assume that for every voter subset S, whenever all positive b-claims inside S have levels r satisfying ra < 2b one can choose nested candidate sets of sizes within the proportional shares of S at a and b meeting early claims of levels one and two and all positive late claims on S. For a nonempty electorate and 0 < a ≤ b ≤ m, there is then a size-a committee meeting all early claims of levels one and two contained in a size-b EJR committee.
-/

lemma ejr_two_level_pair_of_mixed_core_aux {n m a b : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0 < n) (ha : 0 < a) (hab : a ≤ b) (_hb : b ≤ m)
    (mixed : ∀ S : Finset (Fin n),
      (∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A b r G → r*a < 2*b) →
      ∃ U V : Finset (Fin m), U ⊆ V ∧ U.card*n ≤ S.card*a ∧ V.card*n ≤ S.card*b ∧
        (∀ r, 1 ≤ r → r ≤ 2 → ∀ G ⊆ S, is_ejr_cohesive_group A a r G →
          ∃ i ∈ G, r ≤ (A i ∩ U).card) ∧
        (∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A b r G → ∃ i ∈ G, r ≤ (A i ∩ V).card))
    (S : Finset (Fin n)) :
    ∃ U V : Finset (Fin m), U ⊆ V ∧ U.card * n ≤ S.card * a ∧ V.card * n ≤ S.card * b ∧
      (∀ r, 1 ≤ r → r ≤ 2 → ∀ G ⊆ S, is_ejr_cohesive_group A a r G →
        ∃ i ∈ G, r ≤ (A i ∩ U).card) ∧
      (∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A b r G → ∃ i ∈ G, r ≤ (A i ∩ V).card) := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hcond : ∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A b r G → r * a < 2 * b
    · exact mixed S hcond
    · push Not at hcond
      obtain ⟨r_bad, hr_bad, G_bad, hGS_bad, hcoh_bad, h2b_le⟩ := hcond
      have hblock : ∃ l, 1 ≤ l ∧ ∃ G ⊆ S, is_ejr_cohesive_group A b l G :=
        ⟨r_bad, hr_bad, G_bad, hGS_bad, hcoh_bad⟩
      obtain ⟨L, G, _hL1, hGS, hGne, hGcoh, hLmax⟩ := ejr_largest_block A S hn hblock
      have hr_le_L : r_bad ≤ L := (hLmax r_bad hr_bad G_bad hGS_bad hcoh_bad).1
      have hLa : 2 * b ≤ L * a := h2b_le.trans (Nat.mul_le_mul_right a hr_le_L)
      have h2L : 2 ≤ L := by
        have hb : 0 < b := ha.trans_le hab
        have : 2 * b ≤ L * b := hLa.trans (Nat.mul_le_mul_left L hab)
        exact Nat.le_of_mul_le_mul_right this hb
      have h2n : 2 * n ≤ G.card * a := by
        have hLpos : 0 < L := by omega
        have h1 : L * (2 * n) ≤ L * (G.card * a) := calc
          L * (2 * n) = 2 * (L * n) := by ring
          _ ≤ 2 * (G.card * b) := Nat.mul_le_mul_left 2 hGcoh.1
          _ = G.card * (2 * b) := by ring
          _ ≤ G.card * (L * a) := Nat.mul_le_mul_left G.card hLa
          _ = L * (G.card * a) := by ring
        exact Nat.le_of_mul_le_mul_left h1 hLpos
      obtain ⟨C_b, hC_bsub, hC_bcard⟩ := Finset.exists_subset_card_eq hGcoh.2
      have h2_le_Cb : 2 ≤ C_b.card := by rw [hC_bcard]; exact h2L
      obtain ⟨C_a, hC_asub, hC_acard⟩ := Finset.exists_subset_card_eq h2_le_Cb
      have hsub : S \ G ⊂ S := Finset.sdiff_ssubset hGS hGne
      obtain ⟨U', V', hU'V', hU'card, hV'card, hU'coh, hV'coh⟩ := ih (S \ G) hsub
      let U := U' ∪ C_a
      let V := V' ∪ C_b
      have hUV : U ⊆ V := Finset.union_subset_union hU'V' hC_asub
      have hsum : (S \ G).card + G.card = S.card := Finset.card_sdiff_add_card_eq_card hGS
      have hUcard : U.card * n ≤ S.card * a := calc
        U.card * n ≤ (U'.card + C_a.card) * n := Nat.mul_le_mul_right n (Finset.card_union_le _ _)
        _ = U'.card * n + 2 * n := by rw [hC_acard]; ring
        _ ≤ (S \ G).card * a + G.card * a := Nat.add_le_add hU'card h2n
        _ = S.card * a := by rw [← Nat.add_mul, hsum]
      have hVcard : V.card * n ≤ S.card * b := calc
        V.card * n ≤ (V'.card + C_b.card) * n := Nat.mul_le_mul_right n (Finset.card_union_le _ _)
        _ = V'.card * n + L * n := by rw [hC_bcard]; ring
        _ ≤ (S \ G).card * b + G.card * b := Nat.add_le_add hV'card hGcoh.1
        _ = S.card * b := by rw [← Nat.add_mul, hsum]
      refine ⟨U, V, hUV, hUcard, hVcard, ?_, ?_⟩
      · intro r hr1 hr2 H hHS hHcoh
        by_cases hHG : Disjoint H G
        · have hHsub : H ⊆ S \ G := fun x hx =>
            Finset.mem_sdiff.2 ⟨hHS hx, Finset.disjoint_left.1 hHG hx⟩
          obtain ⟨i, hi, hle⟩ := hU'coh r hr1 hr2 H hHsub hHcoh
          exact ⟨i, hi, hle.trans (Finset.card_le_card
            (Finset.inter_subset_inter_left Finset.subset_union_left))⟩
        · obtain ⟨i, hiH, hiG⟩ := Finset.not_disjoint_iff.1 hHG
          refine ⟨i, hiH, ?_⟩
          have hsub_inter : C_a ⊆ A i ∩ U := by
            intro c hc
            have hcCb : c ∈ C_b := hC_asub hc
            have hcuniv := hC_bsub hcCb
            rw [Finset.mem_filter] at hcuniv
            have hAi : c ∈ A i := hcuniv.2 i hiG
            exact Finset.mem_inter.mpr ⟨hAi, Finset.mem_union_right _ hc⟩
          have hcard := Finset.card_le_card hsub_inter
          omega
      · intro r hr H hHS hHcoh
        by_cases hHG : Disjoint H G
        · have hHsub : H ⊆ S \ G := fun x hx =>
            Finset.mem_sdiff.2 ⟨hHS hx, Finset.disjoint_left.1 hHG hx⟩
          obtain ⟨i, hi, hle⟩ := hV'coh r hr H hHsub hHcoh
          exact ⟨i, hi, hle.trans (Finset.card_le_card
            (Finset.inter_subset_inter_left Finset.subset_union_left))⟩
        · obtain ⟨i, hiH, hiG⟩ := Finset.not_disjoint_iff.1 hHG
          refine ⟨i, hiH, ?_⟩
          have hsub_inter : C_b ⊆ A i ∩ V := by
            intro c hc
            have hcuniv := hC_bsub hc
            rw [Finset.mem_filter] at hcuniv
            have hAi : c ∈ A i := hcuniv.2 i hiG
            exact Finset.mem_inter.mpr ⟨hAi, Finset.mem_union_right _ hc⟩
          have hcard := Finset.card_le_card hsub_inter
          have hrL : r ≤ L := (hLmax r hr H hHS hHcoh).1
          omega

theorem ejr_two_level_pair_of_mixed_core {n m a b : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0 < n) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ m)
    (mixed : ∀ S : Finset (Fin n),
      (∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A b r G → r*a < 2*b) →
      ∃ U V : Finset (Fin m), U ⊆ V ∧ U.card*n ≤ S.card*a ∧ V.card*n ≤ S.card*b ∧
        (∀ r, 1 ≤ r → r ≤ 2 → ∀ G ⊆ S, is_ejr_cohesive_group A a r G →
          ∃ i ∈ G, r ≤ (A i ∩ U).card) ∧
        (∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A b r G → ∃ i ∈ G, r ≤ (A i ∩ V).card)) :
    ∃ U V : Finset (Fin m), U.card = a ∧ U ⊆ V ∧ is_ejr_committee A b V ∧
      ∀ r, 1 ≤ r → r ≤ 2 → ∀ G, is_ejr_cohesive_group A a r G → ∃ i ∈ G, r ≤ (A i ∩ U).card := by
  have haux := ejr_two_level_pair_of_mixed_core_aux A hn ha hab hb mixed Finset.univ
  obtain ⟨U₀, V₀, hU₀V₀, hU₀card, hV₀card, hU₀group, hV₀group⟩ := haux
  simp only [Finset.card_univ, Fintype.card_fin] at hU₀card hV₀card
  have hU₀_le : U₀.card ≤ a := by
    have : U₀.card * n ≤ a * n := by rw [Nat.mul_comm a n]; exact hU₀card
    exact Nat.le_of_mul_le_mul_right this hn
  have hV₀_le : V₀.card ≤ b := by
    have : V₀.card * n ≤ b * n := by rw [Nat.mul_comm b n]; exact hV₀card
    exact Nat.le_of_mul_le_mul_right this hn
  have hV_univ : b ≤ (Finset.univ : Finset (Fin m)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact hb
  obtain ⟨V, hV₀V, -, hVcard⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ V₀) hV₀_le hV_univ
  have hU₀_sub_V : U₀ ⊆ V := hU₀V₀.trans hV₀V
  have haV : a ≤ V.card := by rw [hVcard]; exact hab
  obtain ⟨U, hU₀U, hUV, hUcard⟩ := Finset.exists_subsuperset_card_eq hU₀_sub_V hU₀_le haV
  refine ⟨U, V, hUcard, hUV, ⟨hVcard, ?_⟩, ?_⟩
  · intro ℓ hℓ G hG
    obtain ⟨i, hiG, hle⟩ := hV₀group ℓ hℓ G (Finset.subset_univ G) hG
    refine ⟨i, hiG, hle.trans ?_⟩
    exact Finset.card_le_card (Finset.inter_subset_inter_left hV₀V)
  · intro r hr1 hr2 G hG
    obtain ⟨i, hiG, hle⟩ := hU₀group r hr1 hr2 G (Finset.subset_univ G) hG
    refine ⟨i, hiG, hle.trans ?_⟩
    exact Finset.card_le_card (Finset.inter_subset_inter_left hU₀U)
