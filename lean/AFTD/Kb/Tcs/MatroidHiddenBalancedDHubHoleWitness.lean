import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidIndepQueryTree
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# matroid_hidden_balanced_d_hub_hole_witness

Topic: algorithms   Node: abc7f42197d3

Provenance: helper lemma. Balanced supplied-anchor hidden-class model for OP-1998 (arXiv:2611.23624); experiment 46376.

For k,d≥2 and n=kd rows, fix any set H of d hub rows. If a partial k-coloring has a hole, there is a set Q of exactly 2d−1 rows meeting H that contains every row of two distinct colors. Consequently the fixed raw queries containing all anchors and every such Q accept every positive assignment with d rows per color and reject every assignment with a hole.
-/

lemma matroid_hidden_balanced_finset_extend_card {α : Type*} [DecidableEq α] [Fintype α] (S : Finset α) (m : ℕ)
    (h1 : S.card ≤ m) (h2 : m ≤ Fintype.card α) :
    ∃ Q : Finset α, S ⊆ Q ∧ Q.card = m := by
  have hdiff : m - S.card ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  obtain ⟨t, ht1, ht2⟩ := Finset.exists_subset_card_eq hdiff
  refine ⟨S ∪ t, Finset.subset_union_left, ?_⟩
  have hdisj : Disjoint S t := by
    rw [Finset.disjoint_iff_ne]
    intro x hx y hy
    have := ht1 hy
    rw [Finset.mem_sdiff] at this
    rintro rfl
    exact this.2 hx
  rw [Finset.card_union_of_disjoint hdisj, ht2]
  omega

lemma matroid_hidden_balanced_card_none_add_sum_some (k d : ℕ) (g : Fin (k*d) → Option (Fin k)) :
    ((Finset.univ : Finset (Fin (k*d))).filter (fun x => g x = none)).card +
    ∑ c : Fin k, ((Finset.univ : Finset (Fin (k*d))).filter (fun x => g x = some c)).card = k * d := by
  have hsum := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin (k*d))) (Finset.univ.image some) g
  have hsum_rewrite : ∑ c : Fin k, ((Finset.univ : Finset (Fin (k*d))).filter (fun x => g x = some c)).card =
      ∑ opt ∈ (Finset.univ.image some : Finset (Option (Fin k))), ((Finset.univ : Finset (Fin (k*d))).filter (fun x => g x = opt)).card := by
    rw [Finset.sum_image (by intros x _ y _ h; injection h)]
  rw [hsum_rewrite, hsum]
  have hdisj : Disjoint ((Finset.univ : Finset (Fin (k*d))).filter (fun x => g x = none))
      ((Finset.univ : Finset (Fin (k*d))).filter (fun x => g x ∈ (Finset.univ.image some : Finset (Option (Fin k))))) := by
    rw [Finset.disjoint_iff_ne]
    intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    rw [Finset.mem_image] at hy
    obtain ⟨-, c, -, hc⟩ := hy
    rintro rfl
    rw [hx.2] at hc
    contradiction
  have hunion : ((Finset.univ : Finset (Fin (k*d))).filter (fun x => g x = none)) ∪
      ((Finset.univ : Finset (Fin (k*d))).filter (fun x => g x ∈ (Finset.univ.image some : Finset (Option (Fin k))))) = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    cases g x <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

lemma matroid_hidden_balanced_min_pair (k : ℕ) (hk : 2 ≤ k) (f : Fin k → ℕ) :
    ∃ a b : Fin k, a ≠ b ∧ (∀ c, f a ≤ f c) ∧ (∀ c, c ≠ a → f b ≤ f c) := by
  have huniv : (Finset.univ : Finset (Fin k)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ f huniv
  have hsub : ((Finset.univ : Finset (Fin k)).erase a).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finset.erase_eq_empty_iff]
    intro h
    cases h with
    | inl h =>
      have : (Finset.univ : Finset (Fin k)).card = 0 := by rw [h, Finset.card_empty]
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    | inr h =>
      have : (Finset.univ : Finset (Fin k)).card = 1 := by rw [h, Finset.card_singleton]
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
  obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image ((Finset.univ : Finset (Fin k)).erase a) f hsub
  rw [Finset.mem_erase] at hb
  refine ⟨a, b, hb.1.symm, fun c => ha c (Finset.mem_univ c), fun c hc => ?_⟩
  exact hbmin c (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩)

lemma matroid_hidden_balanced_sum_two_min_le (k d : ℕ) (hk : 2 ≤ k) (f : Fin k → ℕ)
    (a b : Fin k) (hab : a ≠ b)
    (ha : ∀ c, f a ≤ f c) (hb : ∀ c, c ≠ a → f b ≤ f c)
    (hsum : ∑ c : Fin k, f c ≤ k * d - 1) :
    f a + f b ≤ 2 * d - 1 := by
  by_contra! h
  have hfb : d ≤ f b := by
    have : 2 * d ≤ 2 * f b := by
      have : f a ≤ f b := ha b
      omega
    omega
  have hcard : ((Finset.univ.erase a).erase b : Finset (Fin k)).card = k - 2 := by
    have hbmem : b ∈ (Finset.univ : Finset (Fin k)).erase a := by
      rw [Finset.mem_erase]
      exact ⟨hab.symm, Finset.mem_univ b⟩
    rw [Finset.card_erase_of_mem hbmem, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    omega
  have hrest : (k - 2) * d ≤ ∑ c ∈ (Finset.univ.erase a).erase b, f c := by
    have hle : ∀ c ∈ (Finset.univ.erase a).erase b, d ≤ f c := by
      intro c hc
      rw [Finset.mem_erase, Finset.mem_erase] at hc
      exact le_trans hfb (hb c hc.2.1)
    have := Finset.sum_le_sum hle
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at this
    exact this
  have hsplit1 : ∑ c : Fin k, f c = f a + ∑ c ∈ Finset.univ.erase a, f c := by
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ a)]
    exact Finset.sum_insert (by simp)
  have hbmem : b ∈ (Finset.univ : Finset (Fin k)).erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hsplit2 : ∑ c ∈ Finset.univ.erase a, f c = f b + ∑ c ∈ (Finset.univ.erase a).erase b, f c := by
    conv_lhs => rw [← Finset.insert_erase hbmem]
    exact Finset.sum_insert (by simp)
  rw [hsplit1, hsplit2] at hsum
  have hdistrib : k * d = 2 * d + (k - 2) * d := by
    have : k = 2 + (k - 2) := by omega
    nth_rewrite 1 [this]
    rw [add_mul]
  omega

lemma matroid_hidden_balanced_sum_with_third_le (k d : ℕ) (hk : 2 ≤ k) (f : Fin k → ℕ)
    (a b : Fin k) (hab : a ≠ b)
    (ha : ∀ c, f a ≤ f c) (hb : ∀ c, c ≠ a → f b ≤ f c)
    (hsum : ∑ c : Fin k, f c ≤ k * d - 1)
    (heq : f a + f b = 2 * d - 1)
    (c : Fin k) (hca : c ≠ a) :
    f a + f c ≤ 2 * d - 1 := by
  by_cases hcb : c = b
  · rw [hcb, heq]
  have hfb : d ≤ f b := by
    have : 2 * d - 1 ≤ 2 * f b := by
      have : f a ≤ f b := ha b
      omega
    omega
  have hfa : f a ≤ d - 1 := by omega
  have hcard : ((Finset.univ.erase a).erase b : Finset (Fin k)).card = k - 2 := by
    have hbmem : b ∈ (Finset.univ : Finset (Fin k)).erase a := by
      rw [Finset.mem_erase]
      exact ⟨hab.symm, Finset.mem_univ b⟩
    rw [Finset.card_erase_of_mem hbmem, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    omega
  have hsplit1 : ∑ x : Fin k, f x = f a + ∑ x ∈ Finset.univ.erase a, f x := by
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ a)]
    exact Finset.sum_insert (by simp)
  have hbmem : b ∈ (Finset.univ : Finset (Fin k)).erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hsplit2 : ∑ x ∈ Finset.univ.erase a, f x = f b + ∑ x ∈ (Finset.univ.erase a).erase b, f x := by
    conv_lhs => rw [← Finset.insert_erase hbmem]
    exact Finset.sum_insert (by simp)
  have hrest : ∑ x ∈ (Finset.univ.erase a).erase b, f x ≤ (k - 2) * d := by
    rw [hsplit1, hsplit2] at hsum
    rw [← add_assoc, heq] at hsum
    have hdistrib : k * d = 2 * d + (k - 2) * d := by
      have : k = 2 + (k - 2) := by omega
      nth_rewrite 1 [this]
      rw [add_mul]
    omega
  have hcmem : c ∈ (Finset.univ.erase a).erase b := by
    rw [Finset.mem_erase, Finset.mem_erase]
    exact ⟨hcb, hca, Finset.mem_univ c⟩
  have hrest2 : f c + (k - 3) * d ≤ ∑ x ∈ (Finset.univ.erase a).erase b, f x := by
    rw [← Finset.insert_erase hcmem, Finset.sum_insert (by simp)]
    have hcard3 : (((Finset.univ.erase a).erase b).erase c).card = k - 3 := by
      rw [Finset.card_erase_of_mem hcmem, hcard]
      omega
    have hle : ∀ x ∈ ((Finset.univ.erase a).erase b).erase c, d ≤ f x := by
      intro x hx
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hx
      exact le_trans hfb (hb x hx.2.2.1)
    have := Finset.sum_le_sum hle
    rw [Finset.sum_const, nsmul_eq_mul, hcard3] at this
    linarith
  have hdistrib2 : (k - 2) * d = d + (k - 3) * d := by
    have : k - 2 = 1 + (k - 3) := by
      have := Finset.card_pos.mpr ⟨c, hcmem⟩
      rw [hcard] at this
      omega
    nth_rewrite 1 [this]
    rw [add_mul, one_mul]
  omega

theorem matroid_hidden_balanced_d_hub_hole_witness
    (k d : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d)
    (H : Finset (Fin (k*d))) (hH : H.card=d)
    (g : Fin (k*d) → Option (Fin k)) (hole : ∃ x, g x=none) :
    ∃ Q : Finset (Fin (k*d)), Q.card=2*d-1 ∧ (Q ∩ H).Nonempty ∧
      ∃ a b : Fin k, a ≠ b ∧
        (∀ x, g x=some a → x ∈ Q) ∧ (∀ x, g x=some b → x ∈ Q) := by
  let C (c : Fin k) : Finset (Fin (k*d)) := (Finset.univ : Finset (Fin (k*d))).filter (fun x => g x = some c)
  let f (c : Fin k) : ℕ := (C c).card
  have hpart := matroid_hidden_balanced_card_none_add_sum_some k d g
  have hsum_le : ∑ c : Fin k, f c ≤ k * d - 1 := by
    obtain ⟨x0, hx0⟩ := hole
    have hnone : 1 ≤ ((Finset.univ : Finset (Fin (k*d))).filter (fun x => g x = none)).card := by
      rw [← Finset.card_singleton x0]
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_singleton] at hx
      subst hx
      simp [hx0]
    have hpart_eq : ((Finset.univ : Finset (Fin (k*d))).filter (fun x => g x = none)).card + ∑ c : Fin k, f c = k * d := hpart
    omega
  obtain ⟨a, b, hab, ha, hb⟩ := matroid_hidden_balanced_min_pair k hk f
  have hle : f a + f b ≤ 2 * d - 1 :=
    matroid_hidden_balanced_sum_two_min_le k d hk f a b hab ha hb hsum_le
  have hdisj_ab : Disjoint (C a) (C b) := by
    rw [Finset.disjoint_iff_ne]
    intro x hx y hy
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rintro rfl
    rw [hx] at hy
    injection hy with h
    exact hab h
  have hcard_ab : (C a ∪ C b).card = f a + f b := by
    rw [Finset.card_union_of_disjoint hdisj_ab]
  have h_bound : 2 * d - 1 ≤ Fintype.card (Fin (k*d)) := by
    rw [Fintype.card_fin]
    have : 2 * d ≤ k * d := by nlinarith
    omega
  have hH_nonempty : H.Nonempty := by
    rw [← Finset.card_pos, hH]
    omega
  by_cases hcase : f a + f b ≤ 2 * d - 2
  · obtain ⟨h, hh⟩ := hH_nonempty
    let S := C a ∪ C b ∪ {h}
    have hS_card : S.card ≤ 2 * d - 1 := by
      have h1 : S = insert h (C a ∪ C b) := Finset.union_singleton h (C a ∪ C b)
      rw [h1]
      have h2 := Finset.card_insert_le h (C a ∪ C b)
      rw [hcard_ab] at h2
      omega
    obtain ⟨Q, hSQ, hQcard⟩ := matroid_hidden_balanced_finset_extend_card S (2 * d - 1) hS_card h_bound
    refine ⟨Q, hQcard, ?_, a, b, hab, ?_, ?_⟩
    · refine ⟨h, ?_⟩
      rw [Finset.mem_inter]
      refine ⟨hSQ ?_, hh⟩
      simp [S]
    · intro x hx
      apply hSQ
      have hxCa : x ∈ C a := by simp [C, hx]
      simp [S, hxCa]
    · intro x hx
      apply hSQ
      have hxCb : x ∈ C b := by simp [C, hx]
      simp [S, hxCb]
  · have heq : f a + f b = 2 * d - 1 := by omega
    have hcolored_H : ∃ h ∈ H, g h ≠ none := by
      by_contra! hc
      have hHsub : H ⊆ (Finset.univ : Finset (Fin (k*d))).filter (fun x => g x = none) := by
        intro x hx
        simp [hc x hx]
      have hHcard := Finset.card_le_card hHsub
      have hfb : d ≤ f b := by
        have : 2 * d - 1 ≤ 2 * f b := by
          have : f a ≤ f b := ha b
          omega
        omega
      have hcard : ((Finset.univ.erase a).erase b : Finset (Fin k)).card = k - 2 := by
        have hbmem : b ∈ (Finset.univ : Finset (Fin k)).erase a := by
          rw [Finset.mem_erase]
          exact ⟨hab.symm, Finset.mem_univ b⟩
        rw [Finset.card_erase_of_mem hbmem, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
        omega
      have hrest : (k - 2) * d ≤ ∑ c ∈ (Finset.univ.erase a).erase b, f c := by
        have hle2 : ∀ c ∈ (Finset.univ.erase a).erase b, d ≤ f c := by
          intro c hc2
          rw [Finset.mem_erase, Finset.mem_erase] at hc2
          exact le_trans hfb (hb c hc2.2.1)
        have := Finset.sum_le_sum hle2
        rw [Finset.sum_const, nsmul_eq_mul, hcard] at this
        exact this
      have hsplit1 : ∑ c : Fin k, f c = f a + ∑ c ∈ Finset.univ.erase a, f c := by
        conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ a)]
        exact Finset.sum_insert (by simp)
      have hbmem : b ∈ (Finset.univ : Finset (Fin k)).erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      have hsplit2 : ∑ c ∈ Finset.univ.erase a, f c = f b + ∑ c ∈ (Finset.univ.erase a).erase b, f c := by
        conv_lhs => rw [← Finset.insert_erase hbmem]
        exact Finset.sum_insert (by simp)
      have hdistrib : k * d = 2 * d + (k - 2) * d := by
        have : k = 2 + (k - 2) := by omega
        nth_rewrite 1 [this]
        rw [add_mul]
      have hpart_eq : ((Finset.univ : Finset (Fin (k*d))).filter (fun x => g x = none)).card + ∑ c : Fin k, f c = k * d := hpart
      rw [hsplit1, hsplit2] at hpart_eq
      rw [← add_assoc (f a), heq] at hpart_eq
      omega
    obtain ⟨h, hhH, hgh⟩ := hcolored_H
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists.mp hgh
    have hc_eq : g h = some c := hc.symm
    by_cases hca : c = a
    · let S := C a ∪ C b
      have hScard : S.card ≤ 2 * d - 1 := by rw [hcard_ab, heq]
      obtain ⟨Q, hSQ, hQcard⟩ := matroid_hidden_balanced_finset_extend_card S (2 * d - 1) hScard h_bound
      refine ⟨Q, hQcard, ?_, a, b, hab, ?_, ?_⟩
      · refine ⟨h, ?_⟩
        rw [Finset.mem_inter]
        refine ⟨hSQ ?_, hhH⟩
        apply Finset.subset_union_left
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, hc_eq, hca]
      · intro x hx
        apply hSQ (Finset.subset_union_left _)
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, hx]
      · intro x hx
        apply hSQ (Finset.subset_union_right _)
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, hx]
    · have hle_ac : f a + f c ≤ 2 * d - 1 :=
        matroid_hidden_balanced_sum_with_third_le k d hk f a b hab ha hb hsum_le heq c hca
      have hdisj_ac : Disjoint (C a) (C c) := by
        rw [Finset.disjoint_iff_ne]
        intro x hx y hy
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        rintro rfl
        rw [hx] at hy
        injection hy with heq_col
        exact hca heq_col.symm
      let S := C a ∪ C c
      have hScard : S.card ≤ 2 * d - 1 := by
        rw [Finset.card_union_of_disjoint hdisj_ac]
        exact hle_ac
      obtain ⟨Q, hSQ, hQcard⟩ := matroid_hidden_balanced_finset_extend_card S (2 * d - 1) hScard h_bound
      refine ⟨Q, hQcard, ?_, a, c, Ne.symm hca, ?_, ?_⟩
      · refine ⟨h, ?_⟩
        rw [Finset.mem_inter]
        refine ⟨hSQ ?_, hhH⟩
        apply Finset.subset_union_right
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, hc_eq]
      · intro x hx
        apply hSQ (Finset.subset_union_left _)
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, hx]
      · intro x hx
        apply hSQ (Finset.subset_union_right _)
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, hx]
