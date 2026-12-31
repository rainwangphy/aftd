import AFTD.Prelude
import AFTD.Kb.Tcs.ExistsPairInjectiveOnBoth

/-!
# exists_witness_sets_overlap_bound

Topic: graphs   Node: 1e79d2a35e07

Provenance: helper lemma. arXiv:2612.46373 Lemma 2.4 (proof step)

Let s be a finite set, let r ≥ 2 be an integer, and let f, g : α → β be functions such that the image under each of s has cardinality at least min(|s|, r). There exist subsets A, B ⊆ s such that |A| = min(|s|, r), |B| = min(|s|, r), f is injective on A, g is injective on B, |A ∪ B| ≤ 2 * r - 2, and if r = 2 then A = B.
-/

lemma exists_witness_sets_overlap_bound_subset_injOn
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → β) (x y : α)
    (hx : x ∈ s) (hy : y ∈ s) (hxy : f x ≠ f y) :
    ∀ n : ℕ, 2 + n ≤ (s.image f).card →
    ∃ A : Finset α, A ⊆ s ∧ x ∈ A ∧ y ∈ A ∧ A.card = 2 + n ∧
      ∀ u ∈ A, ∀ v ∈ A, f u = f v → u = v := by
  have hne : x ≠ y := by
    rintro rfl
    exact hxy rfl
  intro n
  induction' n with n ih
  · intro _
    refine ⟨{x, y}, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · simp
    · simp
    · simp [hne]
    · intro u hu v hv hfeq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rfl
      · exact False.elim (hxy hfeq)
      · exact False.elim (hxy hfeq.symm)
      · rfl
  · intro h_card
    have h_card_prev : 2 + n ≤ (s.image f).card := by omega
    obtain ⟨A, hAs, hxA, hyA, hAcard, hAinj⟩ := ih h_card_prev
    have h_injOn : Set.InjOn f (A : Set α) := fun u hu v hv => hAinj u hu v hv
    have h_image_card : (A.image f).card = A.card := Finset.card_image_of_injOn h_injOn
    have h_lt : (A.image f).card < (s.image f).card := by
      rw [h_image_card, hAcard]
      omega
    obtain ⟨b, hb_im, hb_not⟩ := Finset.exists_mem_notMem_of_card_lt_card h_lt
    rw [Finset.mem_image] at hb_im
    obtain ⟨z, hzs, rfl⟩ := hb_im
    have hznA : z ∉ A := by
      intro hzA
      apply hb_not
      rw [Finset.mem_image]
      exact ⟨z, hzA, rfl⟩
    refine ⟨insert z A, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rw [Finset.mem_insert] at hw
      rcases hw with rfl | hwA
      · exact hzs
      · exact hAs hwA
    · rw [Finset.mem_insert]
      right
      exact hxA
    · rw [Finset.mem_insert]
      right
      exact hyA
    · rw [Finset.card_insert_of_notMem hznA, hAcard]
      omega
    · intro u hu v hv hfeq
      rw [Finset.mem_insert] at hu hv
      rcases hu with rfl | huA <;> rcases hv with rfl | hvA
      · rfl
      · exfalso
        apply hb_not
        rw [Finset.mem_image]
        exact ⟨v, hvA, hfeq.symm⟩
      · exfalso
        apply hb_not
        rw [Finset.mem_image]
        exact ⟨u, huA, hfeq⟩
      · exact hAinj u huA v hvA hfeq

/-- Local witness sets of size min(|s|, r) on which two colorings are injective have union at most 2r - 2 and coincide when r = 2. -/
lemma exists_witness_sets_overlap_bound
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f g : α → β) (r : ℕ) (hr : 2 ≤ r)
    (hf : min s.card r ≤ (s.image f).card)
    (hg : min s.card r ≤ (s.image g).card) :
    ∃ A B : Finset α,
      A ⊆ s ∧ B ⊆ s ∧
      A.card = min s.card r ∧ B.card = min s.card r ∧
      (∀ u ∈ A, ∀ v ∈ A, f u = f v → u = v) ∧
      (∀ u ∈ B, ∀ v ∈ B, g u = g v → u = v) ∧
      (A ∪ B).card ≤ 2 * r - 2 ∧
      (r = 2 → A = B) := by
  by_cases hs : s.card ≤ r
  · use s, s
    refine ⟨Finset.Subset.rfl, Finset.Subset.rfl, ?_, ?_, ?_, ?_, ?_, fun _ => rfl⟩
    · rw [min_eq_left hs]
    · rw [min_eq_left hs]
    · rw [min_eq_left hs] at hf
      have h_eq : (s.image f).card = s.card := le_antisymm Finset.card_image_le hf
      intro u hu v hv hfv
      exact Finset.injOn_of_card_image_eq h_eq hu hv hfv
    · rw [min_eq_left hs] at hg
      have h_eq : (s.image g).card = s.card := le_antisymm Finset.card_image_le hg
      intro u hu v hv hgv
      exact Finset.injOn_of_card_image_eq h_eq hu hv hgv
    · rw [Finset.union_idempotent]
      omega
  · have hsr : r < s.card := not_le.mp hs
    have hmin : min s.card r = r := min_eq_right (le_of_lt hsr)
    rw [hmin] at hf hg
    have hf2 : 2 ≤ (s.image f).card := le_trans hr hf
    have hg2 : 2 ≤ (s.image g).card := le_trans hr hg
    obtain ⟨x, y, hx, hy, hxy, hfx, hgx⟩ := exists_pair_injective_on_both s f g hf2 hg2
    have hr_decomp : 2 + (r - 2) = r := by omega
    have hf_decomp : 2 + (r - 2) ≤ (s.image f).card := by omega
    have hg_decomp : 2 + (r - 2) ≤ (s.image g).card := by omega
    obtain ⟨A, hAs, hxA, hyA, hAcard, hAinj⟩ :=
      exists_witness_sets_overlap_bound_subset_injOn s f x y hx hy hfx (r - 2) hf_decomp
    obtain ⟨B, hBs, hxB, hyB, hBcard, hBinj⟩ :=
      exists_witness_sets_overlap_bound_subset_injOn s g x y hx hy hgx (r - 2) hg_decomp
    rw [hr_decomp] at hAcard hBcard
    use A, B
    refine ⟨hAs, hBs, ?_, ?_, hAinj, hBinj, ?_, ?_⟩
    · rw [hmin, hAcard]
    · rw [hmin, hBcard]
    · have h_sub : {x, y} ⊆ A ∩ B := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hxA, hxB⟩
        · exact Finset.mem_inter.mpr ⟨hyA, hyB⟩
      have h_card_xy : ({x, y} : Finset α).card = 2 := Finset.card_pair hxy
      have h_inter_ge : 2 ≤ (A ∩ B).card := by
        rw [← h_card_xy]
        exact Finset.card_le_card h_sub
      have h_union := Finset.card_union_add_card_inter A B
      omega
    · intro hr2
      subst hr2
      have h_subA : {x, y} ⊆ A := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have h_subB : {x, y} ⊆ B := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have h_xy_card : ({x, y} : Finset α).card = 2 := Finset.card_pair hxy
      have hA_eq : ({x, y} : Finset α) = A := by
        apply Finset.eq_of_subset_of_card_le h_subA
        rw [h_xy_card, hAcard]
      have hB_eq : ({x, y} : Finset α) = B := by
        apply Finset.eq_of_subset_of_card_le h_subB
        rw [h_xy_card, hBcard]
      rw [← hA_eq, ← hB_eq]
