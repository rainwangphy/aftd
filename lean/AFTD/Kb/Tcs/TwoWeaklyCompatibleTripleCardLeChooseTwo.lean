import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible

/-!
# two_weakly_compatible_triple_card_le_choose_two

Topic: combinatorics   Node: a8d940c426fa

Provenance: helper lemma. OP-3552; arXiv:2612.01710

Any 2-weakly compatible family H of triples on Fin n has cardinality at most n choose 2 = n(n-1)/2.
-/

theorem two_weakly_compatible_triple_card_le_choose_two_filter_le_three {n : ℕ}
    (H : Finset (Finset (Fin n))) (h3 : ∀ B ∈ H, B.card = 3)
    (hcompat : split_sides_two_weakly_compatible H)
    (e : Finset (Fin n)) (he : e.card = 2) :
    (H.filter (fun B => e ⊆ B)).card ≤ 3 := by
  let third_pts := (Finset.univ : Finset (Fin n)).filter (fun x => ∃ B ∈ H, e ⊆ B ∧ x ∈ B \ e)
  have h_pts_le_3 : third_pts.card ≤ 3 := by
    by_contra hc
    have h4 : 4 ≤ third_pts.card := by omega
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq h4
    obtain ⟨p, q, hpq, he_eq⟩ := Finset.card_eq_two.mp he
    have hpe : p ∈ e := by rw [he_eq]; exact Finset.mem_insert_self p {q}
    have hqe : q ∈ e := by rw [he_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
    have he_not_A : ∀ x ∈ e, x ∉ A := by
      intro x hxe hxA
      have := hAsub hxA
      rw [Finset.mem_filter] at this
      rcases this.2 with ⟨B, hB, heB, hsdiff⟩
      rw [Finset.mem_sdiff] at hsdiff
      exact hsdiff.2 hxe
    have hpA : p ∉ A := he_not_A p hpe
    have hqA : q ∉ A := he_not_A q hqe
    apply hcompat
    refine ⟨p, q, A, hpq, hpA, hqA, hAcard, ?_⟩
    intro a ha
    have haX := hAsub ha
    rw [Finset.mem_filter] at haX
    rcases haX.2 with ⟨B, hB, heB, hsdiff⟩
    have hpB : p ∈ B := heB hpe
    have hqB : q ∈ B := heB hqe
    refine ⟨B, hB, iff_of_true hpB hqB, ?_⟩
    intro b hb
    simp only [hpB, iff_true]
    have hcardB : B.card = 3 := h3 B hB
    have hsdiff_card : (B \ e).card = 1 := by
      rw [Finset.card_sdiff_of_subset heB, hcardB, he]
    have hBa : B \ e = {a} := by
      rw [Finset.card_eq_one] at hsdiff_card
      rcases hsdiff_card with ⟨x, hx⟩
      rw [hx, Finset.mem_singleton] at hsdiff
      rw [hx, hsdiff]
    have hB_eq : B = e ∪ {a} := by
      rw [← hBa]
      exact (Finset.union_sdiff_of_subset heB).symm
    rw [hB_eq, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro (hbe | rfl)
      · exact False.elim (he_not_A b hbe hb)
      · rfl
    · rintro rfl
      right
      rfl
  have h_sub : H.filter (fun B => e ⊆ B) ⊆ third_pts.image (fun x => e ∪ {x}) := by
    intro B hB
    rw [Finset.mem_filter] at hB
    have hcardB : B.card = 3 := h3 B hB.1
    have hsdiff_card : (B \ e).card = 1 := by
      rw [Finset.card_sdiff_of_subset hB.2, hcardB, he]
    rw [Finset.card_eq_one] at hsdiff_card
    rcases hsdiff_card with ⟨x, hx⟩
    have hx_in : x ∈ B \ e := by rw [hx]; exact Finset.mem_singleton_self x
    have hx_pts : x ∈ third_pts := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ x, ⟨B, hB.1, hB.2, hx_in⟩⟩
    rw [Finset.mem_image]
    refine ⟨x, hx_pts, ?_⟩
    have : B = e ∪ (B \ e) := (Finset.union_sdiff_of_subset hB.2).symm
    rw [this, hx]
  exact (Finset.card_le_card h_sub).trans (Finset.card_image_le.trans h_pts_le_3)

/-- Any 2-weakly compatible family of triples has cardinality at most n choose 2. -/
theorem two_weakly_compatible_triple_card_le_choose_two {n : ℕ}
    (H : Finset (Finset (Fin n))) (h3 : ∀ B ∈ H, B.card = 3)
    (hcompat : split_sides_two_weakly_compatible H) :
    H.card ≤ n.choose 2 := by
  let P := (Finset.univ : Finset (Fin n)).powersetCard 2
  have h_filter_P (B : Finset (Fin n)) : P.filter (fun e => e ⊆ B) = B.powersetCard 2 := by
    ext e
    rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powersetCard]
    simp [Finset.subset_univ]
    tauto
  have h_sum_left : ∑ B ∈ H, ∑ e ∈ P, (if e ⊆ B then 1 else 0) = H.card * 3 := by
    have h_inner (B : Finset (Fin n)) (hB : B ∈ H) :
        ∑ e ∈ P, (if e ⊆ B then 1 else 0) = 3 := by
      rw [Finset.sum_boole, h_filter_P, Finset.card_powersetCard, h3 B hB]
      rfl
    have h1 := Finset.sum_congr rfl h_inner
    have h2 : (∑ x ∈ H, 3) = H.card * 3 := by exact Finset.sum_const 3
    exact h1.trans h2
  have h_sum_right : ∑ e ∈ P, ∑ B ∈ H, (if e ⊆ B then 1 else 0) ≤ (n.choose 2) * 3 := by
    have h_inner (e : Finset (Fin n)) (he : e ∈ P) :
        ∑ B ∈ H, (if e ⊆ B then 1 else 0) ≤ 3 := by
      rw [Finset.sum_boole]
      rw [Finset.mem_powersetCard] at he
      exact two_weakly_compatible_triple_card_le_choose_two_filter_le_three H h3 hcompat e he.2
    have h_le := Finset.sum_le_sum h_inner
    have h_P_card : P.card = n.choose 2 := by
      rw [Finset.card_powersetCard, Finset.card_fin]
    have h2 : (∑ x ∈ P, 3) = P.card * 3 := by exact Finset.sum_const 3
    rw [h2, h_P_card] at h_le
    exact h_le
  rw [Finset.sum_comm] at h_sum_left
  rw [h_sum_left] at h_sum_right
  omega
