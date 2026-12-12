import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneBipartiteCubicSideSharpEdgeBound

/-!
# two_direct_parallel_terminal_pinned_reservation

Topic: graphs   Node: 4183061c7b35

Provenance: helper lemma.

In a terminal incidence system with two parallel direct edges between a and b, the endpoints can be pinned on opposite sides while matching all their incident leaves and giving every other center at most two mismatched leaves.
-/

theorem two_direct_parallel_terminal_pinned_reservation {H L : Type*} [DecidableEq H] [DecidableEq L] (C : Finset H) (N : H → Finset L) (a b : H) (ab : a ≠ b) (ac : a ∈ C) (bc : b ∈ C) (loc : ∀ S ⊆ C, 2 ≤ S.card → 3 * (∑ i ∈ S, (N i).card) + 14 * (if a ∈ S ∧ b ∈ S then 1 else 0) < 3 * (S.biUnion N).card + 15 * (S.card - 1)) : ImmuneReserve2092.pinned C N a b 0 := by
  open Finset ImmuneReserve2092 in
  have hall : ∀ S ⊆ C, ∑ i ∈ S, quotaAt N a b 0 i ≤ (S.biUnion N).card := by
    intro S sc
    let D := S.filter (fun i => 0 < quotaAt N a b 0 i)
    have hsub : D ⊆ S := filter_subset _ S
    have hsum_eq : ∑ i ∈ S, quotaAt N a b 0 i = ∑ i ∈ D, quotaAt N a b 0 i := by
      rw [sum_subset hsub]
      intro i hi hiD
      have : ¬ (0 < quotaAt N a b 0 i) := fun hpos => hiD (mem_filter.mpr ⟨hi, hpos⟩)
      omega
    have hbiUnion : (D.biUnion N).card ≤ (S.biUnion N).card :=
      card_le_card (biUnion_subset_biUnion_of_subset_left N hsub)
    have hD_le : ∑ i ∈ D, quotaAt N a b 0 i ≤ (D.biUnion N).card := by
      by_cases hD_few : D.card ≤ 1
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hD_few with h0 | h1
        · rw [card_eq_zero.mp h0]
          simp
        · obtain ⟨u, hu⟩ := card_eq_one.mp h1
          rw [hu, sum_singleton, singleton_biUnion]
          unfold quotaAt allowance
          split_ifs <;> omega
      · have hD_card : 2 ≤ D.card := by omega
        have hD_sub_C : D ⊆ C := hsub.trans sc
        have hloc := loc D hD_sub_C hD_card
        have hD_pos : ∀ i ∈ D, 0 < quotaAt N a b 0 i := fun i hi => (mem_filter.mp hi).2
        let X := D.filter (fun i => i = a ∨ i = b)
        have e : ∀ i ∈ D, quotaAt N a b 0 i + 5 = (N i).card + (if i = a ∨ i = b then 5 else 0) := by
          intro i hi
          have hpos := hD_pos i hi
          unfold quotaAt allowance at *
          split_ifs at hpos ⊢ <;> omega
        have hsum := Finset.sum_congr rfl e
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul] at hsum
        rw [Finset.sum_add_distrib] at hsum
        have h_filter : (∑ x ∈ D, if x = a ∨ x = b then 5 else 0) = X.card * 5 := by
          rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul]
        rw [h_filter] at hsum
        have hsub_ab : X ⊆ {a, b} := by
          intro x hx
          have hx' := mem_filter.mp hx
          rw [mem_insert, mem_singleton]
          exact hx'.2
        by_cases h_both : a ∈ D ∧ b ∈ D
        · have haX : a ∈ X := mem_filter.mpr ⟨h_both.1, Or.inl rfl⟩
          have hbX : b ∈ X := mem_filter.mpr ⟨h_both.2, Or.inr rfl⟩
          have hsub2 : {a, b} ⊆ X := by
            intro x hx
            rw [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have h1 := card_le_card hsub_ab
          have h2 := card_le_card hsub2
          rw [card_pair ab] at h1 h2
          have hX_card : X.card = 2 := by omega
          simp only [h_both, and_self, ite_true] at hloc
          omega
        · have hX_card : X.card ≤ 1 := by
            by_cases ha : a ∈ D
            · have hb : b ∉ D := fun hb => h_both ⟨ha, hb⟩
              have hsub_a : X ⊆ {a} := by
                intro x hx
                have hx' := mem_filter.mp hx
                rw [mem_singleton]
                rcases hx'.2 with rfl | rfl
                · rfl
                · exfalso; exact hb hx'.1
              have hcard := card_le_card hsub_a
              rw [card_singleton] at hcard
              exact hcard
            · have hsub_b : X ⊆ {b} := by
                intro x hx
                have hx' := mem_filter.mp hx
                rw [mem_singleton]
                rcases hx'.2 with rfl | rfl
                · exfalso; exact ha hx'.1
                · rfl
              have hcard := card_le_card hsub_b
              rw [card_singleton] at hcard
              exact hcard
          simp only [h_both, ite_false] at hloc
          omega
    exact hsum_eq.symm ▸ hD_le.trans hbiUnion
  obtain ⟨P, owned, dis⟩ := ImmuneReserve2092.reserve C N (ImmuneReserve2092.quotaAt N a b 0) hall
  exact ImmuneReserve2092.pinned_reserved C N P a b 0 ab owned dis
