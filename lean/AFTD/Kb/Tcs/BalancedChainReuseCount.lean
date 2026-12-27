import AFTD.Prelude

/-!
# balanced_chain_reuse_count

Topic: combinatorics   Node: 79a41b2bd4e8

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

Summing the sizes of the parts of a family whose integer weight meets a specified triple of spaced ranks over h consecutive starting offsets and M blocks costs at most 3M times the family size.
-/

open Classical Finset in
set_option maxHeartbeats 1600000 in
theorem balanced_chain_reuse_count {α : Type} [DecidableEq α]
    (E : Finset α) (w : α → ℕ) (L M h b : ℕ) :
    (∑ r ∈ range h, ∑ j ∈ range M,
      (E.filter (fun e => ∃ i : ℕ, w e = b+r+(3*j+i)*L ∧ i ≤ 2)).card) ≤ M*(3*E.card) := by
  classical
  rw [sum_comm]
  calc
    _ ≤ ∑ _j ∈ range M, (3*E.card) := by
      apply sum_le_sum
      intro j _
      simp only [card_filter]
      rw [sum_comm]
      have each (e) (_ : e ∈ E) :
          (∑ r ∈ range h, if ∃ i : ℕ, w e = b+r+(3*j+i)*L ∧ i ≤ 2 then 1 else 0) ≤ (3 : ℕ) := by
        let f := fun i => w e - (b+(3*j+i)*L)
        rw [← Finset.card_filter]
        apply le_trans _ ((card_image_le (s := range 3) (f := f)).trans (card_range 3).le)
        apply card_le_card
        intro r hr
        obtain ⟨i,we,hi⟩ := (mem_filter.mp hr).2
        refine mem_image.mpr ⟨i,mem_range.mpr (by omega),?_⟩
        unfold f
        omega
      apply (sum_le_sum each).trans
      simp [mul_comm]
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]
