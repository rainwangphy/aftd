import AFTD.Prelude

/-!
# card_le_two_pow_of_distinguishes

Topic: combinatorics   Node: 3b317f9c6cf3

Provenance: helper lemma. arXiv:2612.16887, Section 2

If S is a finite set such that the restriction map A ↦ A ∩ S is injective on a family F of finite sets (that is, for all A, B ∈ F, A ∩ S = B ∩ S implies A = B), then |F| ≤ 2^|S|.
-/

/-- Any family distinguished by a subset S has cardinality at most 2^|S|. -/
theorem card_le_two_pow_of_distinguishes {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (S : Finset α)
    (hdist : ∀ A ∈ F, ∀ B ∈ F, A ∩ S = B ∩ S → A = B) :
    F.card ≤ 2 ^ S.card := by
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn (fun A => A ∩ S)
  · intro A hA
    rw [Finset.mem_coe, Finset.mem_powerset]
    exact Finset.inter_subset_right
  · intro A hA B hB hEq
    exact hdist A (Finset.mem_coe.mp hA) B (Finset.mem_coe.mp hB) hEq
