import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# two_direct_terminal_critical_sets_have_at_most_one_bridge

Topic: graphs   Node: 73c862d3ee65

Provenance: helper lemma.

Two opposite-pinning critical subsets can share at most one leaf across their exclusive sides without meeting their intersection, and none if the intersection has at least two centers.
-/

open scoped Classical in
theorem two_direct_terminal_critical_sets_have_at_most_one_bridge {H L : Type} [DecidableEq H] [DecidableEq L] (C A B : Finset H) (N : H → Finset L) (a b c d : H) (ac : a ∈ C) (bc : b ∈ C) (cc : c ∈ C) (dc : d ∈ C) (ab : a ≠ b) (cd : c ≠ d) (Asub : A ⊆ C) (Bsub : B ⊆ C) (aA : a ∈ A) (bA : b ∈ A) (cB : c ∈ B) (dB : d ∈ B) (splitA : (c ∈ A ∧ d ∉ A) ∨ (d ∈ A ∧ c ∉ A)) (splitB : (a ∈ B ∧ b ∉ B) ∨ (b ∈ B ∧ a ∉ B)) (manyI : 1 ≤ (A ∩ B).card) (criticalA : (∑ i ∈ A, (N i).card) + 3 = (A.biUnion N).card + 5 * (A.card - 1)) (criticalB : (∑ i ∈ B, (N i).card) + 3 = (B.biUnion N).card + 5 * (B.card - 1)) (terminal : ∀ S ⊆ C, 2 ≤ S.card → (∑ i ∈ S, (N i).card) + 2 * (if a ∈ S ∧ b ∈ S then 1 else 0) + 2 * (if c ∈ S ∧ d ∈ S then 1 else 0) < (S.biUnion N).card + 5 * (S.card - 1)) : (((A.biUnion N ∩ B.biUnion N) \ ((A ∩ B).biUnion N)).card ≤ 1) ∧ (2 ≤ (A ∩ B).card → ((A.biUnion N ∩ B.biUnion N) \ ((A ∩ B).biUnion N)).card = 0) := by
  have h_sum : (∑ i ∈ A ∪ B, (N i).card) + (∑ i ∈ A ∩ B, (N i).card) =
      (∑ i ∈ A, (N i).card) + (∑ i ∈ B, (N i).card) := Finset.sum_union_inter
  have h_card : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
    Finset.card_union_add_card_inter A B

  have h_f : ((A ∪ B).biUnion N).card + ((A ∩ B).biUnion N).card +
      ((A.biUnion N ∩ B.biUnion N) \ ((A ∩ B).biUnion N)).card =
      (A.biUnion N).card + (B.biUnion N).card := by
    have hZ : (A ∩ B).biUnion N ⊆ (A.biUnion N) ∩ (B.biUnion N) := by
      apply Finset.subset_inter
      · exact Finset.biUnion_subset_biUnion_of_subset_left N Finset.inter_subset_left
      · exact Finset.biUnion_subset_biUnion_of_subset_left N Finset.inter_subset_right
    have hXY_union : A.biUnion N ∪ B.biUnion N = (A ∪ B).biUnion N := by
      rw [Finset.union_biUnion]
    have h_sdiff : ((A.biUnion N ∩ B.biUnion N) \ ((A ∩ B).biUnion N)).card + ((A ∩ B).biUnion N).card =
        (A.biUnion N ∩ B.biUnion N).card := by
      rw [Finset.card_sdiff_add_card, Finset.union_eq_left.mpr hZ]
    have h_inc_exc := Finset.card_union_add_card_inter (A.biUnion N) (B.biUnion N)
    rw [hXY_union] at h_inc_exc
    linarith [h_sdiff, h_inc_exc]

  have hA2 : 2 ≤ A.card := by
    have : {a, b} ⊆ A := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [← Finset.card_pair ab]
    exact Finset.card_le_card this

  have hB2 : 2 ≤ B.card := by
    have : {c, d} ⊆ B := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [← Finset.card_pair cd]
    exact Finset.card_le_card this

  have hU2 : 2 ≤ (A ∪ B).card := le_trans hA2 (Finset.card_le_card Finset.subset_union_left)

  have h_termU : (∑ i ∈ A ∪ B, (N i).card) + 4 < ((A ∪ B).biUnion N).card + 5 * ((A ∪ B).card - 1) := by
    have hU_sub : A ∪ B ⊆ C := Finset.union_subset Asub Bsub
    have hterm := terminal (A ∪ B) hU_sub hU2
    have haU : a ∈ A ∪ B := Finset.mem_union_left B aA
    have hbU : b ∈ A ∪ B := Finset.mem_union_left B bA
    have hcU : c ∈ A ∪ B := Finset.mem_union_right A cB
    have hdU : d ∈ A ∪ B := Finset.mem_union_right A dB
    simp only [haU, hbU, hcU, hdU, and_self, ite_true] at hterm
    exact hterm

  have h_termI : 2 ≤ (A ∩ B).card → (∑ i ∈ A ∩ B, (N i).card) < ((A ∩ B).biUnion N).card + 5 * ((A ∩ B).card - 1) := by
    intro hcI
    have hI_sub : A ∩ B ⊆ C := Finset.Subset.trans Finset.inter_subset_left Asub
    have hterm := terminal (A ∩ B) hI_sub hcI
    have habI : ¬ (a ∈ A ∩ B ∧ b ∈ A ∩ B) := by
      intro ⟨ha, hb⟩
      rw [Finset.mem_inter] at ha hb
      rcases splitB with ⟨-, hnb⟩ | ⟨-, hna⟩
      · exact hnb hb.2
      · exact hna ha.2
    have hcdI : ¬ (c ∈ A ∩ B ∧ d ∈ A ∩ B) := by
      intro ⟨hc, hd⟩
      rw [Finset.mem_inter] at hc hd
      rcases splitA with ⟨-, hnd⟩ | ⟨-, hnc⟩
      · exact hnd hd.1
      · exact hnc hc.1
    simp only [habI, hcdI, ite_false, mul_zero, add_zero] at hterm
    exact hterm

  have h_singleton : (A ∩ B).card = 1 → (∑ i ∈ A ∩ B, (N i).card) = ((A ∩ B).biUnion N).card := by
    intro h1
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    rw [hx]
    simp

  constructor
  · by_cases hc : 2 ≤ (A ∩ B).card
    · have := h_termI hc
      omega
    · have hc1 : (A ∩ B).card = 1 := by omega
      have := h_singleton hc1
      omega
  · intro hc
    have := h_termI hc
    omega
