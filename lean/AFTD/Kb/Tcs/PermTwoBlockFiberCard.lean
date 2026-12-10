import AFTD.Prelude
import AFTD.Kb.Tcs.PermLabelFiberCard

/-!
# perm_two_block_fiber_card

Topic: combinatorics   Node: e4f956295b65

Provenance: helper lemma. Permutation-completion factor for the one-extra orbit-rank route to arXiv:2612.02091v1, Conjecture 4.4 (fixed_core_unique_pair_anchor_subset_identity and the related one-extra-record statements): with A1 the first two positions, B1 the pair of terminals, A2 the positions 2..j and B2 the extra token with a (j-2)-set of terminals, the count is 2*(j-1)!*(q-j)!.

Let α be a finite type with decidable equality, A1 and A2 disjoint finite sets of positions and B1 and B2 disjoint finite sets of values in α, with A1 and B1 of the same size and A2 and B2 of the same size. Then the number of permutations p of α that send every element of A1 into B1 and every element of A2 into B2 equals |A1|! · |A2|! · (|α| − |A1| − |A2|)!.
-/

theorem perm_two_block_fiber_card {α : Type*} [Fintype α] [DecidableEq α]
    (A1 A2 B1 B2 : Finset α) (hA : Disjoint A1 A2) (hB : Disjoint B1 B2)
    (h1 : A1.card = B1.card) (h2 : A2.card = B2.card) :
    ((Finset.univ : Finset (Equiv.Perm α)).filter fun p =>
        (∀ x ∈ A1, p x ∈ B1) ∧ (∀ x ∈ A2, p x ∈ B2)).card =
      A1.card.factorial * A2.card.factorial *
        (Fintype.card α - A1.card - A2.card).factorial := by
  classical
  let f : α → Fin 3 := fun a => if a ∈ B1 then 0 else if a ∈ B2 then 1 else 2
  let g : α → Fin 3 := fun a => if a ∈ A1 then 0 else if a ∈ A2 then 1 else 2
  have hf0 : (Finset.univ.filter fun a => f a = 0) = B1 := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    split_ifs <;> simp_all
  have hf1 : (Finset.univ.filter fun a => f a = 1) = B2 := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    have : a ∈ B1 → a ∉ B2 := fun h => Finset.disjoint_left.1 hB h
    split_ifs <;> simp_all
  have hf2 : (Finset.univ.filter fun a => f a = 2) = Finset.univ \ (B1 ∪ B2) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Finset.mem_sdiff,
      Finset.mem_union]
    split_ifs <;> simp_all
  have hg0 : (Finset.univ.filter fun a => g a = 0) = A1 := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
    split_ifs <;> simp_all
  have hg1 : (Finset.univ.filter fun a => g a = 1) = A2 := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
    have : a ∈ A1 → a ∉ A2 := fun h => Finset.disjoint_left.1 hA h
    split_ifs <;> simp_all
  have hg2 : (Finset.univ.filter fun a => g a = 2) = Finset.univ \ (A1 ∪ A2) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Finset.mem_sdiff,
      Finset.mem_union]
    split_ifs <;> simp_all
  have hcB : (Finset.univ \ (B1 ∪ B2)).card = Fintype.card α - A1.card - A2.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hB,
      Finset.card_univ, h1, h2, Nat.sub_sub]
  have hcA : (Finset.univ \ (A1 ∪ A2)).card = Fintype.card α - A1.card - A2.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hA,
      Finset.card_univ, Nat.sub_sub]
  have hfg : ∀ i : Fin 3, (Finset.univ.filter fun a => f a = i).card =
      (Finset.univ.filter fun a => g a = i).card := by
    intro i
    fin_cases i
    · show (Finset.univ.filter fun a => f a = 0).card = (Finset.univ.filter fun a => g a = 0).card
      rw [hf0, hg0, h1]
    · show (Finset.univ.filter fun a => f a = 1).card = (Finset.univ.filter fun a => g a = 1).card
      rw [hf1, hg1, h2]
    · show (Finset.univ.filter fun a => f a = 2).card = (Finset.univ.filter fun a => g a = 2).card
      rw [hf2, hg2, hcA, hcB]
  have key := perm_label_fiber_card f g hfg
  rw [Fin.prod_univ_three, hf0, hf1, hf2, hcB, ← h1, ← h2] at key
  rw [← key]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hp1, hp2⟩ x
    have im1 : A1.image p = B1 := Finset.eq_of_subset_of_card_le
      (by intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy; exact hp1 x hx)
      (by rw [Finset.card_image_of_injective _ p.injective, h1])
    have im2 : A2.image p = B2 := Finset.eq_of_subset_of_card_le
      (by intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy; exact hp2 x hx)
      (by rw [Finset.card_image_of_injective _ p.injective, h2])
    have e1 : p x ∈ B1 ↔ x ∈ A1 := by
      rw [← im1, Finset.mem_image]
      exact ⟨fun ⟨y, hy, hyx⟩ => p.injective hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    have e2 : p x ∈ B2 ↔ x ∈ A2 := by
      rw [← im2, Finset.mem_image]
      exact ⟨fun ⟨y, hy, hyx⟩ => p.injective hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    simp only [f, g, e1, e2]
  · intro hp
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have hx' : g x = 0 := by simp [g, hx]
      have := (hp x).trans hx'
      have : p x ∈ Finset.univ.filter fun a => f a = 0 := by simp [this]
      rwa [hf0] at this
    · have hx' : g x = 1 := by
        have := Finset.disjoint_right.1 hA hx
        simp [g, hx, this]
      have := (hp x).trans hx'
      have : p x ∈ Finset.univ.filter fun a => f a = 1 := by simp [this]
      rwa [hf1] at this
