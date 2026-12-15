import AFTD.Prelude

/-!
# erdos_matching_two_star_card

Topic: combinatorics   Node: cc2138b9435f

Provenance: formalization of a published result. Source: arXiv:2612.18564 Section 1.2

For distinct elements u ≠ v in Fin n, the 2-star family of all r-element subsets of Fin n containing u or v has cardinality n.choose r - (n - 2).choose r.
-/

/-- The cardinality of a 2-star of r-subsets on n vertices with two distinct centers is Nat.choose n r - Nat.choose (n - 2) r. -/
theorem erdos_matching_two_star_card (n r : ℕ) (u v : Fin n) (huv : u ≠ v) :
    ((Finset.powersetCard r (Finset.univ : Finset (Fin n))).filter fun S => u ∈ S ∨ v ∈ S).card =
      n.choose r - (n - 2).choose r := by
  let A : Finset (Finset (Fin n)) := Finset.powersetCard r Finset.univ
  let B : Finset (Finset (Fin n)) :=
    Finset.powersetCard r (((Finset.univ : Finset (Fin n)).erase u).erase v)
  have hset : A.filter (fun S => u ∈ S ∨ v ∈ S) = A \ B := by
    ext S
    simp only [A, B, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, hmem⟩
      refine ⟨⟨hsub, hcard⟩, ?_⟩
      rintro ⟨hsub', _⟩
      rcases hmem with hu | hv
      · have := hsub' hu
        simp at this
      · have := hsub' hv
        simp at this
    · rintro ⟨⟨hsub, hcard⟩, hnot⟩
      refine ⟨⟨hsub, hcard⟩, ?_⟩
      by_contra hmem
      push Not at hmem
      apply hnot
      refine ⟨?_, hcard⟩
      intro x hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun hxv => hmem.2 (hxv ▸ hx), fun hxu => hmem.1 (hxu ▸ hx)⟩
  have hBA : B ⊆ A := by
    intro S hS
    simp only [A, B, Finset.mem_powersetCard] at hS ⊢
    exact ⟨hS.1.trans (Finset.erase_subset _ _ |>.trans (Finset.erase_subset _ _)), hS.2⟩
  have hv_mem : v ∈ (Finset.univ : Finset (Fin n)).erase u := by
    rw [Finset.mem_erase]
    exact ⟨huv.symm, Finset.mem_univ v⟩
  have hcardB : B.card = (n - 2).choose r := by
    simp only [B, Finset.card_powersetCard]
    have hcard : (((Finset.univ : Finset (Fin n)).erase u).erase v).card = n - 2 := by
      rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u)]
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    rw [hcard]
  rw [hset, Finset.card_sdiff_of_subset hBA, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, hcardB]
