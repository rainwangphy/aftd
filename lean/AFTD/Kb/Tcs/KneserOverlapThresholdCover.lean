import AFTD.Prelude

/-!
# kneser_overlap_threshold_cover

Topic: combinatorics   Node: c43118fa20a4

Provenance: helper lemma. Helper for OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. General tail section reduction.

On an m-point block with a fixed mark p, suppose each section i is empty, the star at p, or the entire rank r(i). Give i a trace Z(i) on a second block. Whenever ranks plus trace intersection size sum to at most m, require all pairs from the two sections to meet. There is a natural function a ≤ m+1 on all traces with a(T) ≤ a(U) + |U minus T|. For each member X of section i, a(Z(i)) ≤ r(i) and either p belongs to X or r(i) + a(Z(i) complement) > m. The indices are finite.
-/

open Finset in
theorem kneser_overlap_threshold_cover {ι : Type*} [Fintype ι] {m l : ℕ}
    (p : Fin m) (Z : ι → Finset (Fin l)) (r : ι → ℕ)
    (G : ι → Finset (Finset (Fin m)))
    (hs : ∀ i, G i = ∅ ∨ G i = (powersetCard (r i) univ).filter (fun X => p ∈ X) ∨
      G i = powersetCard (r i) univ)
    (hc : ∀ i j, r i + r j + (Z i ∩ Z j).card ≤ m →
      ∀ X ∈ G i, ∀ Y ∈ G j, ¬Disjoint X Y) :
    ∃ a : Finset (Fin l) → ℕ, (∀ T, a T ≤ m+1) ∧
      (∀ T U, a T ≤ a U + (U \ T).card) ∧
      ∀ i, G i ⊆ (powersetCard (r i) univ).filter (fun X =>
        a (Z i) ≤ r i ∧ (p ∈ X ∨ m < r i + a (Z i)ᶜ)) := by
  classical
  let J := (univ : Finset ι).filter (fun j => (G j).Nonempty)
  let f (T : Finset (Fin l)) (j : ι) := r j + (Z j \ T).card
  let B (T : Finset (Fin l)) := insert (m+1) (J.image (f T))
  let a (T : Finset (Fin l)) := (B T).min' (insert_nonempty _ _)
  have cap (T) : a T ≤ m+1 := min'_le _ _ (mem_insert_self _ _)
  have take (T) (j : ι) (hj : j ∈ J) : a T ≤ r j + (Z j \ T).card :=
    min'_le _ _ (mem_insert_of_mem (mem_image_of_mem (f T) hj))
  have realize (T) : a T = m+1 ∨ ∃ j ∈ J, a T = r j + (Z j \ T).card := by
    have h : a T ∈ B T := min'_mem _ _
    rcases mem_insert.mp h with h|h
    · exact Or.inl h
    obtain ⟨j,hj,he⟩ := mem_image.mp h
    exact Or.inr ⟨j,hj,he.symm⟩
  refine ⟨a,cap,?_,?_⟩
  · intro T U
    rcases realize U with h|⟨j,hj,he⟩
    · exact (cap T).trans (by omega)
    have sub : Z j \ T ⊆ (Z j \ U) ∪ (U \ T) := by
      intro x hx
      simp only [mem_sdiff,mem_union] at hx ⊢
      tauto
    have := (card_le_card sub).trans (card_union_le _ _)
    exact (take T j hj).trans (by omega)
  intro i X hx
  have mem : X ∈ powersetCard (r i) (univ : Finset (Fin m)) := by
    rcases hs i with he|he|he <;> rw [he] at hx
    · simp at hx
    · exact (mem_filter.mp hx).1
    · exact hx
  have hi : i ∈ J := mem_filter.mpr ⟨mem_univ _,X,hx⟩
  refine mem_filter.mpr ⟨mem,by simpa using take (Z i) i hi,?_⟩
  by_cases hp : p ∈ X
  · exact Or.inl hp
  right
  have full : G i = powersetCard (r i) univ := by
    rcases hs i with he|he|he
    · simp [he] at hx
    · rw [he] at hx
      exact (hp (mem_filter.mp hx).2).elim
    exact he
  rcases realize (Z i)ᶜ with hh|⟨j,hj,he⟩
  · omega
  by_contra! h
  have ident : Z j \ (Z i)ᶜ = Z i ∩ Z j := by ext; simp [and_comm]
  rw [ident] at he
  obtain ⟨Y,hY⟩ := (mem_filter.mp hj).2
  have size : Y.card = r j := by
    rcases hs j with ej|ej|ej <;> rw [ej] at hY
    · simp at hY
    · exact (mem_powersetCard.mp (mem_filter.mp hY).1).2
    exact (mem_powersetCard.mp hY).2
  have fit : r i ≤ (Yᶜ).card := by rw [card_compl,Fintype.card_fin,size]; omega
  obtain ⟨W,hw,cw⟩ := exists_subset_card_eq fit
  have win : W ∈ G i := by rw [full]; exact mem_powersetCard.mpr ⟨subset_univ _,cw⟩
  exact hc i j (by omega) W win Y hY (disjoint_of_subset_left hw disjoint_compl_left)
