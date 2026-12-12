import AFTD.Prelude
import AFTD.Kb.Tcs.EvenCardInterSymmDiff

/-!
# distinguishes_complement_of_minimal

Topic: combinatorics   Node: 4faef4378bf0

Provenance: helper lemma. arXiv:2612.16887, Section 2

Let X be a finite set and let F be a family of subsets of X such that |A ∩ B| is even for all A, B ∈ F. If S ⊆ X is an inclusion-minimal subset distinguishing F (that is, A ∩ S = B ∩ S implies A = B for all A, B ∈ F, but no proper subset S' ⊂ S has this property), then the complement X \ S also distinguishes F.
-/

/-- The complement of an inclusion-minimal distinguishing set for an Eventown family also distinguishes the family. -/
theorem distinguishes_complement_of_minimal {α : Type*} [DecidableEq α] (X : Finset α)
    (F : Finset (Finset α)) (hFX : ∀ A ∈ F, A ⊆ X)
    (heven : ∀ A ∈ F, ∀ B ∈ F, Even ((A ∩ B).card))
    (S : Finset α) (hSX : S ⊆ X)
    (hdist : ∀ A ∈ F, ∀ B ∈ F, A ∩ S = B ∩ S → A = B)
    (hmin : ∀ S' ⊂ S, ¬ ∀ A ∈ F, ∀ B ∈ F, A ∩ S' = B ∩ S' → A = B) :
    ∀ A ∈ F, ∀ B ∈ F, A ∩ (X \ S) = B ∩ (X \ S) → A = B := by
  have _ := hSX
  intro A hA B hB hABeq
  by_contra hABne
  obtain ⟨x, hxD⟩ := Finset.symmDiff_nonempty.mpr hABne
  have hDS : symmDiff A B ⊆ S := by
    intro y hy
    simp only [Finset.mem_symmDiff] at hy
    by_contra hyS
    rcases hy with ⟨hyA, hnyB⟩ | ⟨hyB, hnyA⟩
    · have hyX : y ∈ X := hFX A hA hyA
      have hyXS : y ∈ X \ S := Finset.mem_sdiff.mpr ⟨hyX, hyS⟩
      have h1 : y ∈ A ∩ (X \ S) := Finset.mem_inter.mpr ⟨hyA, hyXS⟩
      rw [hABeq] at h1
      exact hnyB (Finset.mem_inter.mp h1).1
    · have hyX : y ∈ X := hFX B hB hyB
      have hyXS : y ∈ X \ S := Finset.mem_sdiff.mpr ⟨hyX, hyS⟩
      have h1 : y ∈ B ∩ (X \ S) := Finset.mem_inter.mpr ⟨hyB, hyXS⟩
      rw [← hABeq] at h1
      exact hnyA (Finset.mem_inter.mp h1).1
  have hxS : x ∈ S := hDS hxD
  have hS'ss : S.erase x ⊂ S := Finset.erase_ssubset hxS
  have hnot : ¬ ∀ C ∈ F, ∀ C' ∈ F, C ∩ S.erase x = C' ∩ S.erase x → C = C' := hmin (S.erase x) hS'ss
  apply hnot
  intro C hC C' hC' hS'
  have h_sub : (symmDiff A B).erase x ⊆ S.erase x := Finset.erase_subset_erase x hDS
  have hCD_eq : C ∩ (symmDiff A B).erase x = C' ∩ (symmDiff A B).erase x := by
    rw [← Finset.inter_eq_right.mpr h_sub, ← Finset.inter_assoc, hS', Finset.inter_assoc, Finset.inter_eq_right.mpr h_sub]
  have hC_even : Even (C ∩ symmDiff A B).card :=
    even_card_inter_symmDiff C A B (heven C hC A hA) (heven C hC B hB)
  have hC'_even : Even (C' ∩ symmDiff A B).card :=
    even_card_inter_symmDiff C' A B (heven C' hC' A hA) (heven C' hC' B hB)
  have hcard : ∀ Y : Finset α, (Y ∩ symmDiff A B).card =
      if x ∈ Y then (Y ∩ (symmDiff A B).erase x).card + 1 else (Y ∩ (symmDiff A B).erase x).card := by
    intro Y
    have hd : symmDiff A B = insert x ((symmDiff A B).erase x) := (Finset.insert_erase hxD).symm
    nth_rw 1 [hd]
    split_ifs with hxY
    · rw [Finset.inter_insert_of_mem hxY, Finset.card_insert_of_notMem]
      simp [Finset.mem_erase]
    · rw [Finset.inter_insert_of_notMem hxY]
  have hxx : (x ∈ C ↔ x ∈ C') := by
    have hC_rw := hcard C
    have hC'_rw := hcard C'
    rw [hC_rw] at hC_even
    rw [hC'_rw, ← hCD_eq] at hC'_even
    by_cases hp : x ∈ C <;> by_cases hq : x ∈ C'
    · simp [hp, hq]
    · simp [hp, hq] at hC_even hC'_even
      obtain ⟨m, hm⟩ := hC_even
      obtain ⟨n, hn⟩ := hC'_even
      omega
    · simp [hp, hq] at hC_even hC'_even
      obtain ⟨m, hm⟩ := hC_even
      obtain ⟨n, hn⟩ := hC'_even
      omega
    · simp [hp, hq]
  have hCS : C ∩ S = C' ∩ S := by
    ext y
    by_cases hy : y = x
    · subst hy
      simp [hxS, hxx]
    · have hyC : y ∈ C ∩ S ↔ y ∈ C ∩ S.erase x := by
        simp [Finset.mem_inter, Finset.mem_erase, hy]
      have hyC' : y ∈ C' ∩ S ↔ y ∈ C' ∩ S.erase x := by
        simp [Finset.mem_inter, Finset.mem_erase, hy]
      rw [hyC, hyC', hS']
  exact hdist C hC C' hC' hCS
