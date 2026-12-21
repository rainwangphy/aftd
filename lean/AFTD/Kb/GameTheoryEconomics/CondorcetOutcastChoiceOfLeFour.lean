import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsOutcastCondorcetChoice
import AFTD.Kb.GameTheoryEconomics.CondorcetDimensionLeThreeOfLeFour
import AFTD.Kb.GameTheoryEconomics.IsCondorcetWinningSet
import AFTD.Kb.GameTheoryEconomics.CondorcetOutcastChoiceOfLeThree
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# condorcet_outcast_choice_of_le_four

Topic: social_choice   Node: 8e411f264097

Provenance: helper lemma. OP-4071

For any natural numbers n and m with 0 < n and m ≤ 4, every election profile P : Fin n → Equiv.Perm (Fin m) admits an outcast Condorcet choice function W : Finset (Fin m) → Finset (Fin m) satisfying is_outcast_condorcet_choice P W.
-/

lemma condorcet_outcast_choice_of_le_four_four (n : ℕ) (P : Fin n → Equiv.Perm (Fin 4))
    (hn : 0 < n) :
    ∃ W : Finset (Fin 4) → Finset (Fin 4), is_outcast_condorcet_choice P W := by
  classical
  let top : Fin 4 → Finset (Fin n) := fun a =>
    Finset.univ.filter fun v => ∀ b ∈ Finset.univ.erase a, P v a < P v b
  have hdisj : (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint top := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro v hva hvb
    simp only [top, Finset.mem_filter] at hva hvb
    have h1 := hva.2 b (Finset.mem_erase.2 ⟨Ne.symm hab, Finset.mem_univ _⟩)
    have h2 := hvb.2 a (Finset.mem_erase.2 ⟨hab, Finset.mem_univ _⟩)
    exact absurd (h1.trans h2) (lt_irrefl _)
  have hsum : ∑ a, (top a).card ≤ n := by
    rw [← Finset.card_biUnion hdisj]
    exact (Finset.card_le_univ _).trans (by simp)
  obtain ⟨a, ha⟩ : ∃ a, 2 * (top a).card < n := by
    by_contra h
    push Not at h
    have h4 : ∑ _a : Fin 4, n ≤ ∑ a, 2 * (top a).card := Finset.sum_le_sum fun a _ => h a
    rw [← Finset.mul_sum] at h4
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h4
    omega
  let S : Finset (Fin 4) := Finset.univ.erase a
  have hS : S.card = 3 := by simp [S]
  have hSwin : is_condorcet_winning_set P S := by
    intro x hx
    have : x = a := by simpa [S] using hx
    subst this
    exact ha
  let W : Finset (Fin 4) → Finset (Fin 4) := fun A => if A = Finset.univ then S else A
  have hW_univ : W Finset.univ = S := by
    change (if (Finset.univ : Finset (Fin 4)) = Finset.univ then S else Finset.univ) = S
    simp
  have hW_ne {A : Finset (Fin 4)} (h : A ≠ Finset.univ) : W A = A := by
    change (if A = Finset.univ then S else A) = A
    simp [h]
  refine ⟨W, ⟨fun A hA => ?_, fun A B h1 h2 => ?_⟩⟩
  · by_cases h : A = Finset.univ
    · subst h
      rw [hW_univ]
      refine ⟨Finset.subset_univ S, ?_, ?_⟩
      · rw [hS]
        rfl
      · intro a ha
        have haS : a ∉ S := (Finset.mem_sdiff.1 ha).2
        exact hSwin a haS
    · rw [hW_ne h]
      refine ⟨Finset.Subset.refl A, ?_, ?_⟩
      · have hcard : A.card ≤ 3 := by
          have hlt : A.card < Fintype.card (Fin 4) := (Finset.card_lt_iff_ne_univ A).2 h
          simp only [Fintype.card_fin] at hlt
          omega
        rw [min_eq_right hcard]
      · intro a ha
        exact False.elim ((Finset.mem_sdiff.1 ha).2 (Finset.mem_sdiff.1 ha).1)
  · by_cases hA : A = Finset.univ
    · subst hA
      rw [hW_univ] at h1 ⊢
      by_cases hB : B = Finset.univ
      · subst hB
        rw [hW_univ]
      · rw [hW_ne hB]
        have hlt : B.card < Fintype.card (Fin 4) := (Finset.card_lt_iff_ne_univ B).2 hB
        simp only [Fintype.card_fin] at hlt
        have hle : S.card ≤ B.card := Finset.card_le_card h1
        rw [hS] at hle
        have hBcard : B.card = 3 := by omega
        exact (Finset.eq_of_subset_of_card_le h1 (by rw [hS, hBcard])).symm
    · rw [hW_ne hA] at h1
      have : B = A := Finset.Subset.antisymm h2 h1
      subst this
      rfl

/-- Every election with at most 4 candidates and at least one voter admits an outcast Condorcet choice function. -/
theorem condorcet_outcast_choice_of_le_four (n m : ℕ) (P : Fin n → Equiv.Perm (Fin m))
    (hn : 0 < n) (hm : m ≤ 4) :
    ∃ W : Finset (Fin m) → Finset (Fin m), is_outcast_condorcet_choice P W := by
  rcases Nat.lt_or_ge m 4 with hm3 | hm4
  · exact condorcet_outcast_choice_of_le_three n m P (by omega)
  obtain rfl : m = 4 := by omega
  exact condorcet_outcast_choice_of_le_four_four n P hn
