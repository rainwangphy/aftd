import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# two_sharing_mms_of_partition_thresholds

Topic: fair_division   Node: e19d7f98edf5

Provenance: helper lemma. arXiv:2612.40088 Theorem 2

Let M be a finite set of goods in a type alpha with decidable equality, and let v : Fin 3 -> alpha -> NNReal be nonnegative valuations for three agents. Given a 3-partition X of M (three pairwise disjoint subsets of M whose union is M) such that every bundle is worth at least m 0 to agent 0, and each agent i in {1, 2} has total valuation sum_{g in M} v i g at least 3 * m i, there exists an allocation A of M covering M where each good in M is assigned to at most two agents, such that under equal-share costs (where each good g in A i contributes v i g divided by the number of agents receiving g), each agent i in {0, 1, 2} receives utility at least m i.
-/

/-- 2-sharing allocation achieving thresholds from an acceptable partition. -/
lemma two_sharing_mms_of_partition_thresholds {α : Type*} [DecidableEq α]
    (M : Finset α) (v : Fin 3 → α → NNReal) (X : Fin 3 → Finset α)
    (hXsub : ∀ j, X j ⊆ M)
    (hXdisj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (X j₁) (X j₂))
    (hXunion : Finset.univ.biUnion X = M)
    (m : Fin 3 → NNReal)
    (h0 : ∀ j : Fin 3, m 0 ≤ ∑ g ∈ X j, v 0 g)
    (h1 : 3 * m 1 ≤ ∑ g ∈ M, v 1 g)
    (h2 : 3 * m 2 ≤ ∑ g ∈ M, v 2 g) :
    ∃ A : Fin 3 → Finset α,
      (∀ i, A i ⊆ M) ∧
      Finset.univ.biUnion A = M ∧
      (∀ g ∈ M, (Finset.univ.filter (fun j : Fin 3 => g ∈ A j)).card ≤ 2) ∧
      ∀ i : Fin 3, m i ≤ ∑ g ∈ A i, v i g / (Finset.univ.filter (fun j : Fin 3 => g ∈ A j)).card := by
  have hdisj_univ : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint X := by
    intro a _ b _ hab
    exact hXdisj a b hab
  have hpart : ∀ i : Fin 3,
      ∑ g ∈ M, v i g = ∑ j : Fin 3, ∑ g ∈ X j, v i g := by
    intro i
    rw [← hXunion, Finset.sum_biUnion hdisj_univ]
  have exists_acc : ∀ i : Fin 3,
      3 * m i ≤ ∑ g ∈ M, v i g →
      ∃ j : Fin 3, m i ≤ ∑ g ∈ X j, v i g := by
    intro i hi
    by_contra h
    have h0i : (∑ g ∈ X 0, v i g) < m i :=
      lt_of_not_ge (fun hle => h ⟨0, hle⟩)
    have h1i : (∑ g ∈ X 1, v i g) < m i :=
      lt_of_not_ge (fun hle => h ⟨1, hle⟩)
    have h2i : (∑ g ∈ X 2, v i g) < m i :=
      lt_of_not_ge (fun hle => h ⟨2, hle⟩)
    have hp := hpart i
    rw [Fin.sum_univ_three] at hp
    have hlt : ∑ g ∈ M, v i g < 3 * m i := by
      rw [hp]
      linarith
    exact (not_lt_of_ge hi) hlt
  have hex1 : ∃ j : Fin 3, m 1 ≤ ∑ g ∈ X j, v 1 g := exists_acc 1 h1
  have hex2 : ∃ j : Fin 3, m 2 ≤ ∑ g ∈ X j, v 2 g := exists_acc 2 h2
  have card_occ_le_two : ∀ (A : Fin 3 → Finset α) (g : α) (i : Fin 3),
      i ∉ Finset.univ.filter (fun j : Fin 3 => g ∈ A j) →
      (Finset.univ.filter (fun j : Fin 3 => g ∈ A j)).card ≤ 2 := by
    intro A g i hi
    have hsub : Finset.univ.filter (fun j : Fin 3 => g ∈ A j) ⊆ Finset.univ.erase i := by
      intro x hx
      rw [Finset.mem_erase]
      exact ⟨fun hxi => hi (by simpa [hxi] using hx), Finset.mem_univ x⟩
    calc
      (Finset.univ.filter (fun j : Fin 3 => g ∈ A j)).card
          ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
      _ = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
        simp
  by_cases hsep : ∃ j1 j2 : Fin 3, j1 ≠ j2 ∧
      m 1 ≤ ∑ g ∈ X j1, v 1 g ∧ m 2 ≤ ∑ g ∈ X j2, v 2 g
  · rcases hsep with ⟨j1, j2, hj12, hacc1, hacc2⟩
    have hcard_lt : ({j1, j2} : Finset (Fin 3)).card < (Finset.univ : Finset (Fin 3)).card := by
      rw [Finset.card_pair hj12]
      simp
    obtain ⟨j0, -, hj0not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    have hj01 : j0 ≠ j1 := fun h => hj0not (by simp [h])
    have hj02 : j0 ≠ j2 := fun h => hj0not (by simp [h])
    have htriple_card : ({j0, j1, j2} : Finset (Fin 3)).card = 3 :=
      (Finset.card_eq_three).2 ⟨j0, j1, j2, hj01, hj02, hj12, rfl⟩
    have htriple_univ : ({j0, j1, j2} : Finset (Fin 3)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [htriple_card, Fintype.card_fin]
    let A : Fin 3 → Finset α := ![X j0, X j1, X j2]
    refine ⟨A, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [A, hXsub]
    · rw [← hXunion]
      ext g
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i
        · exact ⟨j0, by simpa [A] using hi⟩
        · exact ⟨j1, by simpa [A] using hi⟩
        · exact ⟨j2, by simpa [A] using hi⟩
      · rintro ⟨j, hj⟩
        have hjmem : j ∈ ({j0, j1, j2} : Finset (Fin 3)) := by
          rw [htriple_univ]
          exact Finset.mem_univ j
        simp only [Finset.mem_insert, Finset.mem_singleton] at hjmem
        rcases hjmem with rfl | rfl | rfl
        · exact ⟨0, by simpa [A] using hj⟩
        · exact ⟨1, by simpa [A] using hj⟩
        · exact ⟨2, by simpa [A] using hj⟩
    · intro g hg
      by_cases hg0 : g ∈ A 0
      · have hgX0 : g ∈ X j0 := by simpa [A] using hg0
        have hnot1 : (1 : Fin 3) ∉ Finset.univ.filter (fun j : Fin 3 => g ∈ A j) := by
          intro hm
          rw [Finset.mem_filter] at hm
          have hgX1 : g ∈ X j1 := by simpa [A] using hm.2
          exact (Finset.disjoint_left.mp (hXdisj j0 j1 hj01)) hgX0 hgX1
        exact card_occ_le_two A g 1 hnot1
      · have hnot0 : (0 : Fin 3) ∉ Finset.univ.filter (fun j : Fin 3 => g ∈ A j) := by
          intro hm
          rw [Finset.mem_filter] at hm
          exact hg0 hm.2
        exact card_occ_le_two A g 0 hnot0
    · intro i
      fin_cases i
      · change m 0 ≤ ∑ g ∈ A 0, v 0 g / (Finset.univ.filter (fun j : Fin 3 => g ∈ A j)).card
        have hfilter0 : ∀ g ∈ X j0,
            Finset.univ.filter (fun j : Fin 3 => g ∈ A j) = {0} := by
          intro g hg
          have hg1 : g ∉ X j1 := (Finset.disjoint_left.mp (hXdisj j0 j1 hj01)) hg
          have hg2 : g ∉ X j2 := (Finset.disjoint_left.mp (hXdisj j0 j2 hj02)) hg
          ext j
          fin_cases j <;> simp [A, hg, hg1, hg2]
        have hsum : (∑ g ∈ A 0, v 0 g / (Finset.univ.filter (fun j : Fin 3 => g ∈ A j)).card)
            = ∑ g ∈ X j0, v 0 g := by
          have hA0 : A 0 = X j0 := by simp [A]
          rw [hA0]
          apply Finset.sum_congr rfl
          intro g hg
          rw [hfilter0 g hg]
          simp
        rw [hsum]
        exact h0 j0
      · change m 1 ≤ ∑ g ∈ A 1, v 1 g / (Finset.univ.filter (fun j : Fin 3 => g ∈ A j)).card
        have hfilter1 : ∀ g ∈ X j1,
            Finset.univ.filter (fun j : Fin 3 => g ∈ A j) = {1} := by
          intro g hg
          have hg0 : g ∉ X j0 := (Finset.disjoint_left.mp (hXdisj j1 j0 (Ne.symm hj01))) hg
          have hg2 : g ∉ X j2 := (Finset.disjoint_left.mp (hXdisj j1 j2 hj12)) hg
          ext j
          fin_cases j <;> simp [A, hg, hg0, hg2]
        have hsum : (∑ g ∈ A 1, v 1 g / (Finset.univ.filter (fun j : Fin 3 => g ∈ A j)).card)
            = ∑ g ∈ X j1, v 1 g := by
          have hA1 : A 1 = X j1 := by simp [A]
          rw [hA1]
          apply Finset.sum_congr rfl
          intro g hg
          rw [hfilter1 g hg]
          simp
        rw [hsum]
        exact hacc1
      · change m 2 ≤ ∑ g ∈ A 2, v 2 g / (Finset.univ.filter (fun j : Fin 3 => g ∈ A j)).card
        have hfilter2 : ∀ g ∈ X j2,
            Finset.univ.filter (fun j : Fin 3 => g ∈ A j) = {2} := by
          intro g hg
          have hg0 : g ∉ X j0 := (Finset.disjoint_left.mp (hXdisj j2 j0 (Ne.symm hj02))) hg
          have hg1 : g ∉ X j1 := (Finset.disjoint_left.mp (hXdisj j2 j1 (Ne.symm hj12))) hg
          ext j
          fin_cases j <;> simp [A, hg, hg0, hg1]
        have hsum : (∑ g ∈ A 2, v 2 g / (Finset.univ.filter (fun j : Fin 3 => g ∈ A j)).card)
            = ∑ g ∈ X j2, v 2 g := by
          have hA2 : A 2 = X j2 := by simp [A]
          rw [hA2]
          apply Finset.sum_congr rfl
          intro g hg
          rw [hfilter2 g hg]
          simp
        rw [hsum]
        exact hacc2
  · rcases hex1 with ⟨j1, hj1⟩
    rcases hex2 with ⟨j2, hj2⟩
    have hj12 : j1 = j2 := by
      by_contra hne
      exact hsep ⟨j1, j2, hne, hj1, hj2⟩
    subst j2
    let jstar : Fin 3 := j1
    have hjstar1 : m 1 ≤ ∑ g ∈ X jstar, v 1 g := by simpa [jstar] using hj1
    have hjstar2 : m 2 ≤ ∑ g ∈ X jstar, v 2 g := by simpa [jstar] using hj2
    have only1 : ∀ k : Fin 3, m 1 ≤ ∑ g ∈ X k, v 1 g → k = jstar := by
      intro k hk
      by_contra hkne
      exact hsep ⟨k, jstar, hkne, hk, hjstar2⟩
    have only2 : ∀ k : Fin 3, m 2 ≤ ∑ g ∈ X k, v 2 g → k = jstar := by
      intro k hk
      by_contra hkne
      exact hsep ⟨jstar, k, fun h => hkne h.symm, hjstar1, hk⟩
    obtain ⟨j0, hj0_ne⟩ := exists_ne jstar
    have hbad1 : ∑ g ∈ X j0, v 1 g < m 1 := by
      exact lt_of_not_ge (fun hle => hj0_ne (only1 j0 hle))
    have hbad2 : ∑ g ∈ X j0, v 2 g < m 2 := by
      exact lt_of_not_ge (fun hle => hj0_ne (only2 j0 hle))
    have hcard12 : ({1, 2} : Finset (Fin 3)).card = 2 :=
      Finset.card_pair (by decide : (1 : Fin 3) ≠ 2)
    let A : Fin 3 → Finset α := fun i => if i = 0 then X j0 else M \ X j0
    refine ⟨A, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [A, hXsub]
    · ext g
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i
        · have hgX : g ∈ X j0 := by simpa [A] using hi
          exact hXsub j0 hgX
        · have hgM : g ∈ M \ X j0 := by simpa [A] using hi
          exact (Finset.mem_sdiff.mp hgM).1
        · have hgM : g ∈ M \ X j0 := by simpa [A] using hi
          exact (Finset.mem_sdiff.mp hgM).1
      · intro hgM
        by_cases hgX : g ∈ X j0
        · exact ⟨0, by simpa [A, hgX]⟩
        · exact ⟨1, by simpa [A, hgM, hgX]⟩
    · intro g hgM
      by_cases hgX : g ∈ X j0
      · have hnot1 : (1 : Fin 3) ∉ Finset.univ.filter (fun j : Fin 3 => g ∈ A j) := by
          intro hm
          rw [Finset.mem_filter] at hm
          have hgMdiff : g ∈ M \ X j0 := by simpa [A] using hm.2
          exact (Finset.mem_sdiff.mp hgMdiff).2 hgX
        exact card_occ_le_two A g 1 hnot1
      · have hnot0 : (0 : Fin 3) ∉ Finset.univ.filter (fun j : Fin 3 => g ∈ A j) := by
          intro hm
          rw [Finset.mem_filter] at hm
          have hgX' : g ∈ X j0 := by simpa [A] using hm.2
          exact hgX hgX'
        exact card_occ_le_two A g 0 hnot0
    · intro i
      fin_cases i
      · change m 0 ≤ ∑ g ∈ A 0, v 0 g / (Finset.univ.filter (fun j : Fin 3 => g ∈ A j)).card
        have hfilter0 : ∀ g ∈ X j0,
            Finset.univ.filter (fun j : Fin 3 => g ∈ A j) = {0} := by
          intro g hg
          ext j
          fin_cases j <;> simp [A, hg]
        have hsum0 : (∑ g ∈ A 0, v 0 g / (Finset.univ.filter (fun j : Fin 3 => g ∈ A j)).card)
            = ∑ g ∈ X j0, v 0 g := by
          have hA0 : A 0 = X j0 := by simp [A]
          rw [hA0]
          apply Finset.sum_congr rfl
          intro g hg
          rw [hfilter0 g hg]
          simp
        rw [hsum0]
        exact h0 j0
      · change m 1 ≤ ∑ g ∈ A 1, v 1 g / (Finset.univ.filter (fun j : Fin 3 => g ∈ A j)).card
        have hfilter1 : ∀ g ∈ M \ X j0,
            Finset.univ.filter (fun j : Fin 3 => g ∈ A j) = {1, 2} := by
          intro g hg
          have hgn : g ∉ X j0 := (Finset.mem_sdiff.mp hg).2
          ext j
          fin_cases j <;> simp [A, hg, hgn]
        have hsum1 : (∑ g ∈ A 1, v 1 g / (Finset.univ.filter (fun j : Fin 3 => g ∈ A j)).card)
            = ∑ g ∈ M \ X j0, v 1 g / (2 : NNReal) := by
          have hA1 : A 1 = M \ X j0 := by simp [A]
          rw [hA1]
          apply Finset.sum_congr rfl
          intro g hg
          rw [hfilter1 g hg, hcard12]
          norm_num
        have hrest1 : (∑ g ∈ M \ X j0, v 1 g) + ∑ g ∈ X j0, v 1 g = ∑ g ∈ M, v 1 g :=
          Finset.sum_sdiff (hXsub j0)
        have h2m1 : 2 * m 1 < ∑ g ∈ M \ X j0, v 1 g := by
          linarith
        have hmhalf1 : m 1 ≤ (∑ g ∈ M \ X j0, v 1 g) / 2 := by
          rw [le_div_iff₀ (by norm_num : (0 : NNReal) < 2)]
          simpa [mul_comm] using le_of_lt h2m1
        rw [hsum1, ← Finset.sum_div]
        exact hmhalf1
      · change m 2 ≤ ∑ g ∈ A 2, v 2 g / (Finset.univ.filter (fun j : Fin 3 => g ∈ A j)).card
        have hfilter2 : ∀ g ∈ M \ X j0,
            Finset.univ.filter (fun j : Fin 3 => g ∈ A j) = {1, 2} := by
          intro g hg
          have hgn : g ∉ X j0 := (Finset.mem_sdiff.mp hg).2
          ext j
          fin_cases j <;> simp [A, hg, hgn]
        have hsum2 : (∑ g ∈ A 2, v 2 g / (Finset.univ.filter (fun j : Fin 3 => g ∈ A j)).card)
            = ∑ g ∈ M \ X j0, v 2 g / (2 : NNReal) := by
          have hA2 : A 2 = M \ X j0 := by simp [A]
          rw [hA2]
          apply Finset.sum_congr rfl
          intro g hg
          rw [hfilter2 g hg, hcard12]
          norm_num
        have hrest2 : (∑ g ∈ M \ X j0, v 2 g) + ∑ g ∈ X j0, v 2 g = ∑ g ∈ M, v 2 g :=
          Finset.sum_sdiff (hXsub j0)
        have h2m2 : 2 * m 2 < ∑ g ∈ M \ X j0, v 2 g := by
          linarith
        have hmhalf2 : m 2 ≤ (∑ g ∈ M \ X j0, v 2 g) / 2 := by
          rw [le_div_iff₀ (by norm_num : (0 : NNReal) < 2)]
          simpa [mul_comm] using le_of_lt h2m2
        rw [hsum2, ← Finset.sum_div]
        exact hmhalf2
