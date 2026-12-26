import AFTD.Prelude

/-!
# anti_ramsey_partition_four_max_colours

Topic: combinatorics   Node: 2153b23aa401

Provenance: formalization of a published result. Source: arXiv:2612.30376 Section 1

The maximum number of colours of a rainbow-partition-free colouring of the non-empty proper subsets of a 4-element set is equal to 4: there exists a surjective rainbow-partition-free colouring using 4 colours, and every rainbow-partition-free colouring uses at most 4 colours.
-/

open Finset

abbrev anti_ramsey_partition_four_max_colours_Dom :=
  {S : Finset (Fin 4) // S.Nonempty ∧ S ≠ Finset.univ}

abbrev anti_ramsey_partition_four_max_colours_RPF {X : Type*}
    (f : anti_ramsey_partition_four_max_colours_Dom → X) : Prop :=
  ∀ (P : Finpartition (⊤ : Finset (Fin 4))), 2 ≤ P.parts.card →
    ¬ ∀ ⦃s₁ : Finset (Fin 4)⦄, s₁ ∈ P.parts → ∀ ⦃s₂ : Finset (Fin 4)⦄, s₂ ∈ P.parts →
      ∀ (hp₁ : s₁.Nonempty ∧ s₁ ≠ Finset.univ) (hp₂ : s₂.Nonempty ∧ s₂ ≠ Finset.univ),
        f ⟨s₁, hp₁⟩ = f ⟨s₂, hp₂⟩ → s₁ = s₂

lemma anti_ramsey_partition_four_max_colours_comp_nonempty (S : Finset (Fin 4))
    (hproper : S ≠ Finset.univ) : (Finset.univ \ S).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have hss : Finset.univ ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp h
  exact hproper (Finset.univ_subset_iff.mp hss)

lemma anti_ramsey_partition_four_max_colours_comp_ne_univ (S : Finset (Fin 4))
    (hne : S.Nonempty) : (Finset.univ \ S) ≠ Finset.univ := by
  intro h
  obtain ⟨a, ha⟩ := hne
  have haT : a ∈ Finset.univ \ S := by rw [h]; exact Finset.mem_univ a
  exact (Finset.mem_sdiff.mp haT).2 ha

lemma anti_ramsey_partition_four_max_colours_S_ne_comp (S : Finset (Fin 4))
    (hne : S.Nonempty) : S ≠ Finset.univ \ S := by
  intro h
  obtain ⟨a, ha⟩ := hne
  have haT : a ∈ Finset.univ \ S := by rw [← h]; exact ha
  exact (Finset.mem_sdiff.mp haT).2 ha

def anti_ramsey_partition_four_max_colours_twoPartition (S : Finset (Fin 4))
    (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    Finpartition (Finset.univ : Finset (Fin 4)) :=
  Finpartition.ofExistsUnique {S, Finset.univ \ S}
    (by intro p hp; exact Finset.subset_univ p)
    (by
      intro a ha
      by_cases haS : a ∈ S
      · refine ⟨S, ?_, ?_⟩
        · simp [haS]
        · intro y hy
          rcases hy with ⟨hy_parts, hay⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy_parts
          rcases hy_parts with rfl | rfl
          · rfl
          · exact absurd haS (Finset.mem_sdiff.mp hay).2
      · refine ⟨Finset.univ \ S, ?_, ?_⟩
        · simp [ha, haS]
        · intro y hy
          rcases hy with ⟨hy_parts, hay⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy_parts
          rcases hy_parts with rfl | rfl
          · exact absurd hay haS
          · rfl)
    (by
      intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact (Finset.nonempty_iff_ne_empty.mp hne) h.symm
      · have hss : Finset.univ ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp h.symm
        exact hproper (Finset.univ_subset_iff.mp hss))

lemma anti_ramsey_partition_four_max_colours_twoPartition_card (S : Finset (Fin 4))
    (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    (anti_ramsey_partition_four_max_colours_twoPartition S hne hproper).parts.card = 2 := by
  simp only [anti_ramsey_partition_four_max_colours_twoPartition,
    Finpartition.ofExistsUnique_parts]
  exact Finset.card_pair (anti_ramsey_partition_four_max_colours_S_ne_comp S hne)

lemma anti_ramsey_partition_four_max_colours_complement_color_eq {X : Type*}
    (f : anti_ramsey_partition_four_max_colours_Dom → X)
    (hfree : anti_ramsey_partition_four_max_colours_RPF f)
    (S : Finset (Fin 4)) (hp : S.Nonempty ∧ S ≠ Finset.univ) :
    f ⟨S, hp⟩ = f ⟨Finset.univ \ S,
      ⟨anti_ramsey_partition_four_max_colours_comp_nonempty S hp.2,
        anti_ramsey_partition_four_max_colours_comp_ne_univ S hp.1⟩⟩ := by
  let P := anti_ramsey_partition_four_max_colours_twoPartition S hp.1 hp.2
  have hcard : 2 ≤ P.parts.card := by
    have hc := anti_ramsey_partition_four_max_colours_twoPartition_card S hp.1 hp.2
    dsimp [P]; omega
  have hnot := hfree P hcard
  push Not at hnot
  obtain ⟨s₁, hs₁, s₂, hs₂, hp₁, hp₂, heq, hne⟩ := hnot
  have hpP : P.parts = {S, Finset.univ \ S} := by
    simp only [P, anti_ramsey_partition_four_max_colours_twoPartition,
      Finpartition.ofExistsUnique_parts]
  rw [hpP] at hs₁ hs₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
  rcases hs₁ with h1 | h1 <;> rcases hs₂ with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · subst s₁; subst s₂; convert heq using 1
  · subst s₁; subst s₂; convert heq.symm using 1
  · exact absurd (h1.trans h2.symm) hne

lemma anti_ramsey_partition_four_max_colours_three_colors_eq {X : Type*}
    (f : anti_ramsey_partition_four_max_colours_Dom → X)
    (hfree : anti_ramsey_partition_four_max_colours_RPF f)
    (P : Finpartition (⊤ : Finset (Fin 4))) (hcard : 2 ≤ P.parts.card)
    {A B C : Finset (Fin 4)} (hparts : P.parts = {A, B, C})
    (hpA : A.Nonempty ∧ A ≠ Finset.univ)
    (hpB : B.Nonempty ∧ B ≠ Finset.univ)
    (hpC : C.Nonempty ∧ C ≠ Finset.univ) :
    f ⟨A, hpA⟩ = f ⟨B, hpB⟩ ∨ f ⟨A, hpA⟩ = f ⟨C, hpC⟩ ∨ f ⟨B, hpB⟩ = f ⟨C, hpC⟩ := by
  have hnot := hfree P hcard
  push Not at hnot
  obtain ⟨s₁, hs₁, s₂, hs₂, hp₁, hp₂, heq, hne⟩ := hnot
  rw [hparts] at hs₁ hs₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
  rcases hs₁ with rfl | rfl | rfl <;> rcases hs₂ with rfl | rfl | rfl
  · exact absurd rfl hne
  · left; simpa using heq
  · right; left; simpa using heq
  · left; simpa using heq.symm
  · exact absurd rfl hne
  · right; right; simpa using heq
  · right; left; simpa using heq.symm
  · right; right; simpa using heq.symm
  · exact absurd rfl hne

lemma anti_ramsey_partition_four_max_colours_pairwiseDisjoint_three
    (A B C : Finset (Fin 4))
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    (({A, B, C} : Finset (Finset (Fin 4))) : Set (Finset (Fin 4))).PairwiseDisjoint id := by
  intro x hx y hy hxy
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.coe_singleton,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact hAB
  · exact hAC
  · exact hAB.symm
  · exact absurd rfl hxy
  · exact hBC
  · exact hAC.symm
  · exact hBC.symm
  · exact absurd rfl hxy

def anti_ramsey_partition_four_max_colours_mkThree (A B C : Finset (Fin 4))
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hsup : ({A, B, C} : Finset (Finset (Fin 4))).sup id = (⊤ : Finset (Fin 4)))
    (hbot : (∅ : Finset (Fin 4)) ∉ ({A, B, C} : Finset (Finset (Fin 4)))) :
    Finpartition (⊤ : Finset (Fin 4)) where
  parts := {A, B, C}
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr
    (anti_ramsey_partition_four_max_colours_pairwiseDisjoint_three A B C hAB hAC hBC)
  sup_parts := hsup
  bot_notMem := hbot

def anti_ramsey_partition_four_max_colours_P01a : Finpartition (⊤ : Finset (Fin 4)) :=
  anti_ramsey_partition_four_max_colours_mkThree {0,1} {2} {3} (by decide) (by decide)
    (by decide) (by decide) (by decide)
def anti_ramsey_partition_four_max_colours_P01b : Finpartition (⊤ : Finset (Fin 4)) :=
  anti_ramsey_partition_four_max_colours_mkThree {2,3} {0} {1} (by decide) (by decide)
    (by decide) (by decide) (by decide)
def anti_ramsey_partition_four_max_colours_P02a : Finpartition (⊤ : Finset (Fin 4)) :=
  anti_ramsey_partition_four_max_colours_mkThree {0,2} {1} {3} (by decide) (by decide)
    (by decide) (by decide) (by decide)
def anti_ramsey_partition_four_max_colours_P02b : Finpartition (⊤ : Finset (Fin 4)) :=
  anti_ramsey_partition_four_max_colours_mkThree {1,3} {0} {2} (by decide) (by decide)
    (by decide) (by decide) (by decide)
def anti_ramsey_partition_four_max_colours_P03a : Finpartition (⊤ : Finset (Fin 4)) :=
  anti_ramsey_partition_four_max_colours_mkThree {0,3} {1} {2} (by decide) (by decide)
    (by decide) (by decide) (by decide)
def anti_ramsey_partition_four_max_colours_P03b : Finpartition (⊤ : Finset (Fin 4)) :=
  anti_ramsey_partition_four_max_colours_mkThree {1,2} {0} {3} (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma anti_ramsey_partition_four_max_colours_cases :
    ∀ S : Finset (Fin 4), S.Nonempty → S ≠ Finset.univ →
      S = ({0} : Finset (Fin 4)) ∨ S = ({1} : Finset (Fin 4)) ∨
      S = ({2} : Finset (Fin 4)) ∨ S = ({3} : Finset (Fin 4)) ∨
      S = ({0, 1} : Finset (Fin 4)) ∨ S = ({0, 2} : Finset (Fin 4)) ∨
      S = ({0, 3} : Finset (Fin 4)) ∨ S = ({1, 2} : Finset (Fin 4)) ∨
      S = ({1, 3} : Finset (Fin 4)) ∨ S = ({2, 3} : Finset (Fin 4)) ∨
      S = ({0, 1, 2} : Finset (Fin 4)) ∨ S = ({0, 1, 3} : Finset (Fin 4)) ∨
      S = ({0, 2, 3} : Finset (Fin 4)) ∨ S = ({1, 2, 3} : Finset (Fin 4)) := by
  decide

lemma anti_ramsey_partition_four_max_colours_ncard_triple_le {X : Type*} (a b c : X) :
    ({a, b, c} : Set X).ncard ≤ 3 := by
  have h1 := Set.ncard_insert_le a ({b, c} : Set X)
  have h2 := Set.ncard_insert_le b ({c} : Set X)
  have h3 : ({c} : Set X).ncard = 1 := by simp
  omega

lemma anti_ramsey_partition_four_max_colours_ncard_quad_le {X : Type*}
    (a b c d : X) : ({a, b, c, d} : Set X).ncard ≤ 4 := by
  have h1 := Set.ncard_insert_le a ({b, c, d} : Set X)
  have h2 := Set.ncard_insert_le b ({c, d} : Set X)
  have h3 := Set.ncard_insert_le c ({d} : Set X)
  have h4 : ({d} : Set X).ncard = 1 := by simp
  omega

lemma anti_ramsey_partition_four_max_colours_ncard_quad_le_three {X : Type*}
    {a b c d : X} (h : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) :
    ({a, b, c, d} : Set X).ncard ≤ 3 := by
  rcases h with h | h | h | h | h | h
  · rw [h]; simpa using anti_ramsey_partition_four_max_colours_ncard_triple_le b c d
  · rw [h]; simpa using anti_ramsey_partition_four_max_colours_ncard_triple_le b c d
  · rw [h]; simpa using anti_ramsey_partition_four_max_colours_ncard_triple_le b c d
  · rw [h]; simpa using anti_ramsey_partition_four_max_colours_ncard_triple_le a c d
  · rw [h]; simpa using anti_ramsey_partition_four_max_colours_ncard_triple_le a c d
  · rw [h]; simpa using anti_ramsey_partition_four_max_colours_ncard_triple_le a b d

lemma anti_ramsey_partition_four_max_colours_mem_quad_or_eq_pair {X : Type*}
    {x y z w b : X}
    (h1 : b = z ∨ b = w ∨ z = w) (h2 : b = x ∨ b = y ∨ x = y) :
    b ∈ ({x, y, z, w} : Set X) ∨ (x = y ∧ z = w) := by
  rcases h1 with h | h | hzw
  · left; simp [h]
  · left; simp [h]
  · rcases h2 with h | h | hxy
    · left; simp [h]
    · left; simp [h]
    · right; exact ⟨hxy, hzw⟩

lemma anti_ramsey_partition_four_max_colours_mem_quad_swap12 {X : Type*}
    (a b c d x : X) (h : x ∈ ({a, c, b, d} : Set X)) :
    x ∈ ({a, b, c, d} : Set X) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
  rcases h with h | h | h | h
  · left; exact h
  · right; right; left; exact h
  · right; left; exact h
  · right; right; right; exact h

lemma anti_ramsey_partition_four_max_colours_mem_quad_0312 {X : Type*}
    (a b c d x : X) (h : x ∈ ({a, d, b, c} : Set X)) :
    x ∈ ({a, b, c, d} : Set X) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
  rcases h with h | h | h | h
  · left; exact h
  · right; right; right; exact h
  · right; left; exact h
  · right; right; left; exact h

lemma anti_ramsey_partition_four_max_colours_upper {X : Type*}
    (f : anti_ramsey_partition_four_max_colours_Dom → X)
    (hfree : anti_ramsey_partition_four_max_colours_RPF f) :
    Nat.card (Set.range f) ≤ 4 := by
  classical
  let a0 : X := f ⟨({0} : Finset (Fin 4)), by decide⟩
  let a1 : X := f ⟨({1} : Finset (Fin 4)), by decide⟩
  let a2 : X := f ⟨({2} : Finset (Fin 4)), by decide⟩
  let a3 : X := f ⟨({3} : Finset (Fin 4)), by decide⟩
  let b01 : X := f ⟨({0, 1} : Finset (Fin 4)), by decide⟩
  let b02 : X := f ⟨({0, 2} : Finset (Fin 4)), by decide⟩
  let b03 : X := f ⟨({0, 3} : Finset (Fin 4)), by decide⟩
  let A4 : Set X := {a0, a1, a2, a3}
  let S7 : Set X := {a0, a1, a2, a3, b01, b02, b03}

  have hc01 : b01 = f ⟨({2, 3} : Finset (Fin 4)), by decide⟩ := by
    have h := anti_ramsey_partition_four_max_colours_complement_color_eq f hfree
      ({0, 1} : Finset (Fin 4)) (by decide)
    have hset : (Finset.univ \ ({0, 1} : Finset (Fin 4))) = {2, 3} := by decide
    simpa [b01, hset] using h
  have hc02 : b02 = f ⟨({1, 3} : Finset (Fin 4)), by decide⟩ := by
    have h := anti_ramsey_partition_four_max_colours_complement_color_eq f hfree
      ({0, 2} : Finset (Fin 4)) (by decide)
    have hset : (Finset.univ \ ({0, 2} : Finset (Fin 4))) = {1, 3} := by decide
    simpa [b02, hset] using h
  have hc03 : b03 = f ⟨({1, 2} : Finset (Fin 4)), by decide⟩ := by
    have h := anti_ramsey_partition_four_max_colours_complement_color_eq f hfree
      ({0, 3} : Finset (Fin 4)) (by decide)
    have hset : (Finset.univ \ ({0, 3} : Finset (Fin 4))) = {1, 2} := by decide
    simpa [b03, hset] using h

  have h01a : b01 = a2 ∨ b01 = a3 ∨ a2 = a3 := by
    have h := anti_ramsey_partition_four_max_colours_three_colors_eq f hfree
      anti_ramsey_partition_four_max_colours_P01a (by decide) rfl (by decide) (by decide) (by decide)
    simpa [b01, a2, a3] using h
  have h01b : b01 = a0 ∨ b01 = a1 ∨ a0 = a1 := by
    have h := anti_ramsey_partition_four_max_colours_three_colors_eq f hfree
      anti_ramsey_partition_four_max_colours_P01b (by decide) rfl (by decide) (by decide) (by decide)
    rw [← hc01] at h
    simpa [a0, a1] using h
  have h02a : b02 = a1 ∨ b02 = a3 ∨ a1 = a3 := by
    have h := anti_ramsey_partition_four_max_colours_three_colors_eq f hfree
      anti_ramsey_partition_four_max_colours_P02a (by decide) rfl (by decide) (by decide) (by decide)
    simpa [b02, a1, a3] using h
  have h02b : b02 = a0 ∨ b02 = a2 ∨ a0 = a2 := by
    have h := anti_ramsey_partition_four_max_colours_three_colors_eq f hfree
      anti_ramsey_partition_four_max_colours_P02b (by decide) rfl (by decide) (by decide) (by decide)
    rw [← hc02] at h
    simpa [a0, a2] using h
  have h03a : b03 = a1 ∨ b03 = a2 ∨ a1 = a2 := by
    have h := anti_ramsey_partition_four_max_colours_three_colors_eq f hfree
      anti_ramsey_partition_four_max_colours_P03a (by decide) rfl (by decide) (by decide) (by decide)
    simpa [b03, a1, a2] using h
  have h03b : b03 = a0 ∨ b03 = a3 ∨ a0 = a3 := by
    have h := anti_ramsey_partition_four_max_colours_three_colors_eq f hfree
      anti_ramsey_partition_four_max_colours_P03b (by decide) rfl (by decide) (by decide) (by decide)
    rw [← hc03] at h
    simpa [a0, a3] using h

  have hAEq : a0 = a1 ∨ a0 = a2 ∨ a0 = a3 ∨ a1 = a2 ∨ a1 = a3 ∨ a2 = a3 := by
    by_contra h
    push Not at h
    rcases h with ⟨h01, h02, h03, h12, h13, h23⟩
    rcases h01a with hb2 | hb3 | h23a
    · rcases h01b with hb0 | hb1 | h01a
      · exact h02 (hb0.symm.trans hb2)
      · exact h12 (hb1.symm.trans hb2)
      · exact h01 h01a
    · rcases h01b with hb0 | hb1 | h01a
      · exact h03 (hb0.symm.trans hb3)
      · exact h13 (hb1.symm.trans hb3)
      · exact h01 h01a
    · exact h23 h23a
  have hA3 : A4.ncard ≤ 3 := by
    simpa [A4] using anti_ramsey_partition_four_max_colours_ncard_quad_le_three hAEq

  have hS7n : S7.ncard ≤ 4 := by
    by_cases hall : a0 = a1 ∧ a0 = a2 ∧ a0 = a3
    · have ha1 : a1 = a0 := hall.1.symm
      have ha2 : a2 = a0 := hall.2.1.symm
      have ha3 : a3 = a0 := hall.2.2.symm
      have hsub : S7 ⊆ ({a0, b01, b02, b03} : Set X) := by
        intro x hx
        simp only [S7, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with h | h | h | h | h | h | h
        · subst x; left; rfl
        · subst x; left; exact ha1
        · subst x; left; exact ha2
        · subst x; left; exact ha3
        · subst x; right; left; rfl
        · subst x; right; right; left; rfl
        · subst x; right; right; right; rfl
      calc
        S7.ncard ≤ ({a0, b01, b02, b03} : Set X).ncard := Set.ncard_le_ncard hsub
        _ ≤ 4 := anti_ramsey_partition_four_max_colours_ncard_quad_le a0 b01 b02 b03
    · by_cases hC01 : a0 = a1 ∧ a2 = a3
      · have hb02A : b02 ∈ A4 := by
          rcases anti_ramsey_partition_four_max_colours_mem_quad_or_eq_pair
              (x := a0) (y := a2) (z := a1) (w := a3) (b := b02) h02a h02b with h | hC02
          · exact anti_ramsey_partition_four_max_colours_mem_quad_swap12 a0 a1 a2 a3 b02 h
          · exfalso
            exact hall ⟨hC01.1, hC02.1, hC02.1.trans hC01.2⟩
        have hb03A : b03 ∈ A4 := by
          rcases anti_ramsey_partition_four_max_colours_mem_quad_or_eq_pair
              (x := a0) (y := a3) (z := a1) (w := a2) (b := b03) h03a h03b with h | hC03
          · exact anti_ramsey_partition_four_max_colours_mem_quad_0312 a0 a1 a2 a3 b03 h
          · exfalso
            exact hall ⟨hC01.1, hC01.1.trans hC03.2, hC03.1⟩
        have hsub : S7 ⊆ A4 ∪ ({b01} : Set X) := by
          intro x hx
          simp only [S7, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union] at hx ⊢
          rcases hx with h | h | h | h | h | h | h
          · subst x; left; simp [A4]
          · subst x; left; simp [A4]
          · subst x; left; simp [A4]
          · subst x; left; simp [A4]
          · subst x; right; rfl
          · subst x; left; exact hb02A
          · subst x; left; exact hb03A
        calc
          S7.ncard ≤ (A4 ∪ ({b01} : Set X)).ncard := Set.ncard_le_ncard hsub
          _ ≤ A4.ncard + ({b01} : Set X).ncard := Set.ncard_union_le _ _
          _ = A4.ncard + 1 := by simp
          _ ≤ 4 := by omega
      · by_cases hC02 : a0 = a2 ∧ a1 = a3
        · have hb01A : b01 ∈ A4 := by
            rcases anti_ramsey_partition_four_max_colours_mem_quad_or_eq_pair
                (x := a0) (y := a1) (z := a2) (w := a3) (b := b01) h01a h01b with h | hC01'
            · exact h
            · exfalso
              exact hall ⟨hC01'.1, hC02.1, hC02.1.trans hC01'.2⟩
          have hb03A : b03 ∈ A4 := by
            rcases anti_ramsey_partition_four_max_colours_mem_quad_or_eq_pair
                (x := a0) (y := a3) (z := a1) (w := a2) (b := b03) h03a h03b with h | hC03
            · exact anti_ramsey_partition_four_max_colours_mem_quad_0312 a0 a1 a2 a3 b03 h
            · exfalso
              exact hall ⟨hC02.1.trans hC03.2.symm, hC02.1, hC03.1⟩
          have hsub : S7 ⊆ A4 ∪ ({b02} : Set X) := by
            intro x hx
            simp only [S7, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union] at hx ⊢
            rcases hx with h | h | h | h | h | h | h
            · subst x; left; simp [A4]
            · subst x; left; simp [A4]
            · subst x; left; simp [A4]
            · subst x; left; simp [A4]
            · subst x; left; exact hb01A
            · subst x; right; rfl
            · subst x; left; exact hb03A
          calc
            S7.ncard ≤ (A4 ∪ ({b02} : Set X)).ncard := Set.ncard_le_ncard hsub
            _ ≤ A4.ncard + ({b02} : Set X).ncard := Set.ncard_union_le _ _
            _ = A4.ncard + 1 := by simp
            _ ≤ 4 := by omega
        · by_cases hC03 : a0 = a3 ∧ a1 = a2
          · have hb01A : b01 ∈ A4 := by
              rcases anti_ramsey_partition_four_max_colours_mem_quad_or_eq_pair
                  (x := a0) (y := a1) (z := a2) (w := a3) (b := b01) h01a h01b with h | hC01'
              · exact h
              · exfalso
                exact hall ⟨hC01'.1, hC01'.1.trans hC03.2, hC03.1⟩
            have hb02A : b02 ∈ A4 := by
              rcases anti_ramsey_partition_four_max_colours_mem_quad_or_eq_pair
                  (x := a0) (y := a2) (z := a1) (w := a3) (b := b02) h02a h02b with h | hC02'
              · exact anti_ramsey_partition_four_max_colours_mem_quad_swap12 a0 a1 a2 a3 b02 h
              · exfalso
                exact hall ⟨hC02'.1.trans hC03.2.symm, hC02'.1, hC03.1⟩
            have hsub : S7 ⊆ A4 ∪ ({b03} : Set X) := by
              intro x hx
              simp only [S7, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union] at hx ⊢
              rcases hx with h | h | h | h | h | h | h
              · subst x; left; simp [A4]
              · subst x; left; simp [A4]
              · subst x; left; simp [A4]
              · subst x; left; simp [A4]
              · subst x; left; exact hb01A
              · subst x; left; exact hb02A
              · subst x; right; rfl
            calc
              S7.ncard ≤ (A4 ∪ ({b03} : Set X)).ncard := Set.ncard_le_ncard hsub
              _ ≤ A4.ncard + ({b03} : Set X).ncard := Set.ncard_union_le _ _
              _ = A4.ncard + 1 := by simp
              _ ≤ 4 := by omega
          · have hb01A : b01 ∈ A4 := by
              rcases anti_ramsey_partition_four_max_colours_mem_quad_or_eq_pair
                  (x := a0) (y := a1) (z := a2) (w := a3) (b := b01) h01a h01b with h | hpair
              · exact h
              · exact absurd hpair hC01
            have hb02A : b02 ∈ A4 := by
              rcases anti_ramsey_partition_four_max_colours_mem_quad_or_eq_pair
                  (x := a0) (y := a2) (z := a1) (w := a3) (b := b02) h02a h02b with h | hpair
              · exact anti_ramsey_partition_four_max_colours_mem_quad_swap12 a0 a1 a2 a3 b02 h
              · exact absurd hpair hC02
            have hb03A : b03 ∈ A4 := by
              rcases anti_ramsey_partition_four_max_colours_mem_quad_or_eq_pair
                  (x := a0) (y := a3) (z := a1) (w := a2) (b := b03) h03a h03b with h | hpair
              · exact anti_ramsey_partition_four_max_colours_mem_quad_0312 a0 a1 a2 a3 b03 h
              · exact absurd hpair hC03
            have hsub : S7 ⊆ A4 := by
              intro x hx
              simp only [S7, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
              rcases hx with h | h | h | h | h | h | h
              · subst x; simp [A4]
              · subst x; simp [A4]
              · subst x; simp [A4]
              · subst x; simp [A4]
              · subst x; exact hb01A
              · subst x; exact hb02A
              · subst x; exact hb03A
            calc
              S7.ncard ≤ A4.ncard := Set.ncard_le_ncard hsub
              _ ≤ 4 := by omega

  have hrange_sub : Set.range f ⊆ S7 := by
    rintro x ⟨⟨S, hp⟩, rfl⟩
    have hcases := anti_ramsey_partition_four_max_colours_cases S hp.1 hp.2
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl
    · simp [S7, a0]
    · simp [S7, a1]
    · simp [S7, a2]
    · simp [S7, a3]
    · simp [S7, b01]
    · simp [S7, b02]
    · simp [S7, b03]
    · have hc := anti_ramsey_partition_four_max_colours_complement_color_eq f hfree
        ({1, 2} : Finset (Fin 4)) (by decide)
      have hset : (Finset.univ \ ({1, 2} : Finset (Fin 4))) = {0, 3} := by decide
      have hc' : f ⟨({1, 2} : Finset (Fin 4)), hp⟩ = b03 := by
        simpa [b03, hset] using hc
      rw [hc']; simp [S7, b03]
    · have hc := anti_ramsey_partition_four_max_colours_complement_color_eq f hfree
        ({1, 3} : Finset (Fin 4)) (by decide)
      have hset : (Finset.univ \ ({1, 3} : Finset (Fin 4))) = {0, 2} := by decide
      have hc' : f ⟨({1, 3} : Finset (Fin 4)), hp⟩ = b02 := by
        simpa [b02, hset] using hc
      rw [hc']; simp [S7, b02]
    · have hc := anti_ramsey_partition_four_max_colours_complement_color_eq f hfree
        ({2, 3} : Finset (Fin 4)) (by decide)
      have hset : (Finset.univ \ ({2, 3} : Finset (Fin 4))) = {0, 1} := by decide
      have hc' : f ⟨({2, 3} : Finset (Fin 4)), hp⟩ = b01 := by
        simpa [b01, hset] using hc
      rw [hc']; simp [S7, b01]
    · have hc := anti_ramsey_partition_four_max_colours_complement_color_eq f hfree
        ({0, 1, 2} : Finset (Fin 4)) (by decide)
      have hset : (Finset.univ \ ({0, 1, 2} : Finset (Fin 4))) = {3} := by decide
      have hc' : f ⟨({0, 1, 2} : Finset (Fin 4)), hp⟩ = a3 := by
        simpa [a3, hset] using hc
      rw [hc']; simp [S7, a3]
    · have hc := anti_ramsey_partition_four_max_colours_complement_color_eq f hfree
        ({0, 1, 3} : Finset (Fin 4)) (by decide)
      have hset : (Finset.univ \ ({0, 1, 3} : Finset (Fin 4))) = {2} := by decide
      have hc' : f ⟨({0, 1, 3} : Finset (Fin 4)), hp⟩ = a2 := by
        simpa [a2, hset] using hc
      rw [hc']; simp [S7, a2]
    · have hc := anti_ramsey_partition_four_max_colours_complement_color_eq f hfree
        ({0, 2, 3} : Finset (Fin 4)) (by decide)
      have hset : (Finset.univ \ ({0, 2, 3} : Finset (Fin 4))) = {1} := by decide
      have hc' : f ⟨({0, 2, 3} : Finset (Fin 4)), hp⟩ = a1 := by
        simpa [a1, hset] using hc
      rw [hc']; simp [S7, a1]
    · have hc := anti_ramsey_partition_four_max_colours_complement_color_eq f hfree
        ({1, 2, 3} : Finset (Fin 4)) (by decide)
      have hset : (Finset.univ \ ({1, 2, 3} : Finset (Fin 4))) = {0} := by decide
      have hc' : f ⟨({1, 2, 3} : Finset (Fin 4)), hp⟩ = a0 := by
        simpa [a0, hset] using hc
      rw [hc']; simp [S7, a0]

  have hrange_n : (Set.range f).ncard ≤ 4 :=
    (Set.ncard_le_ncard hrange_sub).trans hS7n
  rw [Nat.card_coe_set_eq]
  exact hrange_n

def anti_ramsey_partition_four_max_colours_colouring
    (S : anti_ramsey_partition_four_max_colours_Dom) : Fin 4 :=
  if S.1 = ({0, 1} : Finset (Fin 4)) ∨ S.1 = ({2, 3} : Finset (Fin 4)) then (1 : Fin 4)
  else if S.1 = ({0, 2} : Finset (Fin 4)) ∨ S.1 = ({1, 3} : Finset (Fin 4)) then (2 : Fin 4)
  else if S.1 = ({0, 3} : Finset (Fin 4)) ∨ S.1 = ({1, 2} : Finset (Fin 4)) then (3 : Fin 4)
  else (0 : Fin 4)

lemma anti_ramsey_partition_four_max_colours_colouring_surjective :
    Function.Surjective anti_ramsey_partition_four_max_colours_colouring := by
  decide

lemma anti_ramsey_partition_four_max_colours_colouring_complement :
    ∀ S : anti_ramsey_partition_four_max_colours_Dom,
      anti_ramsey_partition_four_max_colours_colouring S =
      anti_ramsey_partition_four_max_colours_colouring
        ⟨Finset.univ \ S.1,
          ⟨anti_ramsey_partition_four_max_colours_comp_nonempty S.1 S.2.2,
            anti_ramsey_partition_four_max_colours_comp_ne_univ S.1 S.2.1⟩⟩ := by
  decide

lemma anti_ramsey_partition_four_max_colours_colouring_singleton_zero :
    ∀ S : anti_ramsey_partition_four_max_colours_Dom, S.1.card = 1 →
      anti_ramsey_partition_four_max_colours_colouring S = (0 : Fin 4) := by
  decide

lemma anti_ramsey_partition_four_max_colours_colouring_free :
    anti_ramsey_partition_four_max_colours_RPF
      anti_ramsey_partition_four_max_colours_colouring := by
  intro P hcard hdistinct
  have hle : P.parts.card ≤ 4 := by
    have := P.card_parts_le_card
    simpa using this
  have hm : P.parts.card = 2 ∨ P.parts.card = 3 ∨ P.parts.card = 4 := by omega
  rcases hm with hm | hm | hm
  · obtain ⟨A, B, hABne, hparts⟩ := Finset.card_eq_two.mp hm
    have hA : A ∈ P.parts := by rw [hparts]; simp
    have hB : B ∈ P.parts := by rw [hparts]; simp
    have hpAne : A.Nonempty := P.nonempty_of_mem_parts hA
    have hpBne : B.Nonempty := P.nonempty_of_mem_parts hB
    have hdisj : Disjoint A B := P.disjoint hA hB hABne
    have hsup : A ∪ B = (Finset.univ : Finset (Fin 4)) := by
      have := P.sup_parts
      rw [hparts] at this
      simpa using this
    have hBcomp : B = Finset.univ \ A := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · intro hxB
        exact fun hxA => (Finset.disjoint_left.mp hdisj hxA) hxB
      · intro hxnotA
        have hxunion : x ∈ A ∪ B := by rw [hsup]; exact Finset.mem_univ x
        rcases Finset.mem_union.mp hxunion with hxA | hxB
        · exact absurd hxA hxnotA
        · exact hxB
    have hpA : A.Nonempty ∧ A ≠ Finset.univ := by
      refine ⟨hpAne, ?_⟩
      intro hAuniv
      obtain ⟨x, hxB⟩ := hpBne
      have hxA : x ∈ A := by rw [hAuniv]; exact Finset.mem_univ x
      exact (Finset.disjoint_left.mp hdisj hxA) hxB
    have hpB : B.Nonempty ∧ B ≠ Finset.univ := by
      refine ⟨hpBne, ?_⟩
      intro hBuniv
      obtain ⟨x, hxA⟩ := hpAne
      have hxB : x ∈ B := by rw [hBuniv]; exact Finset.mem_univ x
      exact (Finset.disjoint_left.mp hdisj hxA) hxB
    have heq : anti_ramsey_partition_four_max_colours_colouring ⟨A, hpA⟩ =
        anti_ramsey_partition_four_max_colours_colouring ⟨B, hpB⟩ := by
      have hc := anti_ramsey_partition_four_max_colours_colouring_complement ⟨A, hpA⟩
      have hdom : (⟨Finset.univ \ A,
          ⟨anti_ramsey_partition_four_max_colours_comp_nonempty A hpA.2,
            anti_ramsey_partition_four_max_colours_comp_ne_univ A hpA.1⟩⟩ :
          anti_ramsey_partition_four_max_colours_Dom) = ⟨B, hpB⟩ := by
        apply Subtype.ext
        exact hBcomp.symm
      exact hc.trans (congrArg anti_ramsey_partition_four_max_colours_colouring hdom)
    exact hABne (hdistinct hA hB hpA hpB heq)
  · obtain ⟨A, B, C, hAB, hAC, hBC, hparts⟩ := Finset.card_eq_three.mp hm
    have hA : A ∈ P.parts := by rw [hparts]; simp
    have hB : B ∈ P.parts := by rw [hparts]; simp
    have hC : C ∈ P.parts := by rw [hparts]; simp
    have hsum : A.card + B.card + C.card = 4 := by
      have h := P.sum_card_parts
      rw [hparts] at h
      simp [Finset.sum_insert, Finset.sum_singleton, hAB, hAC, hBC] at h
      omega
    have hAp : 1 ≤ A.card := Finset.card_pos.mpr (P.nonempty_of_mem_parts hA)
    have hBp : 1 ≤ B.card := Finset.card_pos.mpr (P.nonempty_of_mem_parts hB)
    have hCp : 1 ≤ C.card := Finset.card_pos.mpr (P.nonempty_of_mem_parts hC)
    have hpair : (A.card = 1 ∧ B.card = 1) ∨ (A.card = 1 ∧ C.card = 1) ∨
        (B.card = 1 ∧ C.card = 1) := by omega
    rcases hpair with ⟨hA1, hB1⟩ | ⟨hA1, hC1⟩ | ⟨hB1, hC1⟩
    · have hpA : A.Nonempty ∧ A ≠ Finset.univ := by
        refine ⟨P.nonempty_of_mem_parts hA, ?_⟩
        intro h; rw [h] at hA1; norm_num at hA1
      have hpB : B.Nonempty ∧ B ≠ Finset.univ := by
        refine ⟨P.nonempty_of_mem_parts hB, ?_⟩
        intro h; rw [h] at hB1; norm_num at hB1
      have h0A := anti_ramsey_partition_four_max_colours_colouring_singleton_zero
        ⟨A, hpA⟩ hA1
      have h0B := anti_ramsey_partition_four_max_colours_colouring_singleton_zero
        ⟨B, hpB⟩ hB1
      have heq : anti_ramsey_partition_four_max_colours_colouring ⟨A, hpA⟩ =
          anti_ramsey_partition_four_max_colours_colouring ⟨B, hpB⟩ := by
        rw [h0A, h0B]
      exact hAB (hdistinct hA hB hpA hpB heq)
    · have hpA : A.Nonempty ∧ A ≠ Finset.univ := by
        refine ⟨P.nonempty_of_mem_parts hA, ?_⟩
        intro h; rw [h] at hA1; norm_num at hA1
      have hpC : C.Nonempty ∧ C ≠ Finset.univ := by
        refine ⟨P.nonempty_of_mem_parts hC, ?_⟩
        intro h; rw [h] at hC1; norm_num at hC1
      have h0A := anti_ramsey_partition_four_max_colours_colouring_singleton_zero
        ⟨A, hpA⟩ hA1
      have h0C := anti_ramsey_partition_four_max_colours_colouring_singleton_zero
        ⟨C, hpC⟩ hC1
      have heq : anti_ramsey_partition_four_max_colours_colouring ⟨A, hpA⟩ =
          anti_ramsey_partition_four_max_colours_colouring ⟨C, hpC⟩ := by
        rw [h0A, h0C]
      exact hAC (hdistinct hA hC hpA hpC heq)
    · have hpB : B.Nonempty ∧ B ≠ Finset.univ := by
        refine ⟨P.nonempty_of_mem_parts hB, ?_⟩
        intro h; rw [h] at hB1; norm_num at hB1
      have hpC : C.Nonempty ∧ C ≠ Finset.univ := by
        refine ⟨P.nonempty_of_mem_parts hC, ?_⟩
        intro h; rw [h] at hC1; norm_num at hC1
      have h0B := anti_ramsey_partition_four_max_colours_colouring_singleton_zero
        ⟨B, hpB⟩ hB1
      have h0C := anti_ramsey_partition_four_max_colours_colouring_singleton_zero
        ⟨C, hpC⟩ hC1
      have heq : anti_ramsey_partition_four_max_colours_colouring ⟨B, hpB⟩ =
          anti_ramsey_partition_four_max_colours_colouring ⟨C, hpC⟩ := by
        rw [h0B, h0C]
      exact hBC (hdistinct hB hC hpB hpC heq)
  · obtain ⟨A, B, C, D, hAB, hAC, hAD, hBC, hBD, hCD, hparts⟩ :=
      Finset.card_eq_four.mp hm
    have hA : A ∈ P.parts := by rw [hparts]; simp
    have hB : B ∈ P.parts := by rw [hparts]; simp
    have hC : C ∈ P.parts := by rw [hparts]; simp
    have hD : D ∈ P.parts := by rw [hparts]; simp
    have hsum : A.card + B.card + C.card + D.card = 4 := by
      have h := P.sum_card_parts
      rw [hparts] at h
      simp [Finset.sum_insert, Finset.sum_singleton, hAB, hAC, hAD, hBC, hBD, hCD] at h
      omega
    have hAp : 1 ≤ A.card := Finset.card_pos.mpr (P.nonempty_of_mem_parts hA)
    have hBp : 1 ≤ B.card := Finset.card_pos.mpr (P.nonempty_of_mem_parts hB)
    have hCp : 1 ≤ C.card := Finset.card_pos.mpr (P.nonempty_of_mem_parts hC)
    have hDp : 1 ≤ D.card := Finset.card_pos.mpr (P.nonempty_of_mem_parts hD)
    have hA1 : A.card = 1 := by omega
    have hB1 : B.card = 1 := by omega
    have hpA : A.Nonempty ∧ A ≠ Finset.univ := by
      refine ⟨P.nonempty_of_mem_parts hA, ?_⟩
      intro h; rw [h] at hA1; norm_num at hA1
    have hpB : B.Nonempty ∧ B ≠ Finset.univ := by
      refine ⟨P.nonempty_of_mem_parts hB, ?_⟩
      intro h; rw [h] at hB1; norm_num at hB1
    have h0A := anti_ramsey_partition_four_max_colours_colouring_singleton_zero
      ⟨A, hpA⟩ hA1
    have h0B := anti_ramsey_partition_four_max_colours_colouring_singleton_zero
      ⟨B, hpB⟩ hB1
    have heq : anti_ramsey_partition_four_max_colours_colouring ⟨A, hpA⟩ =
        anti_ramsey_partition_four_max_colours_colouring ⟨B, hpB⟩ := by
      rw [h0A, h0B]
    exact hAB (hdistinct hA hB hpA hpB heq)

/-- The anti-Ramsey partition number ar*(4) for four vertices equals 4. -/
theorem anti_ramsey_partition_four_max_colours :
    (∃ f : {S : Finset (Fin 4) // S.Nonempty ∧ S ≠ Finset.univ} → Fin 4,
      Function.Surjective f ∧
      ∀ (P : Finpartition (⊤ : Finset (Fin 4))), 2 ≤ P.parts.card →
        ¬ ∀ ⦃s₁ : Finset (Fin 4)⦄, s₁ ∈ P.parts → ∀ ⦃s₂ : Finset (Fin 4)⦄, s₂ ∈ P.parts →
          ∀ (hp₁ : s₁.Nonempty ∧ s₁ ≠ Finset.univ) (hp₂ : s₂.Nonempty ∧ s₂ ≠ Finset.univ),
            f ⟨s₁, hp₁⟩ = f ⟨s₂, hp₂⟩ → s₁ = s₂) ∧
    (∀ {X : Type*} (f : {S : Finset (Fin 4) // S.Nonempty ∧ S ≠ Finset.univ} → X),
      (∀ (P : Finpartition (⊤ : Finset (Fin 4))), 2 ≤ P.parts.card →
        ¬ ∀ ⦃s₁ : Finset (Fin 4)⦄, s₁ ∈ P.parts → ∀ ⦃s₂ : Finset (Fin 4)⦄, s₂ ∈ P.parts →
          ∀ (hp₁ : s₁.Nonempty ∧ s₁ ≠ Finset.univ) (hp₂ : s₂.Nonempty ∧ s₂ ≠ Finset.univ),
            f ⟨s₁, hp₁⟩ = f ⟨s₂, hp₂⟩ → s₁ = s₂) →
      Nat.card (Set.range f) ≤ 4) := by
  constructor
  · exact ⟨anti_ramsey_partition_four_max_colours_colouring,
      anti_ramsey_partition_four_max_colours_colouring_surjective,
      anti_ramsey_partition_four_max_colours_colouring_free⟩
  · intro X f hfree
    exact anti_ramsey_partition_four_max_colours_upper f hfree
