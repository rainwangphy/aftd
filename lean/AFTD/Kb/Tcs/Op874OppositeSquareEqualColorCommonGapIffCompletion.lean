import AFTD.Prelude
import AFTD.Kb.Tcs.Op874SquareEqualColorForcesCommonGap

/-!
# op874_opposite_square_equal_color_common_gap_iff_completion

Topic: graphs   Node: 16300a58fa8c

Provenance: helper lemma. Four-port extension for OP-874 using the local criterion of arXiv:2610.41950, Lemma 2.1; experiments 43543, 43546, 43547, and 43551.

Let all four outside colors around a square be a. At each port prescribe a forbidden pair excluding a, with opposite pairs disjoint. A six-color local square state exists with all six colors at each vertex, disjoint exposed pairs at every square edge, and outside exposed pairs avoiding the prescribed pairs, if and only if the union of the two forbidden pairs at opposite ports 0 and 2 equals the union of those at ports 1 and 3. Hidden ports are outside, forward and backward.
-/

set_option maxHeartbeats 1000000

theorem in1276_opposite_pairs_have_distinct_representatives
    {Ω : Type*} [DecidableEq Ω] (U : Fin 4 → Finset Ω)
    (hsize : ∀ v, (U v).card = 2)
    (hpair0 : Disjoint (U 0) (U 2)) (hpair1 : Disjoint (U 1) (U 3)) :
    ∃ e : Fin 4 → Ω, Function.Injective e ∧ ∀ v, e v ∈ U v := by
  apply (Finset.all_card_le_biUnion_card_iff_exists_injective U).1
  intro S
  have hs4 : S.card ≤ 4 := by simpa using Finset.card_le_univ S
  have htriple : ∀ T : Finset (Fin 4), 3 ≤ T.card →
      (0 ∈ T ∧ 2 ∈ T) ∨ (1 ∈ T ∧ 3 ∈ T) := by decide
  by_cases hempty : S.Nonempty
  · obtain ⟨v, hv⟩ := hempty
    have htwo : 2 ≤ (S.biUnion U).card := by
      have hle := Finset.card_le_card (Finset.subset_biUnion_of_mem U hv)
      rw [hsize v] at hle
      exact hle
    by_cases hsmall : S.card ≤ 2
    · omega
    · have hlarge : 3 ≤ S.card := by omega
      rcases htriple S hlarge with ⟨h0,h2⟩ | ⟨h1,h3⟩
      · have hsub : U 0 ∪ U 2 ⊆ S.biUnion U :=
          Finset.union_subset (Finset.subset_biUnion_of_mem U h0) (Finset.subset_biUnion_of_mem U h2)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hpair0, hsize 0, hsize 2] at hle
        omega
      · have hsub : U 1 ∪ U 3 ⊆ S.biUnion U :=
          Finset.union_subset (Finset.subset_biUnion_of_mem U h1) (Finset.subset_biUnion_of_mem U h3)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hpair1, hsize 1, hsize 3] at hle
        omega
  · have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    simp [hS]

theorem in1276_rainbow_square_equal_color_construction
    (a q : Fin 6) (U : Fin 4 → Finset (Fin 6))
    (haq : a ≠ q) (havoid : ∀ i, a ∉ U i) (hq : ∀ i, q ∉ U i)
    (hpair0 : Disjoint (U 0) (U 2)) (hpair1 : Disjoint (U 1) (U 3))
    (e : Fin 4 → Fin 6) (heinj : Function.Injective e) (he : ∀ i, e i ∈ U i) :
    ∃ h : Fin 4 → Fin 3 → Fin 6,
      ∀ v : Fin 4,
        ({a, e v, e (v-1), h v 0, h v 1, h v 2} : Finset (Fin 6)).card = 6 ∧
        Disjoint ({h v 0, h v 2} : Finset (Fin 6)) {h (v+1) 0, h (v+1) 1} ∧
        Disjoint (U v) ({h v 1, h v 2} : Finset (Fin 6)) := by
  let h : Fin 4 → Fin 3 → Fin 6 := fun v => ![e (v+1),e (v+2),q]
  have hea (i : Fin 4) : e i ≠ a := by
    intro heq
    exact havoid i (heq ▸ he i)
  have heq (i : Fin 4) : e i ≠ q := by
    intro heq
    exact hq i (heq ▸ he i)
  have hae (i : Fin 4) : a ≠ e i := (hea i).symm
  have hqe (i : Fin 4) : q ≠ e i := (heq i).symm
  have e01 : e 0 ≠ e 1 := fun h' => (by decide : (0 : Fin 4) ≠ 1) (heinj h')
  have e02 : e 0 ≠ e 2 := fun h' => (by decide : (0 : Fin 4) ≠ 2) (heinj h')
  have e03 : e 0 ≠ e 3 := fun h' => (by decide : (0 : Fin 4) ≠ 3) (heinj h')
  have e12 : e 1 ≠ e 2 := fun h' => (by decide : (1 : Fin 4) ≠ 2) (heinj h')
  have e13 : e 1 ≠ e 3 := fun h' => (by decide : (1 : Fin 4) ≠ 3) (heinj h')
  have e23 : e 2 ≠ e 3 := fun h' => (by decide : (2 : Fin 4) ≠ 3) (heinj h')
  have hcross0 := Finset.disjoint_left.mp hpair0
  have hcross1 := Finset.disjoint_left.mp hpair1
  have hm0 : e 2 ∉ U 0 := fun hm => hcross0 hm (he 2)
  have hm1 : e 3 ∉ U 1 := fun hm => hcross1 hm (he 3)
  have hm2 : e 0 ∉ U 2 := fun hm => hcross0 (he 0) hm
  have hm3 : e 1 ∉ U 3 := fun hm => hcross1 (he 1) hm
  have hneg : (-1 : Fin 4) = 3 := by decide
  refine ⟨h, ?_⟩
  intro v
  fin_cases v <;>
    simp [h, hneg, hea, hae, heq, hqe, haq, Ne.symm haq, e01, e02, e03, e12, e13, e23,
      Ne.symm e01, Ne.symm e02, Ne.symm e03, Ne.symm e12, Ne.symm e13, Ne.symm e23,
      Finset.disjoint_left, hq, hm0, hm1, hm2, hm3] <;> aesop

theorem in1276_opposite_square_equal_color_sufficiency
    (a : Fin 6) (U : Fin 4 → Finset (Fin 6))
    (hsize : ∀ v, (U v).card = 2) (havoid : ∀ v, a ∉ U v)
    (hpair0 : Disjoint (U 0) (U 2)) (hpair1 : Disjoint (U 1) (U 3))
    (hunion : U 0 ∪ U 2 = U 1 ∪ U 3) :
    ∃ e : Fin 4 → Fin 6, ∃ h : Fin 4 → Fin 3 → Fin 6,
      ∀ v : Fin 4,
        ({a,e v,e (v-1),h v 0,h v 1,h v 2} : Finset (Fin 6)).card = 6 ∧
        Disjoint ({h v 0,h v 2} : Finset (Fin 6)) {h (v+1) 0,h (v+1) 1} ∧
        Disjoint (U v) ({h v 1,h v 2} : Finset (Fin 6)) := by
  have hs : (U 0 ∪ U 2).card = 4 := by
    rw [Finset.card_union_of_disjoint hpair0, hsize 0, hsize 2]
  have hlt : (U 0 ∪ U 2).card < ((Finset.univ : Finset (Fin 6)).erase a).card := by
    rw [hs]
    simp
  obtain ⟨q, hqa, hqS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hqa' : q ≠ a := (Finset.mem_erase.mp hqa).1
  have hqS' : q ∉ U 1 ∪ U 3 := by simpa [← hunion] using hqS
  have hq (v : Fin 4) : q ∉ U v := by
    fin_cases v
    · intro hm; exact hqS (Finset.mem_union_left _ hm)
    · intro hm; exact hqS' (Finset.mem_union_left _ hm)
    · intro hm; exact hqS (Finset.mem_union_right _ hm)
    · intro hm; exact hqS' (Finset.mem_union_right _ hm)
  obtain ⟨e, heinj, he⟩ := in1276_opposite_pairs_have_distinct_representatives U hsize hpair0 hpair1
  obtain ⟨h, hh⟩ := in1276_rainbow_square_equal_color_construction a q U hqa'.symm havoid hq hpair0 hpair1 e heinj he
  exact ⟨e,h,hh⟩

theorem op874_opposite_square_equal_color_common_gap_iff_completion
    (a : Fin 6) (U : Fin 4 → Finset (Fin 6))
    (hsize : ∀ v, (U v).card = 2) (havoid : ∀ v, a ∉ U v)
    (hpair0 : Disjoint (U 0) (U 2)) (hpair1 : Disjoint (U 1) (U 3)) :
    (let o : Fin 4 → Fin 6 := fun _ => a
     ∃ e : Fin 4 → Fin 6, ∃ h : Fin 4 → Fin 3 → Fin 6,
      ∀ v : Fin 4,
        ({o v, e v, e (v-1), h v 0, h v 1, h v 2} : Finset (Fin 6)).card = 6 ∧
        Disjoint ({h v 0, h v 2} : Finset (Fin 6)) {h (v+1) 0, h (v+1) 1} ∧
        Disjoint (U v) ({h v 1, h v 2} : Finset (Fin 6))) ↔ U 0 ∪ U 2 = U 1 ∪ U 3 := by
  constructor
  · rintro ⟨e,h,hprop⟩
    exact op874_square_equal_color_forces_common_gap a U hsize havoid hpair0 hpair1 e h
      (fun v => (hprop v).1) (fun v => (hprop v).2.1) (fun v => (hprop v).2.2)
  · intro hunion
    exact in1276_opposite_square_equal_color_sufficiency a U hsize havoid hpair0 hpair1 hunion
