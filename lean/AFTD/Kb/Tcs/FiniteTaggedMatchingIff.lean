import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# finite_tagged_matching_iff

Topic: graphs   Node: 2c3385ec6e0e

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. Transfer from odd labels to initial labels by divisibility.

For finite index and tag types and a preorder of requirements, give each index a demand D and capacity C, each with its own optional tag d or c. A permutation matching each demand to a larger or equal capacity and preserving every present demand tag exists exactly under the following condition. For every upward closed predicate U there are natural budgets b per tag with total at most the excess number of capacities over demands in U, requiring that excess to be nonnegative. For each tag t and every upward closed V containing U, among elements of V outside U the number of demands tagged t is at most the number of capacities tagged t plus b t.
-/

open Classical in
theorem finite_tagged_matching_iff {ι α β : Type*} [Fintype ι] [Fintype β] [Preorder α]
    (D C : ι → α) (d c : ι → Option β) :
    (∃ e : Equiv.Perm ι, ∀ i, D i ≤ C (e i) ∧
      ∀ t, d i = some t → c (e i) = some t) ↔
    ∀ U : α → Prop, Monotone U → ∃ b : β → ℕ,
      (Finset.univ.filter fun i => U (D i)).card + ∑ t, b t ≤
        (Finset.univ.filter fun i => U (C i)).card ∧
      ∀ t, ∀ V : α → Prop, Monotone V → (∀ x, U x → V x) →
        (Finset.univ.filter fun i => d i = some t ∧ ¬U (D i) ∧ V (D i)).card ≤
          (Finset.univ.filter fun i => c i = some t ∧ ¬U (C i) ∧ V (C i)).card + b t := by
  classical
  have joinBound (s : Finset ι) (T : β → Finset ι) (tag : ι → Option β)
      (ht : ∀ t i, i ∈ T t → tag i = some t)
      (hs : ∀ t i, i ∈ T t → i ∉ s) :
      (s ∪ Finset.univ.biUnion T).card = s.card + ∑ t, (T t).card := by
    have hpair : (↑(Finset.univ : Finset β) : Set β).PairwiseDisjoint T := by
      intro a _ b _ hab
      exact Finset.disjoint_left.mpr fun {i} hia hib =>
        hab (Option.some.inj ((ht a i hia).symm.trans (ht b i hib)))
    have hdis : Disjoint s (Finset.univ.biUnion T) := by
      refine Finset.disjoint_left.mpr ?_
      intro i hi h
      obtain ⟨t, _, ht'⟩ := Finset.mem_biUnion.mp h
      exact hs t i ht' hi
    rw [Finset.card_union_of_disjoint hdis, Finset.card_biUnion hpair]
  constructor
  · rintro ⟨e, he⟩ U hu
    let X := Finset.univ.filter fun i => U (D i)
    let Y := Finset.univ.filter fun i => U (C i)
    let T := fun t => Finset.univ.filter fun i =>
      d i = some t ∧ ¬U (D i) ∧ U (C (e i))
    refine ⟨fun t => (T t).card, ?_, ?_⟩
    · change X.card + ∑ t, (T t).card ≤ Y.card
      rw [← joinBound X T d (fun _ _ hi => (Finset.mem_filter.mp hi).2.1)
        (fun _ _ hi hix => (Finset.mem_filter.mp hi).2.2.1 (Finset.mem_filter.mp hix).2)]
      apply Finset.card_le_card_of_injOn e _ e.injective.injOn
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hi with hx | ht
      · exact hu (he i).1 (Finset.mem_filter.mp hx).2
      obtain ⟨t, _, hit⟩ := Finset.mem_biUnion.mp ht
      exact (Finset.mem_filter.mp hit).2.2.2
    · intro t V hv _
      let S := Finset.univ.filter fun i => d i = some t ∧ ¬U (D i) ∧ V (D i)
      let R := Finset.univ.filter fun i => c i = some t ∧ ¬U (C i) ∧ V (C i)
      have hsub : (S.image e) ⊆ R ∪ (T t).image e := by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨_, hd, hn, hv'⟩ := Finset.mem_filter.mp hi
        by_cases hh : U (C (e i))
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, hn, hh⟩, rfl⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (he i).2 t hd, hh, hv (he i).1 hv'⟩)
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Finset.card_image_of_injective _ e.injective,
        Finset.card_image_of_injective _ e.injective] at hcard
      exact hcard
  · intro h
    let N := fun i => Finset.univ.filter fun j =>
      D i ≤ C j ∧ ∀ t, d i = some t → c j = some t
    have hall : ∀ S : Finset ι, S.card ≤ (S.biUnion N).card := by
      intro S
      let U := fun x => ∃ i ∈ S, d i = none ∧ D i ≤ x
      let V := fun t x => U x ∨ ∃ i ∈ S, d i = some t ∧ D i ≤ x
      have hu : Monotone U := by
        rintro x y hxy ⟨i, hi, hd, hix⟩
        exact ⟨i, hi, hd, hix.trans hxy⟩
      have hv (t) : Monotone (V t) := by
        rintro x y hxy (hx | ⟨i, hi, hd, hix⟩)
        · exact Or.inl (hu hxy hx)
        · exact Or.inr ⟨i, hi, hd, hix.trans hxy⟩
      have hUdef (x : α) : U x ↔ ∃ i ∈ S, d i = none ∧ D i ≤ x := Iff.rfl
      have hVdef (t : β) (x : α) : V t x ↔ U x ∨ ∃ i ∈ S, d i = some t ∧ D i ≤ x := Iff.rfl
      clear_value V U
      obtain ⟨b, hb, ht⟩ := h U hu
      let X := Finset.univ.filter fun i => U (D i)
      let Y := Finset.univ.filter fun j => U (C j)
      let A := fun t => Finset.univ.filter fun i => d i = some t ∧ ¬U (D i) ∧ V t (D i)
      let B := fun t => Finset.univ.filter fun j => c j = some t ∧ ¬U (C j) ∧ V t (C j)
      have hsub : S ⊆ X ∪ Finset.univ.biUnion A := by
        intro i hi
        by_cases hui : U (D i)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui⟩)
        cases hdi : d i with
        | none => exact (hui ((hUdef _).2 ⟨i, hi, hdi, le_rfl⟩)).elim
        | some t =>
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨t, Finset.mem_univ _, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hdi, hui, (hVdef t _).2 (Or.inr ⟨i, hi, hdi, le_rfl⟩)⟩⟩)
      have hcap : Y ∪ Finset.univ.biUnion B ⊆ S.biUnion N := by
        intro j hj
        rcases Finset.mem_union.mp hj with hy | hbj
        · obtain ⟨i, hi, hd, hij⟩ := (hUdef _).1 (Finset.mem_filter.mp hy).2
          exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hij, by simp [hd]⟩⟩
        · obtain ⟨t, _, hjt⟩ := Finset.mem_biUnion.mp hbj
          obtain ⟨_, hc, hn, hv'⟩ := Finset.mem_filter.mp hjt
          obtain ⟨i, hi, hd, hij⟩ := ((hVdef t _).1 hv').resolve_left hn
          exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hij, by simp [hd, hc]⟩⟩
      refine (Finset.card_le_card hsub).trans (le_trans ?_ (Finset.card_le_card hcap))
      rw [joinBound X A d (fun _ _ hi => (Finset.mem_filter.mp hi).2.1)
            (fun _ _ hi hix => (Finset.mem_filter.mp hi).2.2.1 (Finset.mem_filter.mp hix).2),
          joinBound Y B c (fun _ _ hi => (Finset.mem_filter.mp hi).2.1)
            (fun _ _ hi hiy => (Finset.mem_filter.mp hi).2.2.1 (Finset.mem_filter.mp hiy).2)]
      have hsum : (∑ t, (A t).card) ≤ ∑ t, ((B t).card + b t) :=
        Finset.sum_le_sum fun t _ => ht t (V t) (hv t) (fun _ hx => (hVdef t _).2 (Or.inl hx))
      rw [Finset.sum_add_distrib] at hsum
      change X.card + ∑ t, b t ≤ Y.card at hb
      omega
    obtain ⟨f, hf, hm⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hall
    exact ⟨Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩,
      fun i => (Finset.mem_filter.mp (hm i)).2⟩
