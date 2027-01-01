import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# finite_repack_matching_iff

Topic: graphs   Node: 87d6145601d4

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. Transfer from odd labels to initial labels by divisibility.

For two lists of demands and capacities indexed by the same finite type with values in a preorder, fix a subset S of the indices. There is a permutation matching all demands to dominating capacities if and only if for each upward closed predicate U there is a permutation matching the demands outside S and leaving at least as many capacities in U for S as there are demands in S in U. The permutation in the latter condition can vary with U.
-/

open Classical in
theorem finite_repack_matching_iff {ι α : Type*} [Fintype ι] [Preorder α]
    (D C : ι → α) (S : Finset ι) :
    (∃ e : Equiv.Perm ι, ∀ i, D i ≤ C (e i)) ↔
    ∀ U : α → Prop, Monotone U → ∃ e : Equiv.Perm ι,
      (∀ i ∉ S, D i ≤ C (e i)) ∧
      (S.filter fun i => U (D i)).card ≤ (S.filter fun i => U (C (e i))).card := by
  classical
  constructor
  · rintro ⟨e,he⟩ U hu
    refine ⟨e,fun i _ => he i,Finset.card_le_card ?_⟩
    intro i hi
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨h,hu (he i) h'⟩
  intro h
  let N (i : ι) := Finset.univ.filter fun y => D i ≤ C y
  have hall : ∀ X : Finset ι, X.card ≤ (X.biUnion N).card := by
    intro X
    have gen : ∃ U : α → Prop, ∀ a, U a ↔ ∃ i ∈ X, i ∈ S ∧ D i ≤ a :=
      ⟨fun a => ∃ i ∈ X, i ∈ S ∧ D i ≤ a,fun _ => Iff.rfl⟩
    obtain ⟨U,hU⟩ := gen
    have hu : Monotone U := by
      intro a b hab hua
      obtain ⟨i,hi,hs,hle⟩ := (hU a).mp hua
      exact (hU b).mpr ⟨i,hi,hs,hle.trans hab⟩
    obtain ⟨e,he,hc⟩ := h U hu
    let Y := S.filter fun i => U (C (e i))
    have hc' : (X ∩ S).card ≤ Y.card := by
      refine le_trans (Finset.card_le_card ?_) hc
      intro i hi
      obtain ⟨hx,hs⟩ := Finset.mem_inter.mp hi
      exact Finset.mem_filter.mpr ⟨hs,(hU _).mpr ⟨i,hx,hs,le_rfl⟩⟩
    have dis : Disjoint Y (X \ S) := by
      exact Finset.disjoint_left.mpr fun _ hy hs =>
        (Finset.mem_sdiff.mp hs).2 (Finset.mem_filter.mp hy).1
    have bound : (Y ∪ (X \ S)).card ≤ (X.biUnion N).card := by
      apply Finset.card_le_card_of_injOn e _ e.injective.injOn
      intro i hi
      rcases Finset.mem_union.mp hi with hy | hx
      · obtain ⟨j,hj,_,hle⟩ := (hU _).mp (Finset.mem_filter.mp hy).2
        exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hle⟩⟩
      obtain ⟨hx,hs⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_biUnion.mpr ⟨i,hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he i hs⟩⟩
    rw [Finset.card_union_of_disjoint dis] at bound
    have hsplit := Finset.card_inter_add_card_sdiff X S
    omega
  obtain ⟨f,hf,hf'⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hall
  exact ⟨Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩,
    fun i => (Finset.mem_filter.mp (hf' i)).2⟩
