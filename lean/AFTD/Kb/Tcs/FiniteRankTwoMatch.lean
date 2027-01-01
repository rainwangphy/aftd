import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteUpsetCountsMatch
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# finite_rank_two_match

Topic: graphs   Node: 4e9492271cc1

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

Let d,c take values in finite sets of natural numbers on a common finite index type. Suppose all c values have at most two members. For each demand value D attained by d, suppose at least as many c values as d values contain D. Also assume for any finite set P of natural numbers that at least as many c values as d values intersect P. Both comparisons count indices with multiplicity. Then some permutation sends each index to one whose c value contains its d value.
-/

theorem finite_rank_two_match {ι : Type*} [Fintype ι] (d c : ι → Finset ℕ)
    (rank : ∀ i, (c i).card ≤ 2)
    (principal : ∀ P ∈ Finset.univ.image d,
      (Finset.univ.filter fun i => P ⊆ d i).card ≤ (Finset.univ.filter fun i => P ⊆ c i).card)
    (single : ∀ P : Finset ℕ,
      (Finset.univ.filter fun i => ∃ p ∈ P, p ∈ d i).card ≤
        (Finset.univ.filter fun i => ∃ p ∈ P, p ∈ c i).card) :
    ∃ e : Equiv.Perm ι, ∀ i, d i ⊆ c (e i) := by
  classical
  refine finite_upset_counts_match d c ?_
  intro U hu
  have up {R T : Finset ℕ} (h : R ⊆ T) (u : U R) : U T := hu (show R ≤ T from h) u
  by_cases emp : U ∅
  · exact Finset.card_le_card fun i _ =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,up (Finset.empty_subset (c i)) emp⟩
  let P := (Finset.univ.biUnion d).filter fun p => U {p}
  let S := (Finset.univ.image d).filter fun R => U R ∧ ¬ ∃ p ∈ P, p ∈ R
  let H := fun f : ι → Finset ℕ => Finset.univ.filter fun i => ∃ p ∈ P, p ∈ f i
  let B := fun (f : ι → Finset ℕ) (R : Finset ℕ) => Finset.univ.filter fun i => R ⊆ f i
  have cover : (Finset.univ.filter fun i => U (d i)) ⊆ H d ∪ S.biUnion (B d) := by
    intro i hi
    obtain ⟨m,u⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_union.mpr
    by_cases h : ∃ p ∈ P, p ∈ d i
    · exact Or.inl (Finset.mem_filter.mpr ⟨m,h⟩)
    exact Or.inr (Finset.mem_biUnion.mpr ⟨d i,
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem d m,u,h⟩,
      Finset.mem_filter.mpr ⟨m,Finset.Subset.refl _⟩⟩)
  have included : H c ∪ S.biUnion (B c) ⊆ Finset.univ.filter fun i => U (c i) := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hi with h|h
    · obtain ⟨p,hp,mem⟩ := (Finset.mem_filter.mp h).2
      exact up (Finset.singleton_subset_iff.mpr mem) (Finset.mem_filter.mp hp).2
    obtain ⟨R,hr,mem⟩ := Finset.mem_biUnion.mp h
    exact up (Finset.mem_filter.mp mem).2 (Finset.mem_filter.mp hr).2.1
  have rigid (R : Finset ℕ) (hr : R ∈ S) (i : ι) (hi : i ∈ B c R) : R = c i := by
    obtain ⟨m,u,h⟩ := Finset.mem_filter.mp hr
    have nz : R.card ≠ 0 := by
      intro eq
      rw [Finset.card_eq_zero.mp eq] at u
      exact emp u
    have no : R.card ≠ 1 := by
      intro eq
      obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp eq
      obtain ⟨j,hj,e⟩ := Finset.mem_image.mp m
      have t : p ∈ Finset.univ.biUnion d :=
        Finset.mem_biUnion.mpr ⟨j,hj,by simp [e]⟩
      exact h ⟨p,Finset.mem_filter.mpr ⟨t,u⟩,Finset.mem_singleton_self p⟩
    exact Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp hi).2
      ((rank i).trans (by omega))
  have dis : (S : Set (Finset ℕ)).PairwiseDisjoint (B c) := by
    intro R hr T ht ne
    refine Finset.disjoint_left.mpr ?_
    intro i a b
    exact ne ((rigid R hr i a).trans (rigid T ht i b).symm)
  have sep : Disjoint (H c) (S.biUnion (B c)) := by
    refine Finset.disjoint_left.mpr ?_
    intro i a b
    obtain ⟨R,hr,mem⟩ := Finset.mem_biUnion.mp b
    apply (Finset.mem_filter.mp hr).2.2
    rw [rigid R hr i mem]
    exact (Finset.mem_filter.mp a).2
  calc
    _ ≤ (H d ∪ S.biUnion (B d)).card := Finset.card_le_card cover
    _ ≤ (H d).card + (S.biUnion (B d)).card := Finset.card_union_le _ _
    _ ≤ (H d).card + ∑ R ∈ S, (B d R).card := Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ (H c).card + ∑ R ∈ S, (B c R).card :=
      Nat.add_le_add (single P) (Finset.sum_le_sum fun R hr => principal R (Finset.mem_filter.mp hr).1)
    _ = (H c ∪ S.biUnion (B c)).card := by rw [Finset.card_union_of_disjoint sep,Finset.card_biUnion dis]
    _ ≤ _ := Finset.card_le_card included
