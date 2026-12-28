import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourAvoidTwoItems
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.Ef1FourLargerAssignedBundle
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_four_prescribed_spare_item

Topic: fair_division   Node: 4be1a20f9bb4

Provenance: helper lemma. Open Question 1, Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. See also the discussion of four to seven agents in Section 6 of https://hexagonmath.org/2612.03439v2. Campaign on spare bundles for three known observers.

For m items a bundle is a subset of the item set. Take three arbitrary real-valued set functions v on bundles. A seating, written Available v X R, is a partition into four labeled slots, possibly empty. The three observers take distinct slots with respective bundles R i, the spare slot holds X, and each observer passes EF1 against every slot. The observer values the rival at most as much as their own slot, either directly or after deleting one item of their union from both sides. A shortening is the bundle itself or that bundle minus one item. Fix a specified item c. Some seating has c in the spare.
-/

open EfVacant EfAnchor Finset in
theorem ef1_four_prescribed_spare_item {m : ℕ} (v : TripleProfile m) (c : Fin m) :
    ∃ X R, Available v X R ∧ c ∈ X := by
  let w : TripleProfile m := fun i X => v i (X.erase c)
  obtain ⟨R,s,q⟩ := EfPair.strong w
  let T : Row m := fun i => (R i).erase c
  have t (i) : T i ⊆ R i := erase_subset _ _
  have d i j (ij : i ≠ j) : Disjoint (T i) (T j) :=
    disjoint_of_subset_left (t i) (disjoint_of_subset_right (t j) (s.1 i j ij))
  have hc : c ∈ rest T := mem_filter.mpr ⟨mem_univ _,fun i => notMem_erase _ _⟩
  have p : (rest T).erase c ⊆ rest R := by
    intro g hg
    obtain ⟨ne,hg⟩ := mem_erase.mp hg
    exact mem_filter.mpr ⟨mem_univ _,fun i h => (mem_filter.mp hg).2 i (mem_erase.mpr ⟨ne,h⟩)⟩
  refine ⟨_,T,complete d ?_ ?_,hc⟩
  · intro i
    have k := q i _ p
    change v i (((rest T).erase c).erase c) ≤ v i (T i) at k
    rw [erase_idem] at k
    exact (test_iff (rest_free T i).symm).mpr (.inl ⟨_,.inr ⟨c,hc,rfl⟩,k⟩)
  intro i j
  by_cases ij : i = j
  · subst j; exact .inl le_rfl
  by_cases hj : (T j).Nonempty
  · obtain ⟨g,hg⟩ := hj
    have l := Finset.ssubset_of_ssubset_of_subset (erase_ssubset hg) (t j)
    have k := s.2 i j ij _ l
    have nc : c ∉ (T j).erase g := fun h => notMem_erase _ _ (mem_of_mem_erase h)
    change v i (((T j).erase g).erase c) ≤ v i (T i) at k
    rw [erase_eq_of_notMem nc] at k
    exact (test_iff (d _ _ ij)).mpr (.inl ⟨_,.inr ⟨g,hg,rfl⟩,k⟩)
  rw [not_nonempty_iff_eq_empty.mp hj]
  have lo : v i ∅ ≤ v i (T i) := by
    simpa [w,T] using q i ∅ (empty_subset _)
  exact .inl lo
