import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers

/-!
# ef1_four_empty_spare_obstruction

Topic: fair_division   Node: 3711b6c47220

Provenance: helper lemma. Open Question 1, Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. See also the discussion of four to seven agents in Section 6 of https://hexagonmath.org/2612.03439v2. Campaign on spare bundles for three known observers.

For m items a bundle is a subset of the item set. Take three arbitrary real-valued set functions v on bundles. A seating, written Available v X R, is a partition into four labeled slots, possibly empty. The three observers take distinct slots with respective bundles R i, the spare slot holds X, and each observer passes EF1 against every slot. The observer values the rival at most as much as their own slot, either directly or after deleting one item of their union from both sides. A shortening is the bundle itself or that bundle minus one item. For four items there exists a profile v with each observer valuing every bundle at minus its size, and no Available v X R with X empty.
-/

open EfVacant Finset in
theorem ef1_four_empty_spare_obstruction :
    ∃ v : TripleProfile 4, (∀ i X, v i X = -(X.card : ℝ)) ∧
      ¬ ∃ R, Available v ∅ R := by
  let v : TripleProfile 4 := fun _ X => -(X.card : ℝ)
  refine ⟨v,fun _ _ => rfl,?_⟩
  rintro ⟨R,h⟩
  have small (i : Fin 3) : (R i).card ≤ 1 := by
    have bad (Y : Bag 4) (l : v i ∅ ≤ v i Y) : Y = ∅ := by
      simpa [v] using l
    rcases h.2.1 i with a|⟨g,hg,a⟩
    · simp [bad _ a]
    simp only [erase_empty] at a
    have e := bad _ a
    have t : R i ⊆ {g} := by
      intro x hx
      by_contra miss
      have hx' := mem_erase.mpr ⟨(show x ≠ g from fun eq => miss (mem_singleton.mpr eq)),hx⟩
      rw [e] at hx'
      exact notMem_empty _ hx'
    simpa using card_le_card t
  obtain ⟨A,p,f,inj,t,ne,empty,eq⟩ := h.1
  have owner (g : Fin 4) : ∃ i, g ∈ R i := by
    obtain ⟨j,hj,_⟩ := p g
    have jt : j ≠ t := by
      rintro rfl
      rw [← empty] at hj
      exact notMem_empty _ hj
    have a := ne 0
    have b := ne 1
    have c := ne 2
    have d : f 0 ≠ f 1 := inj.ne (by decide)
    have e : f 0 ≠ f 2 := inj.ne (by decide)
    have k : f 1 ≠ f 2 := inj.ne (by decide)
    have y : j = f 0 ∨ j = f 1 ∨ j = f 2 := by omega
    rcases y with rfl|rfl|rfl
    · exact ⟨0,by rwa [eq]⟩
    · exact ⟨1,by rwa [eq]⟩
    exact ⟨2,by rwa [eq]⟩
  choose o ho using owner
  have imb : Function.Injective o := by
    intro x y hxy
    have hx := ho x
    rw [hxy] at hx
    exact card_le_one.mp (small (o y)) x hx y (ho y)
  have false_card := Fintype.card_le_of_injective o imb
  simp at false_card
