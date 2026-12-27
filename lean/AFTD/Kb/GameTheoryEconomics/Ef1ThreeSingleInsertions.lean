import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1MonochromaticRetractions

/-!
# ef1_three_single_insertions

Topic: fair_division   Node: 8d439372315d

Provenance: helper lemma. Local approach to OP-4560 using partial assignments as in https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Experiments 82751, 82753, 82763 and 82766 on three and four marked slots. The matching criterion works with any finite number of observers or slots.

Choose one item in each of three distinct slots of a disjoint family. If retaining any one of those three items and removing the other two permits an injection of observers into favorite slots, retaining all three items together permits an EF1 injection with at most one total deletion per comparison. The observer and slot sets are arbitrary finite sets. All favorite and EF1 comparisons include every unassigned slot as a rival.
-/

open Finset Classical in
theorem ef1_three_single_insertions {I J G : Type*} [Fintype I] [Fintype J] [DecidableEq G]
    (v : I → Finset G → ℝ) (A : J → Finset G)
    (hd : ∀ j k, j ≠ k → Disjoint (A j) (A k))
    (x y z : J) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (g : J → G) (hg : ∀ j ∈ ({x,y,z} : Finset J), g j ∈ A j)
    (hyp : ∀ r ∈ ({x,y,z} : Finset J),
      let B := fun j : J =>
        if j ∈ ({x,y,z} : Finset J) ∧ j ≠ r then (A j).erase (g j) else A j
      ∃ f : I → J, Function.Injective f ∧ ∀ i j, v i (B j) ≤ v i (B (f i))) :
    ∃ f : I → J, Function.Injective f ∧ ∀ i j,
      v i (A j) ≤ v i (A (f i)) ∨
        ∃ a ∈ A (f i) ∪ A j, v i ((A j).erase a) ≤ v i ((A (f i)).erase a) := by
  apply ef1_monochromatic_retractions v A hd
  intro C
  let S : Finset J := {x,y,z}
  have size : S.card = 3 := by simp [S,xy,xz,yz]
  -- Erase at two marks of the same color and leave the third mark intact.
  have lt : (univ : Finset Bool).card < S.card := by simp [size]
  obtain ⟨p,hp,q,hq,pq,eq⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (f := C) lt (fun _ _ => mem_univ _)
  have one : ((S.erase p).erase q).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨pq.symm,hq⟩),card_erase_of_mem hp,size]
  obtain ⟨r,hr⟩ := card_eq_one.mp one
  have mr : r ∈ (S.erase p).erase q := by rw [hr]; exact mem_singleton_self _
  have rs := (mem_erase.mp (mem_erase.mp mr).2).2
  let B (j : J) := if j ∈ S ∧ j ≠ r then (A j).erase (g j) else A j
  obtain ⟨f,hf,hv⟩ := hyp r rs
  refine ⟨B,C p,f,?_,hf,hv⟩
  intro j
  by_cases e : j ∈ S ∧ j ≠ r
  · refine Or.inr ⟨?_,g j,hg j e.1,if_pos e⟩
    by_cases jp : j = p
    · exact congrArg C jp
    by_cases jq : j = q
    · exact (congrArg C jq).trans eq.symm
    have m : j ∈ (S.erase p).erase q := mem_erase.mpr ⟨jq,mem_erase.mpr ⟨jp,e.1⟩⟩
    exact (e.2 (by simpa [hr] using m)).elim
  exact Or.inl (if_neg e)
