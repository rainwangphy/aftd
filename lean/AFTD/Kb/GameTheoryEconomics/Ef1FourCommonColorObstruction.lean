import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourDisjointSpare
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.Ef1FourLargerAssignedBundle

/-!
# ef1_four_common_color_obstruction

Topic: fair_division   Node: 7b2d225d673a

Provenance: helper lemma. Open Question 1, Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. See also the discussion of four to seven agents in Section 6 of https://hexagonmath.org/2612.03439v2. Campaign on spare bundles for three known observers.

For m items a bundle is a subset of the item set. Take three arbitrary real-valued set functions v on bundles. A seating, written Available v X R, is a partition into four labeled slots, possibly empty. The three observers take distinct slots with respective bundles R i, the spare slot holds X, and each observer passes EF1 against every slot. The observer values the rival at most as much as their own slot, either directly or after deleting one item of their union from both sides. A shortening is the bundle itself or that bundle minus one item. For four items there exist three identical observers and the coloring by emptiness (0 for empty and 1 for nonempty) such that no seating has a shortening of each of the four bundles in one common color.
-/

namespace EfMono
open Finset EfVacant
set_option maxHeartbeats 850000

def score (X : Bag 4) : ℝ := if 0 ∈ X then 2 else if X = ∅ then 1 else 0
def color (X : Bag 4) : Fin 2 := if X = ∅ then 0 else 1
def values : TripleProfile 4 := fun _ => score

variable {X : Bag 4} {T : Fin 3 → Bag 4}

lemma cover (h : Available values X T) (g : Fin 4) :
    g ∈ X ∨ g ∈ T 0 ∨ g ∈ T 1 ∨ g ∈ T 2 := by
  obtain ⟨⟨A,part,f,inj,t,ne,rfl,eq⟩,_⟩ := h
  obtain ⟨k,hk,_⟩ := part g
  have a := ne 0
  have b := ne 1
  have c := ne 2
  have u : f 0 ≠ f 1 := fun e => (by decide : (0 : Fin 3) ≠ 1) (inj e)
  have w : f 0 ≠ f 2 := fun e => (by decide : (0 : Fin 3) ≠ 2) (inj e)
  have r : f 1 ≠ f 2 := fun e => (by decide : (1 : Fin 3) ≠ 2) (inj e)
  have e : k = t ∨ k = f 0 ∨ k = f 1 ∨ k = f 2 := by omega
  rw [eq,eq,eq]
  rcases e with rfl|rfl|rfl|rfl <;> tauto

lemma total (h : Available values X T) :
    X.card + (T 0).card + (T 1).card + (T 2).card = 4 := by
  have e : X ∪ T 0 ∪ T 1 ∪ T 2 = univ := by
    ext g
    simp only [mem_union, mem_univ]
    have := cover h g
    tauto
  have e1 := disjoint_union_left.mpr ⟨apart h 1,EfAnchor.apart2 h 0 1 (by decide)⟩
  have e2 := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨apart h 2,EfAnchor.apart2 h 0 2 (by decide)⟩,
      EfAnchor.apart2 h 1 2 (by decide)⟩
  rw [← card_union_of_disjoint (apart h 0), ← card_union_of_disjoint e1,
    ← card_union_of_disjoint e2, e, card_univ, Fintype.card_fin]

lemma bound {c : Fin 2} {Z : Bag 4} (s : Short Z X) (h : color Z = c) :
    (c = 0 ∧ X.card ≤ 1) ∨ (c = 1 ∧ 1 ≤ X.card) := by
  subst c
  by_cases empty : Z = ∅
  · left
    refine ⟨by simp [color,empty],?_⟩
    have z : Z.card = 0 := by simp [empty]
    rcases s with rfl|⟨g,hg,rfl⟩
    · omega
    have := card_erase_add_one hg
    omega
  · right
    refine ⟨by simp [color,empty],?_⟩
    have sub : Z ⊆ X := by
      rcases s with rfl|⟨g,_,rfl⟩
      · exact Subset.rfl
      exact erase_subset _ _
    exact (card_pos.mpr (nonempty_iff_ne_empty.mpr empty)).trans_le (card_le_card sub)

lemma need_zero {A B : Bag 4} (a : A.card = 1) (b : B.card = 1) (z : 0 ∈ B)
    (ok : Test score A B) : 0 ∈ A := by
  obtain ⟨x,rfl⟩ := card_eq_one.mp a
  obtain ⟨y,rfl⟩ := card_eq_one.mp b
  have zy := mem_singleton.mp z
  subst y
  by_contra bad
  have hx : (0 : Fin 4) ≠ x := fun e => bad (mem_singleton.mpr e)
  rcases ok with ok|⟨g,hg,ok⟩
  · norm_num [score,hx] at ok
  simp only [mem_union,mem_singleton] at hg
  rcases hg with rfl|rfl <;> norm_num [score,hx,Ne.symm hx] at ok

lemma no_common :
    ¬ ∃ X T c, Available values X T ∧ (∃ Z, Short Z X ∧ color Z = c) ∧
      ∀ i, ∃ Z, Short Z (T i) ∧ color Z = c := by
  rintro ⟨X,T,c,h,⟨Z,s,e⟩,r⟩
  have u := bound s e
  have w (i : Fin 3) :
      (c = 0 ∧ (T i).card ≤ 1) ∨ (c = 1 ∧ 1 ≤ (T i).card) := by
    obtain ⟨Y,y,hc⟩ := r i
    exact bound y hc
  have b0 := w 0
  have b1 := w 1
  have b2 := w 2
  have n := total h
  have x : X.card = 1 := by omega
  have t (i : Fin 3) : (T i).card = 1 := by
    have opts : i = 0 ∨ i = 1 ∨ i = 2 :=
      (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i
    rcases opts with rfl|rfl|rfl <;> omega
  have forced (i : Fin 3) : 0 ∈ T i := by
    rcases cover h 0 with z|z|z|z
    · exact need_zero (t i) x z (h.2.1 i)
    · exact need_zero (t i) (t 0) z (h.2.2 i 0)
    · exact need_zero (t i) (t 1) z (h.2.2 i 1)
    exact need_zero (t i) (t 2) z (h.2.2 i 2)
  exact disjoint_left.mp (EfAnchor.apart2 h 0 1 (by decide)) (forced 0) (forced 1)

end EfMono

open EfVacant Finset in
theorem ef1_four_common_color_obstruction :
    ∃ (v : TripleProfile 4) (color : Bag 4 → Fin 2), (∀ i j, v i = v j) ∧
      (∀ X, color X = if X = ∅ then 0 else 1) ∧
      ¬ ∃ X T c, Available v X T ∧ (∃ Z, Short Z X ∧ color Z = c) ∧
        ∀ i, ∃ Z, Short Z (T i) ∧ color Z = c :=
  ⟨EfMono.values,EfMono.color,fun _ _ => rfl,fun _ => rfl,EfMono.no_common⟩
