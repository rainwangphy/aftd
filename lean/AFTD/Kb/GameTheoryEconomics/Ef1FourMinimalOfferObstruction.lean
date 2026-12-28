import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourLargerAssignedBundle
import AFTD.Kb.GameTheoryEconomics.Ef1FourDisjointSpare
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_four_minimal_offer_obstruction

Topic: fair_division   Node: 66f3b02a013e

Provenance: helper lemma. Open Question 1, Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. See also the discussion of four to seven agents in Section 6 of https://hexagonmath.org/2612.03439v2. Campaign on spare bundles for three known observers.

For m items a bundle is a subset of the item set. Take three arbitrary real-valued set functions v on bundles. A seating, written Available v X R, is a partition into four labeled slots, possibly empty. The three observers take distinct slots with respective bundles R i, the spare slot holds X, and each observer passes EF1 against every slot. The observer values the rival at most as much as their own slot, either directly or after deleting one item of their union from both sides. A shortening is the bundle itself or that bundle minus one item. Offers v D means there are three pairwise disjoint bundles outside D, each strictly preferred to D by its corresponding observer, with no exhaustion requirement. A bundle z is possible if it is a shortening of the spare in some seating for v. With five items there is a profile v and a three-item bundle D with no offers, while every proper subset of D admits offers, and no shortening of D is possible.
-/

namespace EfBadOffer
open Finset EfVacant EfAnchor
abbrev U := Bag 5
def D : U := {0,1,2}
def E : U := {3,4}
def n (X : U) := (X ∩ D).card
def score : Fin 3 → U → ℕ := fun i X =>
  if i = 0 then
    if ¬ X ⊆ D ∨ D ⊆ X then 2 else if X = ∅ then 1 else 0
  else if n X ≥ 2 then 1 else if n X ≥ 1 then
    if X ⊆ D then 2 else 3
  else if E ⊆ X then 2 else 0

def value : TripleProfile 5 := fun i X => score i X

lemma split : ∀ X : U, (¬ X ⊆ D) → (X ∩ E).Nonempty := by
  intro X h
  obtain ⟨a,hx,hd⟩ := not_subset.mp h
  exact ⟨a,mem_inter.mpr ⟨hx, (show ∀ g : Fin 5, g ∉ D → g ∈ E by decide) _ hd⟩⟩

lemma no : ¬ Offers value D := by
  rintro ⟨B,_,_,gt⟩
  have h := gt 0
  simp only [value,Nat.cast_lt] at h
  have a : score 0 D = 2 := by decide
  rw [a] at h
  simp [score] at h
  split at h <;> norm_num at h
  split at h <;> norm_num at h

lemma give (S A B C : U)
    (d : Disjoint S A ∧ Disjoint S B ∧ Disjoint S C ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (e : value 0 S < value 0 A ∧ value 1 S < value 1 B ∧ value 2 S < value 2 C) :
    Offers value S := by
  obtain ⟨d1,d2,d3,d4,d5,d6⟩ := d
  obtain ⟨e1,e2,e3⟩ := e
  refine ⟨![A,B,C],?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact d1
    · exact d2
    · exact d3
  · intro i j
    fin_cases i <;> fin_cases j <;> intro ij <;> first
      | exact False.elim (ij rfl)
      | exact d4
      | exact d5
      | exact d6
      | exact d4.symm
      | exact d5.symm
      | exact d6.symm
  · intro i
    fin_cases i
    · exact e1
    · exact e2
    · exact e3

lemma small (S : U) (h : S ⊂ D) : Offers value S := by
  have mem : S ∈ D.powerset.erase D := mem_erase.mpr ⟨h.ne,mem_powerset.mpr h.1⟩
  have list : D.powerset.erase D = ({∅,{0},{1},{2},{0,1},{0,2},{1,2}} : Finset U) := by decide
  rw [list] at mem
  simp only [mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply give _ {3} {0} {1} (by decide)
    simp only [value,Nat.cast_lt]
    decide
  · apply give _ ∅ {1,3} {2,4} (by decide)
    simp only [value,Nat.cast_lt]
    decide
  · apply give _ ∅ {0,3} {2,4} (by decide)
    simp only [value,Nat.cast_lt]
    decide
  · apply give _ ∅ {0,3} {1,4} (by decide)
    simp only [value,Nat.cast_lt]
    decide
  · apply give _ ∅ {2} E (by decide)
    simp only [value,Nat.cast_lt]
    decide
  · apply give _ ∅ {1} E (by decide)
    simp only [value,Nat.cast_lt]
    decide
  · apply give _ ∅ {0} E (by decide)
    simp only [value,Nat.cast_lt]
    decide

variable {X Y : U}

lemma mono (s : Short Y X) : Y ⊆ X := by
  rcases s with rfl|⟨g,_,rfl⟩
  · exact Subset.rfl
  exact erase_subset _ _

lemma short (s : Short Y X) (W : U) : (X ∩ W).card ≤ (Y ∩ W).card + 1 := by
  rcases s with rfl|⟨g,_,rfl⟩
  · omega
  have d : X ∩ W ⊆ insert g (X.erase g ∩ W) := by
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    by_cases e : x = g
    · exact mem_insert.mpr (.inl e)
    exact mem_insert.mpr (.inr (mem_inter.mpr ⟨mem_erase.mpr ⟨e,a⟩,b⟩))
  exact (card_le_card d).trans (card_insert_le _ _)

lemma sum_le (d : Disjoint X Y) (A : U) : (X ∩ A).card + (Y ∩ A).card ≤ A.card := by
  have e : Disjoint (X ∩ A) (Y ∩ A) := disjoint_of_subset_left inter_subset_left
    (disjoint_of_subset_right inter_subset_left d)
  rw [← card_union_of_disjoint e]
  exact card_le_card (union_subset inter_subset_right inter_subset_right)


lemma one {R : Row 5} (h : Available value X R) (big : 2 ≤ n X)
    (i : I) (hi : i ≠ 0) : 1 ≤ n (R i) := by
  have d := apart2 h 0 i (Ne.symm hi)
  have low (Z) (s : Short Z (R 0)) : n Z ≤ 1 := by
    have bound := sum_le (apart h 0) D
    have cut := card_le_card (inter_subset_inter (mono s) (Subset.refl D))
    have dd : D.card = 3 := by decide
    unfold n at *
    omega
  have nf : ¬ E ⊆ R i := by
    intro f
    have small' (Z) (s : Short Z (R 0)) : score 0 Z < 2 := by
      have inside : Z ⊆ D := by
        by_contra hs
        obtain ⟨a,ha⟩ := split Z hs
        obtain ⟨hz,he⟩ := mem_inter.mp ha
        exact disjoint_left.mp d (mono s hz) (f he)
      have ne : ¬ D ⊆ Z := by
        intro inc
        have e := low Z s
        rw [n,inter_eq_right.mpr inc,show D.card = 3 by decide] at e
        omega
      simp [score,inside,ne]
      split <;> decide
    have high (Z) (s : Short Z (R i)) : score 0 Z = 2 := by
      have p := short s E
      rw [inter_eq_right.mpr f,show E.card = 2 by decide] at p
      have out : ¬ Z ⊆ D := by
        intro z
        obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (Z ∩ E).card by omega)
        obtain ⟨hz,he⟩ := mem_inter.mp ha
        exact disjoint_left.mp (show Disjoint D E by decide) (z hz) he
      simp [score,out]
    rcases (test_iff d).mp (h.2.2 0 i) with ⟨Z,s,le⟩|⟨Z,s,le⟩
    · simp only [value,Nat.cast_le] at le
      rw [high Z s] at le
      exact not_le.mpr (small' _ (.inl rfl)) le
    simp only [value,Nat.cast_le] at le
    rw [high _ (.inl rfl)] at le
    exact not_le.mpr (small' _ s) le
  by_contra! bad
  have null (Z) (s : Short Z (R i)) : score i Z = 0 := by
    have b : n Z ≤ n (R i) :=
      card_le_card (inter_subset_inter (mono s) (Subset.refl D))
    have ne : ¬ E ⊆ Z := fun e => nf (e.trans (mono s))
    simp [score,hi,ne,show ¬ n Z ≥ 2 by omega,show ¬ n Z ≥ 1 by omega]
  have pos (Z) (s : Short Z X) : 0 < score i Z := by
    have e := short s D
    have b : 1 ≤ n Z := by unfold n at *; omega
    simp [score,hi,b]
    split_ifs <;> decide
  rcases (test_iff (apart h i).symm).mp (h.2.1 i) with ⟨Z,s,le⟩|⟨Z,s,le⟩
  · simp only [value,Nat.cast_le] at le
    rw [null _ (.inl rfl)] at le
    exact not_le.mpr (pos Z s) le
  simp only [value,Nat.cast_le] at le
  rw [null Z s] at le
  exact not_le.mpr (pos _ (.inl rfl)) le

lemma bad (Z) (s : Short Z D) : ¬ possible value Z := by
  rintro ⟨X,R,h,sub⟩
  have big : 2 ≤ n X := by
    have bound := short s D
    rw [inter_self,show D.card = 3 by decide] at bound
    have b := card_le_card (inter_subset_inter (mono sub) (Subset.refl D))
    unfold n
    omega
  have one1 := one h big 1 (by decide)
  have one2 := one h big 2 (by decide)
  have d := disjoint_union_right.mpr ⟨apart h 1,apart h 2⟩
  have b := sum_le d D
  rw [union_inter_distrib_right,card_union_of_disjoint
    (disjoint_of_subset_left inter_subset_left
      (disjoint_of_subset_right inter_subset_left (apart2 h 1 2 (by decide)))),
    show D.card = 3 by decide] at b
  unfold n at big one1 one2
  omega

end EfBadOffer

open EfVacant EfAnchor Finset in
theorem ef1_four_minimal_offer_obstruction :
    ∃ (v : TripleProfile 5) (D : Bag 5), D.card = 3 ∧ ¬ Offers v D ∧
      (∀ S, S ⊂ D → Offers v S) ∧ ∀ Z, Short Z D → ¬ possible v Z :=
  ⟨EfBadOffer.value,EfBadOffer.D,by decide,EfBadOffer.no,EfBadOffer.small,EfBadOffer.bad⟩
