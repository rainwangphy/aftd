import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrMarginalSandwich
import AFTD.Kb.GameTheoryEconomics.EjrMarginalAdjacent
import AFTD.Kb.GameTheoryEconomics.EjrPavSatisfiesEjr

/-!
# ejr_marginal_incompatible

Topic: social_choice   Node: 8c35ede0e930

Provenance: original. Related work: IN-3681, OP-22. Compare the single-size PAV guarantee of arXiv:1407.8269 Theorem 10, the two adjacent sizes of arXiv:2302.01989 Proposition 8 and ejr_pav_four_window. Experiments 96415, 96427 and 96429 test the bound on every remaining harmonic increment without requiring global score maximization.

There exists a function A assigning to each of the 595 voters in Fin 595 a finite subset of the eight candidates in Fin 8, such that no finite candidate subsets W and V of Fin 8 satisfy all five conditions simultaneously. The five conditions are that W has size 5, V has size 7, W is a subset of V, bounded A W holds, and bounded A V holds. Here bounded is the bound on every omitted candidate’s harmonic gain defined in EJRGain, with EJRGain.Choice an abbreviation for Fin 8.
-/

namespace EJRGain
open Finset EJRHarm
abbrev Choice := Fin 8
abbrev Bloc := Fin 110 ⊕ Fin 221 ⊕ Fin 264
def X : Finset Choice := {0,1,2,3,4}
def Y : Finset Choice := {5,6}
def Z : Finset Choice := {7}
def vote : Bloc → Finset Choice
  | .inl _ => Y ∪ Z
  | .inr (.inl _) => X ∪ Z
  | .inr (.inr _) => X ∪ Y
noncomputable def indices : Bloc ≃ Fin 595 := Fintype.equivOfCardEq (by simp)
noncomputable def election (i : Fin 595) := vote (indices.symm i)
def count (P W : Finset Choice) := (P ∩ W).card
def val (x y z : ℕ) : ℚ :=
  110*harmonic (y+z) + (221*harmonic (x+z) + 264*harmonic (x+y))
lemma countUnion {P Q : Finset Choice} (dis : Disjoint P Q) (W : Finset Choice) :
    count (P ∪ Q) W = count P W + count Q W := by
  unfold count
  rw [union_inter_distrib_right,card_union_of_disjoint (dis.mono inter_subset_left inter_subset_left)]
lemma totals (W : Finset Choice) : count X W + count Y W + count Z W = W.card := by
  rw [← countUnion (by decide : Disjoint X Y),
    ← countUnion (by decide : Disjoint (X ∪ Y) Z),show X ∪ Y ∪ Z = univ by decide]
  simp [count]
lemma eval (W : Finset Choice) : score election W = val (count X W) (count Y W) (count Z W) := by
  have eq : score election W = ∑ i, harmonic (count (vote i) W) := by
    unfold score
    refine (Fintype.sum_equiv indices _ _ ?_).symm
    intro i
    simp [election,count]
  rw [eq,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [vote,countUnion (by decide : Disjoint Y Z),countUnion (by decide : Disjoint X Z),
    countUnion (by decide : Disjoint X Y),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,val]
  norm_num

lemma extra {P W : Finset Choice} {c : Choice} (out : c ∉ W) :
    count P (insert c W) = if c ∈ P then count P W + 1 else count P W := by
  by_cases h : c ∈ P
  · have eq : P ∩ insert c W = insert c (P ∩ W) := by ext; simp; grind
    simp only [count,eq,card_insert_of_notMem (fun hx => out (mem_inter.mp hx).2),if_pos h]
  have eq : P ∩ insert c W = P ∩ W := by ext; simp; grind
  simp [count,h,eq]

lemma missing {P W : Finset Choice} (lt : count P W < P.card) : ∃ c ∈ P, c ∉ W := by
  apply not_subset.mp
  intro sub
  exact lt.ne (by rw [count,inter_eq_left.mpr sub])

def admissible (k x y z : ℕ) : Prop :=
  (x < 5 → (221:ℚ)/(x+z+1) + 264/(x+y+1) ≤ 595/(k+1)) ∧
  (y < 2 → (110:ℚ)/(y+z+1) + 264/(x+y+1) ≤ 595/(k+1)) ∧
  (z < 1 → (110:ℚ)/(y+z+1) + 221/(x+z+1) ≤ 595/(k+1))

lemma estimates (W : Finset Choice) (h : bounded election W) :
    admissible W.card (count X W) (count Y W) (count Z W) := by
  have add (c : Choice) (out : c ∉ W) := h c out
  have xy : Disjoint X Y := by decide
  have xz : Disjoint X Z := by decide
  have yz : Disjoint Y Z := by decide
  refine ⟨?_,?_,?_⟩
  · intro l
    obtain ⟨c,x,o⟩ := missing (P:=X) (W:=W) (by rwa [show X.card = 5 by decide])
    have t := add c o
    rw [eval,eval,extra o,extra o,extra o,if_pos x,if_neg (disjoint_left.mp xy x),
      if_neg (disjoint_left.mp xz x)] at t
    simp only [val,Nat.add_right_comm _ 1 _,harmonic_succ,Nat.cast_add,Nat.cast_one] at t
    norm_num at t
    simp only [div_eq_mul_inv] at t ⊢
    linarith only [t]
  · intro l
    obtain ⟨c,y,o⟩ := missing (P:=Y) (W:=W) (by rwa [show Y.card = 2 by decide])
    have t := add c o
    rw [eval,eval,extra o,extra o,extra o,if_pos y,if_neg (disjoint_left.mp xy.symm y),
      if_neg (disjoint_left.mp yz y)] at t
    simp only [val,Nat.add_right_comm _ 1 _,← Nat.add_assoc,harmonic_succ,Nat.cast_add,Nat.cast_one] at t
    norm_num at t
    simp only [div_eq_mul_inv] at t ⊢
    linarith only [t]
  · intro l
    obtain ⟨c,z,o⟩ := missing (P:=Z) (W:=W) (by rwa [show Z.card = 1 by decide])
    have t := add c o
    rw [eval,eval,extra o,extra o,extra o,if_pos z,if_neg (disjoint_left.mp xz.symm z),
      if_neg (disjoint_left.mp yz.symm z)] at t
    simp only [val,← Nat.add_assoc,harmonic_succ,Nat.cast_add,Nat.cast_one] at t
    norm_num at t
    simp only [div_eq_mul_inv] at t ⊢
    linarith only [t]

lemma five (W : Finset Choice) (sz : W.card = 5) (ok : bounded election W) : 0 < count Z W := by
  have h := estimates W ok
  have t := totals W
  have y : count Y W ≤ 2 := (card_le_card inter_subset_left).trans (by decide : Y.card ≤ 2)
  by_contra! hz
  have z : count Z W = 0 := by omega
  have cases : (count X W = 5 ∧ count Y W = 0) ∨ (count X W = 4 ∧ count Y W = 1) ∨
      (count X W = 3 ∧ count Y W = 2) := by omega
  rcases cases with (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩) <;> norm_num [sz,admissible,a,b,z] at h

lemma seven (W : Finset Choice) (sz : W.card = 7) (ok : bounded election W) : count Z W = 0 := by
  have h := estimates W ok
  have t := totals W
  have x : count X W ≤ 5 := (card_le_card inter_subset_left).trans (by decide : X.card ≤ 5)
  have y : count Y W ≤ 2 := (card_le_card inter_subset_left).trans (by decide : Y.card ≤ 2)
  have r : count Z W ≤ 1 := (card_le_card inter_subset_left).trans (by decide : Z.card ≤ 1)
  by_contra! hz
  have z : count Z W = 1 := by omega
  have cases : (count X W = 5 ∧ count Y W = 1) ∨ (count X W = 4 ∧ count Y W = 2) := by omega
  rcases cases with (⟨a,b⟩|⟨a,b⟩) <;> norm_num [sz,admissible,a,b,z] at h
end EJRGain

open EJRGain Finset

theorem ejr_marginal_incompatible :
    ∃ A : Fin 595 → Finset (Fin 8), ¬ ∃ W V : Finset (Fin 8),
      W.card = 5 ∧ V.card = 7 ∧ W ⊆ V ∧ bounded A W ∧ bounded A V := by
  refine ⟨election,?_⟩
  rintro ⟨W,V,w,v,s,h,t⟩
  have le : count Z W ≤ count Z V := card_le_card (inter_subset_inter_left s)
  exact (five W w h).not_ge (le.trans (seven V v t).le)
