import AFTD.Prelude
import AFTD.Kb.Tcs.UlamRobustStructure
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamRobustPopular
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamRarePositionCharge

/-!
# ulam_dense_anticode

Topic: combinatorics   Node: 0cd4e12f0839

Provenance: original. Related work: IN-3772. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. The dense analogue of the exact size and equality question. Obtained during the small support reduction of the local problem. Theorems 1.1 and 1.2 of arXiv:2612.40620 require diameter at most d.

For a family of permutations on n labels, suppose every member has Ulam distance greater than d from at most one 128th of the family. If n>2^51 d^6 and the size is at least n falling d, the family consists exactly of all permutations fixing one order on n−d labels.
-/

namespace ULocal
open UBound Finset

lemma power {m e : ℕ} (he : 0 < e) (hn : 2^51 * e^6 < m) :
    2^50*e^6*m^(e-1) < m.descFactorial e := by
  have quad : 4*e^2 < m := by
    refine lt_of_le_of_lt (Nat.mul_le_mul ?_ (Nat.pow_le_pow_right he (show 2 ≤ 6 by decide))) hn
    norm_num
  have pw : 0 < m^(e-1) := Nat.pow_pos (by omega)
  have low : 2 * (2^50*e^6*m^(e-1)) < m^e := by
    calc
      _ = 2^51*e^6*m^(e-1) := by ring
      _ < m*m^(e-1) := Nat.mul_lt_mul_of_pos_right hn pw
      _ = m^e := by rw [← pow_succ', show e - 1 + 1 = e by omega]
  have high := desc_lower quad
  omega

lemma sharp {m e M : ℕ} {ι : Type} [DecidableEq ι] (u : ι → Word m)
    (F : Finset ι) (room : 2^51*e^6 < m) (anti : Dense u F e)
    (cap : Cap u F M) (mp : 0 < M) (big : M*m.descFactorial e ≤ F.card) :
    ∃ R : Pool m, ∃ b : Word m, R.card = e ∧ ∀ i ∈ F, Same (u i) b (univ \ R) := by
  classical
  by_cases z : e = 0
  · subst e
    rw [Nat.descFactorial_zero, mul_one] at big
    obtain ⟨a,ha⟩ := card_pos.mp (mp.trans_le big)
    refine ⟨∅,u a,card_empty,?_⟩
    intro i hi
    let D (j : ι) := F.filter fun k => 0 < UBound.dist (u j) (u k) univ
    have neg : ¬ F ⊆ D i ∪ D a := by
      intro sub
      have ni : 128*(D i).card ≤ F.card := anti i hi
      have na : 128*(D a).card ≤ F.card := anti a ha
      have := (card_le_card sub).trans (card_union_le _ _)
      omega
    obtain ⟨j,hj,miss⟩ := not_subset.mp neg
    have ai : Same (u i) (u j) univ :=
      UBound.same_zero (Nat.eq_zero_of_not_pos fun h =>
        miss (mem_union_left _ (mem_filter.mpr ⟨hj,h⟩)))
    have aa : Same (u a) (u j) univ :=
      UBound.same_zero (Nat.eq_zero_of_not_pos fun h =>
        miss (mem_union_right _ (mem_filter.mpr ⟨hj,h⟩)))
    rw [sdiff_empty]
    exact ai.trans aa.symm
  have he := Nat.pos_of_ne_zero z
  obtain ⟨R,h,b,eq,inside⟩ := ulam_robust_structure u F he (by omega) anti cap
    (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (power he room) mp) big)
  have quad : 4*e^2 < m := by
    refine lt_of_le_of_lt (Nat.mul_le_mul ?_ (Nat.pow_le_pow_right he (show 2 ≤ 6 by decide))) room
    norm_num
  have zero : h = 0 := by
    by_contra! h0
    have small := ulam_lifted_ball_strict (F.image u) b R (Nat.pos_of_ne_zero h0) eq quad
      (by rintro _ hw; obtain ⟨i,hi,rfl⟩ := mem_image.mp hw; exact inside i hi)
    exact (Nat.mul_lt_mul_of_pos_left small mp).not_ge (big.trans (cap F Subset.rfl))
  exact ⟨R,b,by omega,fun i hi => UBound.same_zero (by have := inside i hi; omega)⟩

end ULocal

open Finset UBound

theorem ulam_dense_anticode {n d : ℕ} (F : Fam n) (room : 2^51*d^6 < n)
    (anti : ∀ a ∈ F, 128*(F.filter fun b => d < UBound.dist a b univ).card ≤ F.card)
    (big : n.descFactorial d ≤ F.card) :
    ∃ (Q : Pool n) (b : Word n), Q.card = d ∧ F = cylinder b Q := by
  have cap : ULocal.Cap id F 1 := by intro S _; simp
  obtain ⟨Q,b,eq,agree⟩ := ULocal.sharp id F room anti cap (by decide) (by simpa using big)
  refine ⟨Q,b,eq,eq_of_subset_of_card_le (fun a ha => mem_cylinder.mpr (agree a ha)) ?_⟩
  rw [card_cylinder,eq]
  exact big
