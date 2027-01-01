import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BordaTwoRankSumsObstruction

/-!
# rank_pair_anchored_three_obstruction

Topic: social_choice   Node: 431d9836e6da

Provenance: helper lemma. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2, https://arxiv.org/pdf/2612.15764#page=17. Experiment 99767. The obstructed list is Example 3.3 of arXiv:2608.01442.

There are two permutations of the six ranks and two rows with sums ten and zero, holding the highest second rank and lowest first rank respectively, such that transferring three from the first of those rows to the other fails to give a sum of two permutations.
-/

theorem rank_pair_anchored_three_obstruction :
    ∃ (A B : Equiv.Perm (Fin 6)) (x y : Fin 6), (B x).val+1 = 6 ∧ (A y).val = 0 ∧ x ≠ y ∧
      (A x).val + (B x).val = 10 ∧ (A y).val + (B y).val = 0 ∧
      ¬ ∃ C D : Equiv.Perm (Fin 6), ∀ i,
        (C i).val + (D i).val + (if i = x then 3 else 0) =
        (A i).val + (B i).val + (if i = y then 3 else 0) := by
  let A := Equiv.refl (Fin 6)
  let B : Equiv.Perm (Fin 6) := (Equiv.swap 1 2).trans (Equiv.swap 3 4)
  refine ⟨A,B,5,0,by decide,by decide,by decide,by decide,by decide,?_⟩
  rintro ⟨C,D,h⟩
  obtain ⟨F,shape,_,_,no⟩ := borda_two_rank_sums_obstruction 6 le_rfl
  refine no ⟨![C,D],fun i => ?_⟩
  have e := h i
  rw [Fin.sum_univ_two,shape]
  change (C i).val + (D i).val ≤ _
  have price : (A i).val + (B i).val + (if i = 0 then 3 else 0) =
      (if i.val < 3 then 3 else if i.val < 6 then 7 else 2*i.val) + (if i = 5 then 3 else 0) := by
    revert e
    intro _
    fin_cases i <;> decide
  omega
