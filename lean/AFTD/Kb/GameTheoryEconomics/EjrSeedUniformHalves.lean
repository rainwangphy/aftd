import AFTD.Prelude

/-!
# ejr_seed_uniform_halves

Topic: social_choice   Node: 2abaa1d1a568

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. Experiment 95015, testing the rounding of dual loads for ejr_prepaid_seed_alternative. This concerns the array calculation. It leaves the unrestricted alternative open.

In the three-row system on six-subsets of eighteen labels, any exact fractional filling with three anchor doses gives each anchor one dose and each label half a dose.
-/

open Finset

theorem ejr_seed_uniform_halves (c : Fin 18 → ℚ) (b : Fin 3 → ℚ)
    (hb : ∑ i, b i = 3)
    (fill : ∀ i (J : Finset (Fin 18)), J.card = 6 → b i + ∑ j ∈ J, c j = 4) :
    (∀ i, b i = 1) ∧ ∀ j, c j = 1/2 := by
  have same (j : Fin 18) : c j = c 0 := by
    have room : 5 ≤ ((univ.erase (0 : Fin 18)).erase j).card := by
      refine le_trans ?_ pred_card_le_card_erase
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      decide
    obtain ⟨T,sub,num⟩ := exists_subset_card_eq room
    have jn : j ∉ T := fun hj => (mem_erase.mp (sub hj)).1 rfl
    have zn : (0 : Fin 18) ∉ T := fun hz =>
      (mem_erase.mp (mem_erase.mp (sub hz)).2).1 rfl
    have a := fill 0 (insert j T) (by rw [card_insert_of_notMem jn,num])
    have d := fill 0 (insert 0 T) (by rw [card_insert_of_notMem zn,num])
    rw [sum_insert jn] at a
    rw [sum_insert zn] at d
    linarith only [a,d]
  obtain ⟨J,_,num⟩ := exists_subset_card_eq
    (show 6 ≤ (univ : Finset (Fin 18)).card by simp)
  have eq (i : Fin 3) : b i = b 0 := by
    linarith only [fill i J num,fill 0 J num]
  have total : (∑ i, b i) = ∑ _i : Fin 3, b 0 := sum_congr rfl fun i _ => eq i
  rw [hb,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  norm_num at total
  have one (i : Fin 3) : b i = 1 := by linarith only [total,eq i]
  have sum : (∑ j ∈ J, c j) = ∑ _j ∈ J, c 0 := sum_congr rfl fun j _ => same j
  rw [sum_const,num,nsmul_eq_mul] at sum
  norm_num at sum
  refine ⟨one,?_⟩
  intro j
  linarith only [fill 0 J num,one 0,sum,same j]
