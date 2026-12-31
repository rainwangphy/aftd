import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrMarginalSandwich
import AFTD.Kb.GameTheoryEconomics.EjrPavSatisfiesEjr

/-!
# ejr_marginal_adjacent

Topic: social_choice   Node: d3a0a7e1577f

Provenance: helper lemma. IN-3681, OP-22. Compare the single-size PAV guarantee of arXiv:1407.8269 Theorem 10, the two adjacent sizes of arXiv:2302.01989 Proposition 8 and ejr_pav_four_window. Experiments 96415, 96427 and 96429 test the bound on every remaining harmonic increment without requiring global score maximization.

For any finite approval profile A and k less than the candidate count m, some nested committees of sizes k and k+1 both satisfy bounded, the upper bound n divided by one plus current size on every remaining harmonic score increment.
-/

open Finset EJRGain EJRHarm

theorem ejr_marginal_adjacent {n m k : ℕ} (A : Fin n → Finset (Fin m)) (hk : k < m) :
    ∃ W V : Finset (Fin m), W.card = k ∧ V.card = k+1 ∧ W ⊆ V ∧ bounded A W ∧ bounded A V := by
  have km : k+1 ≤ (univ : Finset (Fin m)).card := by rw [card_univ,Fintype.card_fin]; exact hk
  obtain ⟨U,_,hu⟩ := exists_subset_card_eq km
  let F : Finset (Finset (Fin m)) := univ.filter fun W => W.card = k+1
  obtain ⟨V,fv,maxV⟩ := F.exists_max_image (score A) ⟨U,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  have sz : V.card = k+1 := (mem_filter.mp fv).2
  have opt : ∀ T : Finset (Fin m), T.card = V.card → score A T ≤ score A V := fun T ht =>
    maxV T (mem_filter.mpr ⟨mem_univ _,ht.trans sz⟩)
  have pos : 0 < V.card := by omega
  have bd : ∑ c ∈ V, loss A V c ≤ ∑ _ ∈ V, (n : ℚ)/V.card := by
    rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (V.card : ℚ) ≠ 0)]
    exact all_loss A V
  obtain ⟨d,dv,le⟩ := exists_le_of_sum_le (card_pos.mp pos) bd
  have sw : (V.erase d).card = k := by rw [card_erase_of_mem dv]; omega
  refine ⟨V.erase d,V,sw,sz,erase_subset ..,?_,best A opt⟩
  intro c out
  have t := opt (insert c (V.erase d)) (by rw [card_insert_of_notMem out,sw,sz])
  rw [sw]
  rw [loss,sz,Nat.cast_add,Nat.cast_one] at le
  linarith
