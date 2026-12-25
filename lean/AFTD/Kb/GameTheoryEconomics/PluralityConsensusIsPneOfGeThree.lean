import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PluralityDictatorshipMech
import AFTD.Kb.GameTheoryEconomics.IsMetricVotingPne
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.PluralityConsensusOutcomeOfGeThree
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# plurality_consensus_is_pne_of_ge_three

Topic: social_choice   Node: 064c21acb3ef

Provenance: helper lemma. arXiv:2612.38211 Theorem 3.4

For natural numbers n ≥ 3 and m > 0, a metric space S, candidate locations y : Fin m → S, voter locations x : Fin n → S, and any candidate c_star : Fin m, the consensus strategy profile where every voter reports c_star is a pure Nash equilibrium is_metric_voting_pne of the Plurality+Dictatorship mechanism plurality_dictatorship_mech n m hm.
-/

open Classical in
lemma plurality_consensus_is_pne_of_ge_three_deviation {n m : ℕ} (hn : 3 ≤ n) (hm : 0 < m)
    (c_star : Fin m) (i : Fin n) (c : Fin m) :
    plurality_dictatorship_mech n m hm (Function.update (fun _ => c_star) i c) = c_star := by
  by_cases hc : c = c_star
  · rw [hc, Function.update_eq_self]
    exact plurality_consensus_outcome_of_ge_three (S := ℝ) hn hm c_star
  · have h_score : ∀ d : Fin m,
        (Finset.univ.filter (fun (j : Fin n) => Function.update (fun _ => c_star) i c j = d)).card =
          if d = c_star then n - 1 else if d = c then 1 else 0 := by
      intro d
      split_ifs with hd1 hd2
      · have hd : d = c_star := hd1
        have : (Finset.univ.filter (fun (j : Fin n) => Function.update (fun _ => c_star) i c j = d)) =
            Finset.univ.erase i := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          rw [Function.update_apply]
          split_ifs with hj
          · subst hj; simp [hd, hc]
          · simp [hd, hj]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      · have hd : d = c := hd2
        have : (Finset.univ.filter (fun (j : Fin n) => Function.update (fun _ => c_star) i c j = d)) =
            {i} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [Function.update_apply]
          split_ifs with hj
          · subst hj; simp [hd]
          · subst hd; simp [hj, Ne.symm hc]
        rw [this, Finset.card_singleton]
      · have : (Finset.univ.filter (fun (j : Fin n) => Function.update (fun _ => c_star) i c j = d)) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Function.update_apply]
          split_ifs with hj
          · simp [hj, Ne.symm hd2]
          · simp [Ne.symm hd1]
        rw [this, Finset.card_empty]
    unfold plurality_dictatorship_mech
    rw [if_pos hn]
    dsimp
    generalize_proofs pf_ne hbest
    rw [Finset.min'_eq_iff]
    have h_score_star : (Finset.univ.filter (fun (j : Fin n) => Function.update (fun _ => c_star) i c j = c_star)).card = n - 1 := by
      rw [h_score, if_pos rfl]
    have h_max : (Finset.image (fun d => (Finset.univ.filter (fun (j : Fin n) => Function.update (fun _ => c_star) i c j = d)).card) Finset.univ).max' pf_ne = n - 1 := by
      apply le_antisymm
      · apply Finset.max'_le
        intro y hy
        obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hy
        rw [h_score]
        split_ifs <;> omega
      · have : n - 1 ∈ Finset.image (fun d => (Finset.univ.filter (fun (j : Fin n) => Function.update (fun _ => c_star) i c j = d)).card) Finset.univ := by
          rw [Finset.mem_image]
          exact ⟨c_star, Finset.mem_univ _, h_score_star⟩
        exact Finset.le_max' _ (n - 1) this
    constructor
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [h_score_star, h_max]
    · intro b hb
      rw [Finset.mem_filter] at hb
      have hb_score := hb.2
      rw [h_max, h_score] at hb_score
      split_ifs at hb_score with heq1 heq2
      · rw [heq1]
      · omega
      · omega

/-- Consensus profile is a PNE for Plurality+Dictatorship when n >= 3. -/
lemma plurality_consensus_is_pne_of_ge_three {S : Type*} [MetricSpace S]
    {n m : ℕ} (hn : 3 ≤ n) (hm : 0 < m)
    (y : Fin m → S) (x : Fin n → S) (c_star : Fin m) :
    is_metric_voting_pne (plurality_dictatorship_mech n m hm) y x (fun _ => c_star) := by
  intro i c
  have h1 : plurality_dictatorship_mech n m hm (fun _ => c_star) = c_star :=
    plurality_consensus_outcome_of_ge_three (S := S) hn hm c_star
  have h2 : plurality_dictatorship_mech n m hm (Function.update (fun _ => c_star) i c) = c_star :=
    plurality_consensus_is_pne_of_ge_three_deviation hn hm c_star i c
  rw [h1, h2]
