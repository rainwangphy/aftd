import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PluralityDictatorshipMech
import AFTD.Kb.GameTheoryEconomics.IsMetricVotingPne
import AFTD.Kb.GameTheoryEconomics.MetricSocialCost
import AFTD.Kb.GameTheoryEconomics.MetricOptSocialCost
import AFTD.Kb.GameTheoryEconomics.PluralityConsensusIsPneOfGeThree
import AFTD.Kb.GameTheoryEconomics.PluralityConsensusOutcomeOfGeThree
import AFTD.Kb.GameTheoryEconomics.DictatorshipTwoVotersPneExists

/-!
# plurality_dictatorship_price_of_stability

Topic: social_choice   Node: 4d4b91bc0924

Provenance: formalization of a published result. Source: arXiv:2612.38211 Theorem 3.4

For the Plurality+Dictatorship mechanism plurality_dictatorship_mech on n ≥ 2 voters and m > 0 candidates in any metric space S with candidate locations y : Fin m → S and voter locations x : Fin n → S, there exists a pure Nash equilibrium s : Fin n → Fin m whose social cost is at most 3 * metric_opt_social_cost hm y x; and for every real c < 3, there exists a metric space S, two candidate locations y : Fin 2 → S, and two voter locations x : Fin 2 → S with positive optimal social cost such that every pure Nash equilibrium s : Fin 2 → Fin 2 of plurality_dictatorship_mech 2 2 (by decide) has social cost strictly greater than c * metric_opt_social_cost (by decide) y x.
-/

def plurality_dictatorship_price_of_stability_ex_y (eps : ℝ) : Fin 2 → ℝ := ![0, 2 - eps]
def plurality_dictatorship_price_of_stability_ex_x : Fin 2 → ℝ := ![1, 0]

lemma plurality_dictatorship_price_of_stability_cost_zero (eps : ℝ) :
    metric_social_cost (plurality_dictatorship_price_of_stability_ex_y eps)
      plurality_dictatorship_price_of_stability_ex_x 0 = 1 := by
  dsimp [metric_social_cost]
  rw [Fin.sum_univ_two]
  change dist (plurality_dictatorship_price_of_stability_ex_y eps 0)
    (plurality_dictatorship_price_of_stability_ex_x 0) +
    dist (plurality_dictatorship_price_of_stability_ex_y eps 0)
    (plurality_dictatorship_price_of_stability_ex_x 1) = 1
  dsimp [plurality_dictatorship_price_of_stability_ex_y, plurality_dictatorship_price_of_stability_ex_x]
  rw [Real.dist_eq, Real.dist_eq]
  norm_num

lemma plurality_dictatorship_price_of_stability_cost_one (eps : ℝ) (h_eps_le : eps ≤ 1) :
    metric_social_cost (plurality_dictatorship_price_of_stability_ex_y eps)
      plurality_dictatorship_price_of_stability_ex_x 1 = 3 - 2 * eps := by
  dsimp [metric_social_cost]
  rw [Fin.sum_univ_two]
  change dist (plurality_dictatorship_price_of_stability_ex_y eps 1)
    (plurality_dictatorship_price_of_stability_ex_x 0) +
    dist (plurality_dictatorship_price_of_stability_ex_y eps 1)
    (plurality_dictatorship_price_of_stability_ex_x 1) = 3 - 2 * eps
  dsimp [plurality_dictatorship_price_of_stability_ex_y, plurality_dictatorship_price_of_stability_ex_x]
  rw [Real.dist_eq, Real.dist_eq]
  rw [abs_of_nonneg (by linarith : 0 ≤ 2 - eps - 1)]
  rw [abs_of_nonneg (by linarith : 0 ≤ 2 - eps - 0)]
  ring

lemma plurality_dictatorship_price_of_stability_opt_cost_eq_one (eps : ℝ) (h_eps_le : eps ≤ 1) :
    metric_opt_social_cost (by decide) (plurality_dictatorship_price_of_stability_ex_y eps)
      plurality_dictatorship_price_of_stability_ex_x = 1 := by
  dsimp [metric_opt_social_cost]
  apply le_antisymm
  · have hmem : metric_social_cost (plurality_dictatorship_price_of_stability_ex_y eps)
        plurality_dictatorship_price_of_stability_ex_x 0 ∈
        Finset.image (metric_social_cost (plurality_dictatorship_price_of_stability_ex_y eps)
          plurality_dictatorship_price_of_stability_ex_x) Finset.univ := by
      rw [Finset.mem_image]
      exact ⟨0, Finset.mem_univ 0, rfl⟩
    have := Finset.min'_le (Finset.image (metric_social_cost
      (plurality_dictatorship_price_of_stability_ex_y eps)
      plurality_dictatorship_price_of_stability_ex_x) Finset.univ)
      (metric_social_cost (plurality_dictatorship_price_of_stability_ex_y eps)
        plurality_dictatorship_price_of_stability_ex_x 0) hmem
    have hc0 := plurality_dictatorship_price_of_stability_cost_zero eps
    linarith
  · apply Finset.le_min'
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨c, -, rfl⟩
    fin_cases c <;> dsimp
    · rw [plurality_dictatorship_price_of_stability_cost_zero]
    · rw [plurality_dictatorship_price_of_stability_cost_one eps h_eps_le]
      linarith

lemma plurality_dictatorship_price_of_stability_dist_y0_x0 (eps : ℝ) :
    dist (plurality_dictatorship_price_of_stability_ex_y eps 0)
      (plurality_dictatorship_price_of_stability_ex_x 0) = 1 := by
  dsimp [plurality_dictatorship_price_of_stability_ex_y, plurality_dictatorship_price_of_stability_ex_x]
  rw [Real.dist_eq]
  norm_num

lemma plurality_dictatorship_price_of_stability_dist_y1_x0 (eps : ℝ) (h_eps_le : eps ≤ 1) :
    dist (plurality_dictatorship_price_of_stability_ex_y eps 1)
      (plurality_dictatorship_price_of_stability_ex_x 0) = 1 - eps := by
  dsimp [plurality_dictatorship_price_of_stability_ex_y, plurality_dictatorship_price_of_stability_ex_x]
  rw [Real.dist_eq]
  rw [abs_of_nonneg (by linarith : 0 ≤ 2 - eps - 1)]
  ring

lemma plurality_dictatorship_price_of_stability_pne_outcome_eq_one (eps : ℝ) (h_eps_pos : 0 < eps)
    (h_eps_le : eps ≤ 1) (s : Fin 2 → Fin 2)
    (hs : is_metric_voting_pne (plurality_dictatorship_mech 2 2 (by decide))
      (plurality_dictatorship_price_of_stability_ex_y eps)
      plurality_dictatorship_price_of_stability_ex_x s) :
    s 0 = 1 := by
  by_contra h_ne
  have hs0 : s 0 = 0 := by
    ext
    have := Fin.is_lt (s 0)
    have : (s 0 : ℕ) ≠ 1 := by
      intro hc
      apply h_ne
      ext
      exact hc
    omega
  have hdev := hs 0 1
  change dist (plurality_dictatorship_price_of_stability_ex_y eps (s 0))
    (plurality_dictatorship_price_of_stability_ex_x 0) ≤
    dist (plurality_dictatorship_price_of_stability_ex_y eps 1)
      (plurality_dictatorship_price_of_stability_ex_x 0) at hdev
  rw [hs0, plurality_dictatorship_price_of_stability_dist_y0_x0 eps,
      plurality_dictatorship_price_of_stability_dist_y1_x0 eps h_eps_le] at hdev
  linarith

/-- The Price of Stability of the Plurality+Dictatorship mechanism is exactly 3. -/
theorem plurality_dictatorship_price_of_stability :
    (∀ (S : Type*) [MetricSpace S] {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
      (y : Fin m → S) (x : Fin n → S),
      ∃ s : Fin n → Fin m,
        is_metric_voting_pne (plurality_dictatorship_mech n m hm) y x s ∧
        metric_social_cost y x (plurality_dictatorship_mech n m hm s) ≤
          3 * metric_opt_social_cost hm y x) ∧
    (∀ c : ℝ, c < 3 →
      ∃ (S : Type) (_ : MetricSpace S) (y : Fin 2 → S) (x : Fin 2 → S),
        0 < metric_opt_social_cost (by decide) y x ∧
        ∀ s : Fin 2 → Fin 2,
          is_metric_voting_pne (plurality_dictatorship_mech 2 2 (by decide)) y x s →
          c * metric_opt_social_cost (by decide) y x <
            metric_social_cost y x (plurality_dictatorship_mech 2 2 (by decide) s)) := by
  constructor
  · intro S _ n m _hn hm y x
    by_cases hn3 : 3 ≤ n
    · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      have hmem := Finset.min'_mem
        (Finset.image (metric_social_cost y x) Finset.univ)
        (Finset.univ_nonempty.image (metric_social_cost y x))
      rcases Finset.mem_image.mp hmem with ⟨c_star, -, hc_star⟩
      have hc_star' : metric_social_cost y x c_star = metric_opt_social_cost hm y x := hc_star
      refine ⟨fun _ => c_star, ?_, ?_⟩
      · exact plurality_consensus_is_pne_of_ge_three hn3 hm y x c_star
      · rw [@plurality_consensus_outcome_of_ge_three S _ _ _ hn3 hm c_star]
        rw [hc_star']
        have hopt_nonneg : 0 ≤ metric_opt_social_cost hm y x := by
          rw [← hc_star']
          dsimp [metric_social_cost]
          exact Finset.sum_nonneg (fun _ _ => dist_nonneg)
        linarith
    · have hn2 : n = 2 := by omega
      subst hn2
      exact dictatorship_two_voters_pne_exists hm y x
  · intro c hc
    let delta := max c 0
    let eps := (3 - delta) / 4
    have hdelta_ge : 0 ≤ delta := le_max_right c 0
    have hdelta_c : c ≤ delta := le_max_left c 0
    have hdelta_lt : delta < 3 := max_lt hc (by norm_num)
    have heps_pos : 0 < eps := by dsimp [eps]; linarith
    have heps_le : eps ≤ 1 := by dsimp [eps]; linarith
    refine ⟨ℝ, inferInstance, plurality_dictatorship_price_of_stability_ex_y eps,
      plurality_dictatorship_price_of_stability_ex_x, ?_, ?_⟩
    · rw [plurality_dictatorship_price_of_stability_opt_cost_eq_one eps heps_le]
      norm_num
    · intro s hs
      rw [plurality_dictatorship_price_of_stability_opt_cost_eq_one eps heps_le]
      have hs0 := plurality_dictatorship_price_of_stability_pne_outcome_eq_one eps heps_pos heps_le s hs
      change c * 1 < metric_social_cost (plurality_dictatorship_price_of_stability_ex_y eps)
        plurality_dictatorship_price_of_stability_ex_x (s 0)
      rw [hs0, plurality_dictatorship_price_of_stability_cost_one eps heps_le]
      dsimp [eps]
      linarith
