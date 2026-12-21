import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsRankScoreVetoCore
import AFTD.Kb.GameTheoryEconomics.HasFractionalMatching
import AFTD.Kb.GameTheoryEconomics.RankScoreCandidateWeight
import AFTD.Kb.GameTheoryEconomics.CandidateRank
import AFTD.Kb.GameTheoryEconomics.ScoringNormOne

/-!
# rank_score_veto_core_score_transport

Topic: social_choice   Node: ad1d4941523a

Provenance: helper lemma. Step toward rank_score_veto_core_tightness_conjecture, OP-416, arXiv:2610.26535 §5.

For finite candidates and nonempty finite voters, any rational scoring vector of positive sum S, profile and rank score veto core member a, let k and b be real functions on candidates and voters. If k(c) ≤ b(v) whenever v weakly prefers a to c, then summing score(v,c) k(c) over voters and candidates gives at most S times the sum of b(v).
-/

/-- A candidate function bounded on each voter's matching edges has its total score-weighted sum bounded by the corresponding sum over voters times the score norm. -/
theorem rank_score_veto_core_score_transport
    {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [Nonempty V]
    {s : Fin (Fintype.card C) → ℚ} (hS : 0 < scoring_norm_one s)
    {prof : V → LinearOrder C} {a : C} (ha : is_rank_score_veto_core s prof a)
    (k : C → ℝ) (b : V → ℝ)
    (h : ∀ v c, (prof v).le c a → k c ≤ b v) :
    (∑ v : V, ∑ c : C, (s (candidate_rank (prof v) c) : ℝ) * k c) ≤
      (scoring_norm_one s : ℝ) * ∑ v : V, b v := by
  obtain ⟨w, hw, hsupp, hr, hc⟩ := ha
  have hn : (0 : ℝ) < Fintype.card V := by positivity
  have hS' : (0 : ℝ) < scoring_norm_one s := by exact_mod_cast hS
  have col (c : C) :
      ∑ v : V, (s (candidate_rank (prof v) c) : ℝ) * k c =
      (Fintype.card V * (scoring_norm_one s : ℝ)) * ∑ v : V, w v c * k c := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, hc]
    unfold rank_score_candidate_weight
    push_cast
    field_simp
  rw [Finset.sum_comm]
  simp_rw [col]
  rw [← Finset.mul_sum, Finset.sum_comm]
  calc
    _ ≤ (Fintype.card V * (scoring_norm_one s : ℝ)) * ∑ v : V, ∑ c : C, w v c * b v := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun c _ => ?_
      rcases (hw v c).eq_or_lt with hz | hp
      · simp [← hz]
      exact mul_le_mul_of_nonneg_left (h v c (hsupp v c hp)) hp.le
    _ = _ := by
      simp_rw [← Finset.sum_mul, hr]
      rw [← Finset.mul_sum]
      field_simp
