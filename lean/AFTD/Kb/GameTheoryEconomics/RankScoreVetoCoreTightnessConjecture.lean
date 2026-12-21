import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsPositionalScoringVector
import AFTD.Kb.GameTheoryEconomics.ScoringNormOne
import AFTD.Kb.GameTheoryEconomics.ScoringLast
import AFTD.Kb.GameTheoryEconomics.IsRankScoreVetoCore
import AFTD.Kb.GameTheoryEconomics.IsConsistentPseudometric
import AFTD.Kb.GameTheoryEconomics.CandidateMetricSocialCost
import AFTD.Kb.GameTheoryEconomics.RankScoreVetoCoreDistanceMono
import AFTD.Kb.GameTheoryEconomics.RankScoreCandidateWeightPosOfLastPos
import AFTD.Kb.GameTheoryEconomics.RankScoreVetoCoreScoreNormSubLastGeOne
import AFTD.Kb.GameTheoryEconomics.RankScoreVetoCoreCostDiffLe
import AFTD.Kb.GameTheoryEconomics.RankScoreVetoCoreOppositionCostLe
import AFTD.Kb.GameTheoryEconomics.RankScoreVetoCoreHallSubsetCount
import AFTD.Kb.GameTheoryEconomics.RankScoreVetoCoreScoreTransport
import AFTD.Kb.GameTheoryEconomics.RankScoreVetoCoreBallotDeficit
import AFTD.Kb.GameTheoryEconomics.CandidateRank

/-!
# rank_score_veto_core_tightness_conjecture

Topic: social_choice   Node: 64a4ad0108a7

Provenance: formalization of a published result. Source: arXiv:2610.26535 Section 5, Conjecture

For any candidate type C with at least 3 candidates and decidable equality, any positional scoring vector s on Fin (Fintype.card C) with positive last-place score scoring_last (Fintype.card C) (by omega) s > 0, any nonempty finite voter type V, any election profile prof : V → LinearOrder C, and any pseudometric space on V ⊕ C consistent with prof, every candidate a in the rank score veto core for s and prof satisfies candidate_metric_social_cost V a ≤ (1 + 2 * (((scoring_norm_one s - scoring_last (Fintype.card C) (by omega) s) : ℚ) : ℝ)) * candidate_metric_social_cost V c_star for every candidate c_star in C.
-/

/-- Conjecture (OP-416): The worst-case metric distortion of the rank score veto core is at most 1 + 2(||s||_1 - s_m) whenever s_m > 0. -/
theorem rank_score_veto_core_tightness_conjecture :
    ∀ (C : Type*) [Fintype C] [DecidableEq C] (hm : 3 ≤ Fintype.card C)
      (s : Fin (Fintype.card C) → ℚ) (hs : is_positional_scoring_vector (Fintype.card C) s)
      (hs_last : 0 < scoring_last (Fintype.card C) (by omega) s)
      (V : Type*) [Fintype V] [Nonempty V]
      (prof : V → LinearOrder C)
      [PseudoMetricSpace (V ⊕ C)] (h_metric : is_consistent_pseudometric V C prof)
      (a : C) (ha : is_rank_score_veto_core s prof a)
      (c_star : C),
      candidate_metric_social_cost V a ≤
        (1 + 2 * (((scoring_norm_one s - scoring_last (Fintype.card C) (by omega) s) : ℚ) : ℝ)) *
          candidate_metric_social_cost V c_star := by
  intro C _ _ hm s hs hs_last V _ _ prof _ hmet a ha o
  let D := dist (Sum.inr a : V ⊕ C) (Sum.inr o)
  let x (v : V) := dist (Sum.inl v : V ⊕ C) (Sum.inr a)
  let y (v : V) := dist (Sum.inl v : V ⊕ C) (Sum.inr o)
  let k (c : C) := max 0 (D - dist (Sum.inr c : V ⊕ C) (Sum.inr o))
  let u : ℝ := scoring_last _ (by omega) s
  let S : ℝ := scoring_norm_one s
  have hS : (1 : ℚ) ≤ scoring_norm_one s := by
    linarith only [rank_score_veto_core_score_norm_sub_last_ge_one C hm s hs, hs_last]
  have hS' : 1 ≤ S := by unfold S; exact_mod_cast hS
  have hedge (v : V) (c : C) (h : (prof v).le c a) : k c ≤ D + y v - x v := by
    have hm' := rank_score_veto_core_distance_mono C V prof hmet v c a h
    unfold k D x y
    apply max_le
    · linarith only [dist_triangle_right (Sum.inl v) (Sum.inr a) (Sum.inr o : V ⊕ C)]
    · linarith only [hm', dist_triangle_right (Sum.inl v) (Sum.inr c) (Sum.inr o : V ⊕ C)]
  have hsum : (∑ v : V, (D - 2 * (1 - u) * y v)) ≤
      S * ∑ v : V, (D + y v - x v) := by
    refine le_trans ?_ (rank_score_veto_core_score_transport (lt_of_lt_of_le zero_lt_one hS)
      ha k (fun v => D + y v - x v) hedge)
    exact Finset.sum_le_sum fun v _ =>
      rank_score_veto_core_ballot_deficit (by omega) hs hmet v o D
  have hdist : (∑ _v : V, D) ≤ ∑ v : V, (x v + y v) :=
    Finset.sum_le_sum fun v _ =>
      dist_triangle_left (Sum.inr a) (Sum.inr o) (Sum.inl v : V ⊕ C)
  rw [Finset.sum_add_distrib] at hdist
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib] at hsum
  rw [Rat.cast_sub]
  change (∑ v : V, x v) ≤ (1 + 2 * (S - u)) * ∑ v : V, y v
  linarith only [hsum, mul_le_mul_of_nonneg_left hdist (sub_nonneg.mpr hS')]
