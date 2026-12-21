import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ScoringLast
import AFTD.Kb.GameTheoryEconomics.IsPositionalScoringVector
import AFTD.Kb.GameTheoryEconomics.CandidateRank
import AFTD.Kb.GameTheoryEconomics.IsConsistentPseudometric
import AFTD.Kb.GameTheoryEconomics.RankScoreVetoCoreDistanceMono
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# rank_score_veto_core_ballot_deficit

Topic: social_choice   Node: ef1bd16af262

Provenance: helper lemma. Step toward rank_score_veto_core_tightness_conjecture, OP-416, arXiv:2610.26535 §5.

For at least two candidates, any positional scoring vector with last entry u, consistent pseudometric and voter v, fix any comparator o and real D. The sum over c of the score v gives c times max(0, D − d(c,o)) is at least D − 2(1 − u)d(v,o).
-/

/-- On each ballot, split every score at the last-place score to bound the weighted positive parts of D minus the distance to o. -/
theorem rank_score_veto_core_ballot_deficit
    {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V]
    (hm : 2 ≤ Fintype.card C) {s : Fin (Fintype.card C) → ℚ}
    (hs : is_positional_scoring_vector (Fintype.card C) s)
    {prof : V → LinearOrder C} [PseudoMetricSpace (V ⊕ C)]
    (hmet : is_consistent_pseudometric V C prof) (v : V) (o : C) (D : ℝ) :
    D - 2 * (1 - (scoring_last _ hm s : ℝ)) * dist (Sum.inl v) (Sum.inr o) ≤
      ∑ c : C, (s (candidate_rank (prof v) c) : ℝ) *
        max 0 (D - dist (Sum.inr c : V ⊕ C) (Sum.inr o)) := by
  let u : ℝ := scoring_last _ hm s
  let r (c : C) : ℝ := s (candidate_rank (prof v) c)
  let k (c : C) := max 0 (D - dist (Sum.inr c : V ⊕ C) (Sum.inr o))
  have hu : 0 ≤ u := by
    unfold u scoring_last
    exact_mod_cast hs.2.1 _
  have hr (c : C) : u ≤ r c := by
    unfold u scoring_last r
    apply Rat.cast_le.mpr
    apply hs.1
    apply Fin.le_def.mpr
    have := (candidate_rank (prof v) c).isLt
    dsimp
    omega
  obtain ⟨t, htop, ht⟩ : ∃ t : C, (∀ c : C, (prof v).le c t) ∧ r t = 1 := by
    let _ : LinearOrder C := prof v
    obtain ⟨t, _, ht⟩ := Finset.exists_max_image Finset.univ (fun x : C => x)
      ⟨o, Finset.mem_univ o⟩
    have ht' (c : C) : c ≤ t := ht c (Finset.mem_univ _)
    obtain ⟨h0, hs0⟩ := hs.2.2
    have hz : candidate_rank (prof v) t = ⟨0, h0⟩ := by
      apply Fin.ext
      change (Finset.univ.filter (fun c : C => t < c)).card = 0
      exact Finset.card_eq_zero.mpr (Finset.filter_false_of_mem fun c _ => not_lt_of_ge (ht' c))
    refine ⟨t, ht', ?_⟩
    unfold r
    rw [hz, hs0, Rat.cast_one]
  have ht_dist := rank_score_veto_core_distance_mono C V prof hmet v o t (htop o)
  have hclose : D - 2 * dist (Sum.inl v) (Sum.inr o) ≤ k t := by
    apply le_max_of_le_right
    linarith only [ht_dist, dist_triangle_left (Sum.inr t) (Sum.inr o) (Sum.inl v : V ⊕ C)]
  have hk (c : C) : 0 ≤ k c := le_max_left _ _
  have hbase : u * D ≤ ∑ c : C, u * k c := by
    refine le_trans (b := u * k o) (mul_le_mul_of_nonneg_left ?_ hu)
      (Finset.single_le_sum (fun c _ => mul_nonneg hu (hk c)) (Finset.mem_univ o))
    simp only [k, dist_self, sub_zero]
    exact le_max_right _ _
  have hextra : (1 - u) * (D - 2 * dist (Sum.inl v) (Sum.inr o)) ≤
      ∑ c : C, (r c - u) * k c := by
    refine le_trans (b := (r t - u) * k t) ?_
      (Finset.single_le_sum (fun c _ => mul_nonneg (sub_nonneg.mpr (hr c)) (hk c))
        (Finset.mem_univ t))
    rw [← ht]
    exact mul_le_mul_of_nonneg_left hclose (sub_nonneg.mpr (hr t))
  change D - 2 * (1 - u) * dist (Sum.inl v) (Sum.inr o) ≤ ∑ c : C, r c * k c
  simp_rw [sub_mul, Finset.sum_sub_distrib] at hextra
  linarith only [hbase, hextra]
