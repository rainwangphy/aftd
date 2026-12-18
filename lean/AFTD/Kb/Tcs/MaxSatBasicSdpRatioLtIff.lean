import AFTD.Prelude
import AFTD.Kb.Tcs.WeightedSatClause
import AFTD.Kb.Tcs.WeightedSatFormulaWeight
import AFTD.Kb.Tcs.MaxSatBasicSdpSolution
import AFTD.Kb.Tcs.MaxSatBasicSdpValue
import AFTD.Kb.Tcs.MaxSatIntegralOptimum
import AFTD.Kb.Tcs.MaxSatBasicSdpOptimum
import AFTD.Kb.Tcs.MaxSatBasicSdpRatio
import AFTD.Kb.Tcs.MaxSatBasicSdpOfAssignment
import AFTD.Kb.Tcs.MaxSatBasicSdpValueLeTwiceOptimum
import AFTD.Kb.Tcs.MaxSatBasicSdpOptimumBounds

/-!
# max_sat_basic_sdp_ratio_lt_iff

Topic: approximation   Node: 0bfbc88f1c89

Provenance: helper lemma. For OP-2621 on the basic SDP ratio, arXiv:2611.38240, Section 2, Figure 1.

If 1 belongs to the allowed set of lengths K and t is a positive real, max_sat_basic_sdp_ratio K < t if and only if there are a natural number n, a weighted formula F on n variables with every clause length in K, and one feasible solution D of its basic SDP such that for every Boolean assignment σ the satisfied weight is strictly less than t times the objective of D.
-/

theorem max_sat_basic_sdp_ratio_lt_iff (K : Set ℕ) (hk : 1 ∈ K) {t : ℝ} (ht : 0 < t) :
    max_sat_basic_sdp_ratio K < t ↔
      ∃ (n : ℕ) (F : List (WeightedSatClause n)) (_ : ∀ C ∈ F, C.lits.length ∈ K)
        (D : max_sat_basic_sdp_solution F),
        ∀ σ : Fin n → Bool, weighted_sat_formula_weight F σ < t * max_sat_basic_sdp_value D := by
  classical
  let S := {r : ℝ | ∃ (n : ℕ) (F : List (WeightedSatClause n)),
    (∀ C ∈ F, C.lits.length ∈ K) ∧ 0 < max_sat_basic_sdp_optimum F ∧
    r = max_sat_integral_optimum F / max_sat_basic_sdp_optimum F}
  have lb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, F, _, h, rfl⟩
    exact div_nonneg (max_sat_basic_sdp_optimum_bounds F).1 h.le
  have ne : S.Nonempty := by
    let C : WeightedSatClause 1 := ⟨[(0,true)], 1, by norm_num, by simp, by simp⟩
    have h : weighted_sat_formula_weight [C] (fun _ => true) ≤ max_sat_integral_optimum [C] :=
      le_csSup (Set.finite_range _).bddAbove ⟨fun _ => true, rfl⟩
    refine ⟨_, 1, [C], ?_, ?_, rfl⟩
    · simpa [C] using hk
    · apply lt_of_lt_of_le _ (max_sat_basic_sdp_optimum_bounds [C]).2.1
      apply lt_of_lt_of_le _ h
      norm_num [weighted_sat_formula_weight, C]
  have ub {n : ℕ} (F : List (WeightedSatClause n)) :
      BddAbove (Set.range (fun D : max_sat_basic_sdp_solution F => max_sat_basic_sdp_value D)) := by
    refine ⟨2 * max_sat_integral_optimum F, ?_⟩
    rintro _ ⟨D, rfl⟩
    exact max_sat_basic_sdp_value_le_twice_optimum D
  change sInf S < t ↔ _
  rw [csInf_lt_iff lb ne]
  constructor
  · rintro ⟨_, ⟨n, F, hF, hp, rfl⟩, h⟩
    have e : max_sat_integral_optimum F / t < max_sat_basic_sdp_optimum F :=
      (div_lt_iff₀ ht).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hp).mp h)
    obtain ⟨D, _⟩ := max_sat_basic_sdp_of_assignment F (fun _ => false)
    obtain ⟨_, ⟨D', rfl⟩, hv⟩ := (lt_csSup_iff (ub F) ⟨_, D, rfl⟩).mp e
    refine ⟨n, F, hF, D', fun σ => ?_⟩
    rw [mul_comm]
    exact lt_of_le_of_lt (le_csSup (Set.finite_range _).bddAbove ⟨σ, rfl⟩)
      ((div_lt_iff₀ ht).mp hv)
  · rintro ⟨n, F, hF, D, h⟩
    obtain ⟨σ, _, hs⟩ := Finset.exists_max_image Finset.univ
      (weighted_sat_formula_weight F) Finset.univ_nonempty
    have ho : max_sat_integral_optimum F ≤ weighted_sat_formula_weight F σ := by
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨τ, rfl⟩
      exact hs τ (Finset.mem_univ _)
    have hd : max_sat_basic_sdp_value D ≤ max_sat_basic_sdp_optimum F :=
      le_csSup (ub F) ⟨D, rfl⟩
    have hlt := lt_of_lt_of_le (lt_of_le_of_lt ho (h σ)) (mul_le_mul_of_nonneg_left hd ht.le)
    have hp : 0 < max_sat_basic_sdp_optimum F := by
      apply pos_of_mul_pos_right _ ht.le
      exact lt_of_le_of_lt (max_sat_basic_sdp_optimum_bounds F).1 hlt
    exact ⟨_, ⟨n, F, hF, hp, rfl⟩, (div_lt_iff₀ hp).mpr hlt⟩
