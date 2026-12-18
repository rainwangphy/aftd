import AFTD.Prelude
import AFTD.Kb.Tcs.WeightedSatClause
import AFTD.Kb.Tcs.WeightedSatFormulaWeight
import AFTD.Kb.Tcs.MaxSatBasicSdpSolution
import AFTD.Kb.Tcs.MaxSatBasicSdpValue
import AFTD.Kb.Tcs.MaxSatIntegralOptimum
import AFTD.Kb.Tcs.MaxSatWeightAsSum

/-!
# max_sat_basic_sdp_value_le_twice_optimum

Topic: approximation   Node: 9adaeaf5dc39

Provenance: helper lemma. For OP-2621 on the basic SDP ratio, arXiv:2611.38240, Section 2, Figure 1.

For any weighted formula F and any feasible basic SDP solution D, the objective max_sat_basic_sdp_value D is at most twice max_sat_integral_optimum F.
-/

theorem max_sat_basic_sdp_value_le_twice_optimum {n : ℕ} {F : List (WeightedSatClause n)}
    (D : max_sat_basic_sdp_solution F) :
    max_sat_basic_sdp_value D ≤ 2 * max_sat_integral_optimum F := by
  classical
  have opt (b : Bool) : weighted_sat_formula_weight F (fun _ => b) ≤ max_sat_integral_optimum F :=
    le_csSup (Set.finite_range _).bddAbove ⟨fun _ => b, rfl⟩
  rw [two_mul]
  refine le_trans ?_ (add_le_add (opt false) (opt true))
  rw [max_sat_weight_as_sum, max_sat_weight_as_sum, ← Finset.sum_add_distrib]
  unfold max_sat_basic_sdp_value
  apply Finset.sum_le_sum
  intro j _
  have wt := (F.get j).weight_nonneg
  apply le_trans (b := (F.get j).weight)
  · apply mul_le_of_le_one_right wt
    rw [← D.total j]
    apply Finset.sum_le_sum
    intro α _
    split
    · exact le_rfl
    · exact D.nonneg j α
  · have hp : 0 < (F.get j).lits.length := List.length_pos_iff.mpr (F.get j).lits_nonempty
    let r : Fin (F.get j).lits.length := ⟨0,hp⟩
    have h : (∃ i, false = ((F.get j).lits.get i).2) ∨
        (∃ i, true = ((F.get j).lits.get i).2) := by
      cases e : ((F.get j).lits.get r).2
      · exact .inl ⟨r, e.symm⟩
      · exact .inr ⟨r, e.symm⟩
    rcases h with h|h <;> rw [if_pos h] <;> split <;> linarith
