import AFTD.Prelude
import AFTD.Kb.Tcs.WeightedSatClause
import AFTD.Kb.Tcs.SdpLiteralValue
import AFTD.Kb.Tcs.SdpLiteralPairValue

/-!
# MaxSatCliqueSdpSolution

Topic: approximation   Node: 02a37e61a206

Provenance: formalization of a published result. Source: arXiv:2612.14603, A Self-Contained 4/5-Approximation for General Weighted MAX-SAT, Section 2.2 constraints (3)-(5) and Appendix A.1 (structure MinimalSDP, with pairSumOn unfolded)

For n : ℕ implicit and a formula F : List (WeightedSatClause n), a feasible solution of the relaxation SDP_{4/5}(F) is a structure `MaxSatCliqueSdpSolution F` with fields: `v0 : Fin (n + 1) → ℝ`; `v : Fin n → Fin (n + 1) → ℝ`; `z : Fin F.length → ℝ`; `v0_unit : dotProduct v0 v0 = 1`; `v_unit : ∀ i, dotProduct (v i) (v i) = 1`; `z_nonneg : ∀ j, 0 ≤ z j`; `z_le_one : ∀ j, z j ≤ 1`; `z_sum`: for every clause index j : Fin F.length, z j ≤ the sum over positions r : Fin (F.get j).lits.length of sdp_literal_value v0 v ((F.get j).lits.get r); and `z_clique`: for every clause index j with 2 ≤ (F.get j).lits.length, z j ≤ (the same sum of sdp_literal_value over the positions r) − (2 / m) · (the sum over pairs of positions r < t of sdp_literal_pair_value v0 v ((F.get j).lits.get r) ((F.get j).lits.get t)), where m = (F.get j).lits.length as a real number.
-/

structure MaxSatCliqueSdpSolution {n : ℕ} (F : List (WeightedSatClause n)) where
  v0 : Fin (n + 1) → ℝ
  v : Fin n → Fin (n + 1) → ℝ
  z : Fin F.length → ℝ
  v0_unit : dotProduct v0 v0 = 1
  v_unit : ∀ i : Fin n, dotProduct (v i) (v i) = 1
  z_nonneg : ∀ j : Fin F.length, 0 ≤ z j
  z_le_one : ∀ j : Fin F.length, z j ≤ 1
  z_sum : ∀ j : Fin F.length,
    z j ≤ ∑ r : Fin (F.get j).lits.length, sdp_literal_value v0 v ((F.get j).lits.get r)
  z_clique : ∀ j : Fin F.length, 2 ≤ (F.get j).lits.length →
    z j ≤ (∑ r : Fin (F.get j).lits.length, sdp_literal_value v0 v ((F.get j).lits.get r)) -
      (2 / ((F.get j).lits.length : ℝ)) *
        ∑ r : Fin (F.get j).lits.length, ∑ t ∈ Finset.univ.filter (fun t => r < t),
          sdp_literal_pair_value v0 v ((F.get j).lits.get r) ((F.get j).lits.get t)
