import AFTD.Prelude
import AFTD.Kb.Tcs.CompleteIrregulatorFeasible
import AFTD.Kb.Tcs.CompleteIrregulatorTwoCoordinates
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# complete_irregulator_weight_bound

Topic: graphs   Node: 88580d7ff93e

Provenance: helper lemma. Helper for the closed formula in OP-4228, arXiv:2612.33060, Section 9.

For t at least one and natural D and q, feasibility implies that the integer square root of 4(tD+(2t−1)(t−1))−1 is at most q+3(t−1).
-/

theorem complete_irregulator_weight_bound {t D q : ℕ} (ht : 1 ≤ t)
    (hf : complete_irregulator_feasible t D q) :
    Nat.sqrt (4 * (t * D + (2 * t - 1) * (t - 1)) - 1) ≤ q + 3 * (t - 1) := by
  obtain ⟨v,_,hv⟩ := (complete_irregulator_two_coordinates t D q).mp hf
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [show 1+r-1=r by omega, show 2*(1+r)-1=1+2*r by omega]
  apply Nat.le_of_lt_succ
  rw [Nat.sqrt_lt', Nat.succ_eq_add_one]
  have h : 4 * ((1+r)*D + (1+2*r)*r) ≤ (q + 3*r + 1)^2 := by
    nlinarith only [hv, two_mul_le_add_sq q (1+r+4*v)]
  have : 0 < (q + 3*r + 1)^2 := by positivity
  omega
