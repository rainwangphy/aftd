import AFTD.Prelude
import AFTD.Kb.Tcs.AirplaneRefuelingSum
import AFTD.Kb.Tcs.AirplaneRefuelingCompletionTime
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op3354_airplane_refueling_two_jobs_order_iff

Topic: np_completeness   Node: 8b28ad48660d

Provenance: formalization of a published result. Source: arXiv:2612.10978 Sec. 2

For any positive integer processing times c : Fin 2 → ℕ+ and weights v : Fin 2 → ℕ+ on two jobs, the objective value under the transposition Equiv.swap 0 1 is at most the objective value under the identity permutation Equiv.refl (Fin 2) if and only if (v 1 : ℚ) * (c 0 : ℚ)^2 ≤ (v 0 : ℚ) * (c 1 : ℚ)^2.
-/

/-- Local interchange rule for two jobs in airplane refueling. -/
theorem op3354_airplane_refueling_two_jobs_order_iff (c v : Fin 2 → ℕ+) :
    airplane_refueling_sum c v (Equiv.swap 0 1) ≤ airplane_refueling_sum c v (Equiv.refl (Fin 2)) ↔
      (v 1 : ℚ) * (c 0 : ℚ) ^ 2 ≤ (v 0 : ℚ) * (c 1 : ℚ) ^ 2 := by
  have hs : airplane_refueling_sum c v (Equiv.swap 0 1)
      = (v 0 : ℚ)/((c 0:ℚ)+(c 1:ℚ)) + (v 1:ℚ)/(c 1:ℚ) := by
    simp only [airplane_refueling_sum, Fin.sum_univ_two, airplane_refueling_completion_time,
      Finset.sum_filter]
    simp
  have hr : airplane_refueling_sum c v (Equiv.refl (Fin 2))
      = (v 0 : ℚ)/(c 0:ℚ) + (v 1:ℚ)/((c 0:ℚ)+(c 1:ℚ)) := by
    simp only [airplane_refueling_sum, Fin.sum_univ_two, airplane_refueling_completion_time,
      Finset.sum_filter]
    simp
  have hc0 : (0:ℚ) < (c 0:ℚ) := by exact_mod_cast (c 0).pos
  have hc1 : (0:ℚ) < (c 1:ℚ) := by exact_mod_cast (c 1).pos
  have hD : (0:ℚ) < (c 0:ℚ)*(c 1:ℚ)*((c 0:ℚ)+(c 1:ℚ)) := by positivity
  have hid : airplane_refueling_sum c v (Equiv.swap 0 1)
        - airplane_refueling_sum c v (Equiv.refl (Fin 2))
      = ((v 1:ℚ)*(c 0:ℚ)^2 - (v 0:ℚ)*(c 1:ℚ)^2) / ((c 0:ℚ)*(c 1:ℚ)*((c 0:ℚ)+(c 1:ℚ))) := by
    rw [hs, hr]
    field_simp
    ring
  rw [← sub_nonpos, hid, div_le_iff₀ hD, zero_mul, sub_nonpos]
