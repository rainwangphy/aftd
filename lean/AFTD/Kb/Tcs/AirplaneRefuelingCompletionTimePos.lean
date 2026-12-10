import AFTD.Prelude
import AFTD.Kb.Tcs.AirplaneRefuelingCompletionTime
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# airplane_refueling_completion_time_pos

Topic: np_completeness   Node: 2ebd24bdbbd4

Provenance: helper lemma. arXiv:2612.10978 Eq. (1)

For an implicit natural number {n : ℕ}, positive integer processing times c : Fin n → ℕ+, a permutation π : Equiv.Perm (Fin n), and a job j : Fin n, the completion time airplane_refueling_completion_time c π j is strictly positive (0 < airplane_refueling_completion_time c π j).
-/

/-- The completion time of any job under any permutation is strictly positive. -/
lemma airplane_refueling_completion_time_pos {n : ℕ} (c : Fin n → ℕ+) (π : Equiv.Perm (Fin n)) (j : Fin n) : 0 < airplane_refueling_completion_time c π j := by
  unfold airplane_refueling_completion_time
  have hj : j ∈ Finset.univ.filter (fun k => π k ≤ π j) := by simp
  have hpos : 0 < (c j : ℚ) := Nat.cast_pos.mpr (c j).pos
  have hnonneg : ∀ k ∈ Finset.univ.filter (fun k => π k ≤ π j), 0 ≤ (c k : ℚ) := fun _ _ => Nat.cast_nonneg _
  exact Finset.sum_pos' hnonneg ⟨j, hj, hpos⟩
