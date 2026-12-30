import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.DpTable2NoDpPartition
import AFTD.Kb.GameTheoryEconomics.DpTable2Cost
import AFTD.Kb.GameTheoryEconomics.IsDpPartition

/-!
# dp_partition_three_agents_not_always_exists

Topic: fair_division   Node: eeafd4543b07

Provenance: formalization of a published result. Source: arXiv:2612.46071, after Thm 2, Table 2

There exists an instance of fair division with 3 agents and 4 indivisible chores with nonnegative additive disutilities in ℝ for which no discrete perfect partition exists.
-/

/-- Discrete perfect partitions need not exist for three agents with additive chores (PR-3583). -/
theorem dp_partition_three_agents_not_always_exists :
    ∃ (c : Fin 3 → Fin 4 → ℝ), (∀ i e, 0 ≤ c i e) ∧ ¬ ∃ σ : Fin 4 → Fin 3, is_dp_partition c σ := by
  refine ⟨dp_table2_cost, ?_, dp_table2_no_dp_partition⟩
  intro i e
  fin_cases i <;> fin_cases e <;> simp [dp_table2_cost]
