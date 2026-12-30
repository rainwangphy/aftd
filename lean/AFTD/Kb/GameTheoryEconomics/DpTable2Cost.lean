import AFTD.Prelude

/-!
# dp_table2_cost

Topic: fair_division   Node: 329321b79f31

Provenance: formalization of a published result. Source: arXiv:2612.46071, Table 2

The real-valued 3-agent, 4-chore additive disutility matrix dp_table2_cost : Fin 3 → Fin 4 → ℝ from Table 2 of arXiv:2612.46071, whose rows of real numbers are row 0: (1, 1, 0, 1), row 1: (1, 0, 1, 1), and row 2: (0, 1, 1, 1).
-/

/-- Additive chore disutility matrix for 3 agents and 4 chores from Table 2 of arXiv:2612.46071. -/
def dp_table2_cost : Fin 3 → Fin 4 → ℝ :=
  ![![1, 1, 0, 1],
    ![1, 0, 1, 1],
    ![0, 1, 1, 1]]
