import AFTD.Prelude
import AFTD.Kb.Tcs.WseptIntegralCost

/-!
# op3556_wsept_integral_assignment_single_machine

Topic: approximation   Node: 072981078316

Provenance: helper lemma. arXiv:2611.30731; Open Problem OP-3556

For any positive variance parameter q > 0, any number of jobs n ≥ 1, any job lengths p : Fin n → ℝ, and any two assignments G, M : Fin n → Fin 1 on a single machine, wsept_integral_cost q p G equals wsept_integral_cost q p M.
-/

/-- Equality of integral costs on a single machine m = 1. -/
theorem op3556_wsept_integral_assignment_single_machine
    (q : ℝ) (hq0 : 0 < q)
    {n : ℕ} (hn : 1 ≤ n)
    (p : Fin n → ℝ)
    (G M : Fin n → Fin 1) :
    wsept_integral_cost q p G = wsept_integral_cost q p M := by
  rw [Subsingleton.elim G M]
