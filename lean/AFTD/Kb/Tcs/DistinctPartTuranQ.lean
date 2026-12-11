import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# distinct_part_turan_q

Topic: graphs   Node: f5a92669b47f

Provenance: formalization of a published result. Source: arXiv:2612.16388 Section 1, line 176

The distinct-part Turán deficit $Q_r(n)$ is the minimum of $\\sum_{i=1}^r \\binom{a_i}{2}$ over all strictly increasing sequences $1 \\le a_1 < \\dots < a_r$ of positive integers summing to $n$.
-/

/-- The distinct-part Turán deficit Q_r(n) is the minimum internal edge sum of an r-partite graph with strictly increasing part sizes. -/
noncomputable def distinct_part_turan_q (r n : ℕ) : ℕ := sInf { s : ℕ | ∃ a : Fin r → ℕ, StrictMono a ∧ (∀ i, 1 ≤ a i) ∧ (∑ i, a i = n) ∧
    s = ∑ i, Nat.choose (a i) 2 }
