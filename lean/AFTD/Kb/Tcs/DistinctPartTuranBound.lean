import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# distinct_part_turan_bound

Topic: graphs   Node: 74bac9770055

Provenance: formalization of a published result. Source: arXiv:2612.16388 Section 1, line 178

The distinct-part Turán bound $f(n, r+1)$ is defined as $\\binom{n}{2} - Q_r(n)$, where $Q_r(n)$ is the minimum internal edge count over complete $r$-partite graphs with distinct part sizes summing to $n$.
-/

/-- The distinct-part Turán bound f(n, r+1) is binom(n, 2) minus the deficit Q_r(n). -/
noncomputable def distinct_part_turan_bound (r n : ℕ) : ℕ := Nat.choose n 2 - sInf { s : ℕ | ∃ a : Fin r → ℕ, StrictMono a ∧ (∀ i, 1 ≤ a i) ∧ (∑ i, a i = n) ∧
    s = ∑ i, Nat.choose (a i) 2 }
