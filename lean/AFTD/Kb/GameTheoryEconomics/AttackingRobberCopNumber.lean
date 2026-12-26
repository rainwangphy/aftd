import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HasAttackingCopWinStrategy

/-!
# attacking_robber_cop_number

Topic: combinatorial_games   Node: 2ce63ebfbee4

Provenance: formalization of a published result. Source: arXiv:2612.35905, Section 1

The attacking-robber cop number cc(G) of a graph G is the minimum number of cops required to guarantee the robber's capture within a finite number of turns in the game of Cops and Attacking Robbers.
-/

/-- The attacking-robber cop number cc(G) is the minimum number of cops required to guarantee capture in Cops and Attacking Robbers. -/
noncomputable def attacking_robber_cop_number {V : Type*} [DecidableEq V] (G : SimpleGraph V) : ℕ := sInf {k : ℕ | HasAttackingCopWinStrategy G k}
