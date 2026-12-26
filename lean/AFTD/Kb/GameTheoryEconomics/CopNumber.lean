import AFTD.Prelude
import AFTD.Kb.Tcs.HasCopWinStrategy

/-!
# cop_number

Topic: combinatorial_games   Node: 1d430b35dcb8

Provenance: formalization of a published result. Source: Aigner and Fromme (1984); arXiv:2612.35905, Section 1

The cop number c(G) of a graph G is the minimum number of cops required to capture the robber in the classical game of Cops and Robbers on G.
-/

/-- The cop number c(G) is the minimum number of cops required to guarantee the robber's capture in the classical game of Cops and Robbers. -/
noncomputable def cop_number {V : Type*} (G : SimpleGraph V) : ℕ := sInf {c : ℕ | HasCopWinStrategy G c}
