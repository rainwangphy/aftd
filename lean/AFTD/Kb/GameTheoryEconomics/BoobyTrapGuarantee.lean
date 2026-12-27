import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BoobyTrapPayoff
import AFTD.Kb.GameTheoryEconomics.BoobyTrapMixedAttack

/-!
# booby_trap_guarantee

Topic: combinatorial_games   Node: bb093026de94

Provenance: formalization of a published result. Source: arXiv:2612.38048 Sec. 2.1

Given a finite, nonempty type V with decidable equality, a simple graph G on V, a weight function w : V → ℝ, and a mixed attack σ : BoobyTrapMixedAttack G, booby_trap_guarantee w σ is the infimum over all vertices v : V of booby_trap_payoff w σ v.
-/

/-- The worst-case expected payoff guaranteed by a mixed attack σ across all trap locations. -/
noncomputable def booby_trap_guarantee {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] {G : SimpleGraph V} (w : V → ℝ) (σ : BoobyTrapMixedAttack G) : ℝ := ⨅ v : V, booby_trap_payoff w σ v
