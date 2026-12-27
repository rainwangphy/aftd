import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BoobyTrapMixedAttack

/-!
# booby_trap_payoff

Topic: combinatorial_games   Node: 5cf00b3e272e

Provenance: formalization of a published result. Source: arXiv:2612.38048 Sec. 2.1

Given a type V with decidable equality, a simple graph G on V, a vertex weight function w : V → ℝ, a mixed attack σ : BoobyTrapMixedAttack G, and a vertex v : V, booby_trap_payoff w σ v is defined as the sum over S ∈ σ.support of (if v ∉ S then σ.prob S * ∑ u ∈ S, w u else 0).
-/

/-- The expected payoff of attack σ against trap at v with vertex rewards w. -/
def booby_trap_payoff {V : Type*} [DecidableEq V] {G : SimpleGraph V} (w : V → ℝ) (σ : BoobyTrapMixedAttack G) (v : V) : ℝ := ∑ S ∈ σ.support, if v ∉ S then σ.prob S * ∑ u ∈ S, w u else 0
