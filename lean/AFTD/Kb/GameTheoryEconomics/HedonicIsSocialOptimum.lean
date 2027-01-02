import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HedonicUtility

/-!
# hedonic_is_social_optimum

Topic: general_equilibrium   Node: 7b4c78b95f84

Provenance: formalization of a published result. Source: arXiv:2612.44645, Sec. 2

In a simple fractional hedonic game on a simple graph G over a finite vertex type V, a partition π : Setoid V is a social optimum (hedonic_is_social_optimum G π) if for every partition π' : Setoid V, the sum over all vertices i of hedonic_utility G π' i is less than or equal to the sum over all vertices i of hedonic_utility G π i.
-/

/-- A partition maximizes utilitarian social welfare in a simple fractional hedonic game. -/
def hedonic_is_social_optimum {V : Type*} [Fintype V] (G : SimpleGraph V) (π : Setoid V) : Prop := open scoped Classical in ∀ π' : Setoid V, (∑ i : V, hedonic_utility G π' i) ≤ (∑ i : V, hedonic_utility G π i)
