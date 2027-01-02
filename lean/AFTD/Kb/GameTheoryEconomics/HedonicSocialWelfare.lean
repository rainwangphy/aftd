import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HedonicUtility

/-!
# hedonic_social_welfare

Topic: general_equilibrium   Node: 5f4216327166

Provenance: formalization of a published result. Source: arXiv:2612.44645, Sec. 2

In a simple fractional hedonic game on a simple graph G over a finite vertex type V, the utilitarian social welfare hedonic_social_welfare G π of a partition π : Setoid V is the rational number given by the sum over all vertices i : V of hedonic_utility G π i.
-/

/-- Utilitarian social welfare of a partition in a simple fractional hedonic game. -/
noncomputable def hedonic_social_welfare {V : Type*} [Fintype V] (G : SimpleGraph V) (π : Setoid V) : ℚ := open scoped Classical in ∑ i : V, hedonic_utility G π i
