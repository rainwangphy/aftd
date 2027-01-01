import AFTD.Prelude

/-!
# simple_fractional_hedonic_social_welfare

Topic: general_equilibrium   Node: ad73402dba1d

Provenance: formalization of a published result. Source: arXiv:2612.44645 Section 2

For a finite type V with decidable equality, a simple graph G on V, and a partition P of type Finpartition (Finset.univ : Finset V), the utilitarian social welfare simple_fractional_hedonic_social_welfare G P in the rational numbers ℚ is the sum over C ∈ P.parts of (2 * (G.induce (C : Set V)).edgeFinset.card : ℚ) / C.card.
-/

/-- Utilitarian social welfare of a partition in a simple fractional hedonic game on a simple graph G. -/
noncomputable def simple_fractional_hedonic_social_welfare
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) : ℚ := open scoped Classical in
  ∑ C ∈ P.parts, (2 * (G.induce (C : Set V)).edgeFinset.card : ℚ) / C.card
