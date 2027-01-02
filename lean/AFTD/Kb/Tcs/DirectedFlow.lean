import AFTD.Prelude

/-!
# DirectedFlow

Topic: information   Node: d9d920487d97

Provenance: formalization of a published result. Source: arXiv:2612.49229, Section II

A directed flow f of value R from source s to destination t on a finite vertex set V assigns a non-negative value f u v to each directed pair (u, v) such that the net outflow at s is R, the net outflow at t is -R, and the net outflow at all other vertices is 0.
-/

/-- Directed flow of value R from s to t on a finite vertex set. -/
def DirectedFlow {V : Type} [Fintype V] [DecidableEq V] (s t : V) (R : ℝ) (f : V → V → ℝ) : Prop :=
  (∀ u v, 0 ≤ f u v) ∧
  (∀ v, (∑ w, f v w) - (∑ u, f u v) = if v = s then R else if v = t then -R else 0)
