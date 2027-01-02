import AFTD.Prelude

/-!
# subtour_lp_feasible

Topic: integer_programming   Node: 79ecbfbfe6b0

Provenance: formalization of a published result. Source: arXiv:2612.42422 Section 1

A vector x on the edges of the complete graph on a finite vertex set V is feasible for the subtour LP relaxation of the TSP if it is loopless, takes values in [0, 1], has degree 2 at every vertex, and every nonempty proper cut has capacity at least 2.
-/

/-- Feasibility for the Dantzig-Fulkerson-Johnson subtour elimination LP relaxation of the TSP. -/
def subtour_lp_feasible {V : Type*} [Fintype V] [DecidableEq V] (x : Sym2 V → ℝ) : Prop := (∀ v : V, x s(v, v) = 0) ∧
  (∀ e : Sym2 V, 0 ≤ x e ∧ x e ≤ 1) ∧
  (∀ v : V, (∑ u : V, x s(u, v)) = 2) ∧
  (∀ S : Finset V, S.Nonempty → S ⊂ Finset.univ → 2 ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, x s(u, v))
