import AFTD.Prelude

/-!
# lp_dot_product

Topic: integer_programming   Node: a1a548c92e4a

Provenance: formalization of a published result. Source: arXiv:2612.42422 Section 1

For a finite type α with decidable equality and two functions w, x : Sym2 α → ℝ on all unordered pairs, lp_dot_product w x is defined as the sum over all edges e in (⊤ : SimpleGraph α).edgeFinset of w e * x e.
-/

/-- Linear objective value of an edge vector given edge weights on K_V. -/
noncomputable def lp_dot_product {α : Type*} [Fintype α] [DecidableEq α]
    (w x : Sym2 α → ℝ) : ℝ := ∑ e ∈ (⊤ : SimpleGraph α).edgeFinset, w e * x e
