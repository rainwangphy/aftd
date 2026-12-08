import AFTD.Prelude

/-!
# FiniteSellerDist

Topic: mechanism_design   Node: 03f073637dff

Provenance: formalization of a published result. Source: arXiv:2612.03036:1195

A structure parameterized by an arbitrary finite index type (κ : Type*) [Fintype κ], representing a discrete seller cost distribution with cost function c : κ → ℝ satisfying 0 ≤ c j for all j : κ, and probability weights f : κ → ℝ satisfying 0 ≤ f j for all j : κ and ∑ j, f j = 1.
-/

/-- A discrete seller distribution with finitely many costs. -/
structure FiniteSellerDist (κ : Type*) [Fintype κ] where
  c : κ → ℝ
  f : κ → ℝ
  hc : ∀ j, 0 ≤ c j
  hf : ∀ j, 0 ≤ f j
  hsum : ∑ j, f j = 1
