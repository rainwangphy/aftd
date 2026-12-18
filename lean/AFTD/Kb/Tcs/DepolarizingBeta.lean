import AFTD.Prelude

/-!
# depolarizing_beta

Topic: information   Node: adfffe92ebee

Provenance: formalization of a published result. Source: arXiv:2612.27233, Eq. (11)

For a shrinking factor lambda, the depolarizing walk base rate beta is defined as (1/2) * (Real.sqrt ((1 + 3 * lambda) * (1 - lambda)) + 1 - lambda).
-/

/-- The base rate beta(lambda) of the depolarizing channel walk representation. -/
noncomputable def depolarizing_beta (lam : ℝ) : ℝ := (1 / 2) * (Real.sqrt ((1 + 3 * lam) * (1 - lam)) + 1 - lam)
