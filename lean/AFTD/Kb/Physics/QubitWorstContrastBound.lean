import AFTD.Prelude

/-!
# qubit_worst_contrast_bound

Topic: quantum_mechanics   Node: fdff4edfae94

Provenance: formalization of a published result. Source: knowledgebase, OP-3725

The function of n : ℕ equal to 1/3 if n = 3, 1 - √3/2 if n = 5, and 2 / (3 * n) for all other n.
-/

/-- The conjectured maximum worst-case logical contrast: 1/3 for n=3, 1 - √3/2 for n=5, and 2/(3n) for all other n ≥ 4. -/
noncomputable def qubit_worst_contrast_bound (n : ℕ) : ℝ :=
  if n = 3 then 1 / 3
  else if n = 5 then 1 - Real.sqrt 3 / 2
  else 2 / (3 * (n : ℝ))
