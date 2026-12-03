import AFTD.Prelude

/-!
# magic_rectangle_v

Topic: quantum   Node: fc67680221fb

Provenance: formalization of a published result. Source: arXiv:2612.01489 eq. (17)

The coordinate offset v_{T, j} = 1_{j in T} - (2|T| - 1)/(2(n - 1)) for a subset T and coordinate j.
-/

/-- The coordinate offsets v_{T, j} = 1_{j in T} - (2|T| - 1)/(2(n - 1)) for nonempty proper T. -/
noncomputable def magic_rectangle_v (n : ℕ) (T : Finset (Fin n)) (j : Fin n) : ℝ := (if j ∈ T then (1 : ℝ) else 0) - (2 * (T.card : ℝ) - 1) / (2 * ((n : ℝ) - 1))
