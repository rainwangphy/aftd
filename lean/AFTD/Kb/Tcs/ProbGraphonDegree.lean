import AFTD.Prelude

/-!
# prob_graphon_degree

Topic: combinatorics   Node: 0b95c35cd1dc

Provenance: formalization of a published result. Source: arXiv:2612.51107:269

The colour degree of a q-colour probability graphon W at vertex x in [0, 1] for colour i in Fin q is the integral of W(x, y, i) over y in [0, 1].
-/

/-- The colour degree marginal of a q-colour probability graphon. -/
noncomputable def prob_graphon_degree {q : ℕ} (W : ℝ → ℝ → Fin q → ℝ) (i : Fin q) (x : ℝ) : ℝ := ∫ y in Set.Icc (0:ℝ) 1, W x y i
