import AFTD.Prelude
import AFTD.Kb.Tcs.DoubleStarGraph
import AFTD.Kb.Tcs.WeakenedGraphRamseyNumber

/-!
# least_supertrivial_weakened_balanced_double_star_param

Topic: graphs   Node: e2bbf783b0d9

Provenance: formalization of a published result. Source: arXiv:2612.18292 Problem 9.1

The least integer a ≥ 2 such that the 2-chromatic 3-colour Ramsey number of the balanced double star D(a,a) strictly exceeds 2a + 2.
-/

/-- The least parameter a ≥ 2 such that R³₂(D(a,a)) > 2a+2. -/
noncomputable def least_supertrivial_weakened_balanced_double_star_param : ℕ := sInf {a : ℕ | 2 ≤ a ∧ 2 * a + 2 < weakened_graph_ramsey_number (double_star_graph a a) 3}
