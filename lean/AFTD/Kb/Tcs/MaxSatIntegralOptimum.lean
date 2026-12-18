import AFTD.Prelude
import AFTD.Kb.Tcs.WeightedSatClause
import AFTD.Kb.Tcs.WeightedSatFormulaWeight

/-!
# max_sat_integral_optimum

Topic: approximation   Node: d38734d882d0

Provenance: formalization of a published result. Source: arXiv:2611.38240, Section 2, definition of OPT(I), using the supremum of a finite nonempty range.

With n : ℕ implicit, the integral optimum of F : List (WeightedSatClause n) is the real supremum (sSup) of the range of weighted_sat_formula_weight F over all assignments σ : Fin n → Bool.
-/

noncomputable def max_sat_integral_optimum {n : ℕ} (F : List (WeightedSatClause n)) : ℝ :=
  sSup (Set.range (weighted_sat_formula_weight F))
