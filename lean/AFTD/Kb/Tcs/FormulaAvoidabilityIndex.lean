import AFTD.Prelude
import AFTD.Kb.Tcs.FormulaAvoidableOn

/-!
# formula_avoidability_index

Topic: combinatorics   Node: e55f8e72d431

Provenance: formalization of a published result. Source: arXiv:2612.26006 Sec. 1

The avoidability index of a formula $F : Finset (List V)$ is the infimum in $ℕ∞$ of all alphabet sizes $k : ℕ$ such that $F$ is avoidable on $k$ (satisfies formula_avoidable_on).
-/

/-- The avoidability index of a formula is the least size of an alphabet on which some infinite word avoids it. -/
noncomputable def formula_avoidability_index {V : Type*} (F : Finset (List V)) : ℕ∞ := sInf { (k : ℕ∞) | ∃ k' : ℕ, k = (k' : ℕ∞) ∧ formula_avoidable_on F k' }
