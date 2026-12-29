import AFTD.Prelude
import AFTD.Kb.Tcs.CoverageStatus
import AFTD.Kb.Tcs.IsStatusRow

/-!
# IsStatusCreditRule

Topic: online_algorithms   Node: 40a48b40d847

Provenance: formalization of a published result. Source: arXiv:2612.35875, Section 4, p. 7

A function r : List CoverageStatus → ℤ → ℝ is a status-based credit rule if: (1) for every list X and every integer i, if i < 0 or (X.length : ℤ) ≤ i, then r X i = 0; (2) for every status row X and every natural index i < X.length, if X[i] is CoverageStatus.C or CoverageStatus.S, then 0 ≤ r X (i : ℤ); and (3) for every status row X and every natural index i < X.length, if X[i] is CoverageStatus.Q, then r X (i : ℤ) ≤ 0.
-/

/-- Predicate for whether a credit rate assignment is a status-based credit rule. -/
def IsStatusCreditRule (r : List CoverageStatus → ℤ → ℝ) : Prop :=
  (∀ X i, (i < 0 ∨ (X.length : ℤ) ≤ i) → r X i = 0) ∧
  (∀ X, IsStatusRow X → ∀ (i : ℕ) (hi : i < X.length),
    (X[i]'hi = CoverageStatus.C ∨ X[i]'hi = CoverageStatus.S) → 0 ≤ r X (i : ℤ)) ∧
  (∀ X, IsStatusRow X → ∀ (i : ℕ) (hi : i < X.length),
    X[i]'hi = CoverageStatus.Q → r X (i : ℤ) ≤ 0)
