import AFTD.Prelude

/-!
# is_weighted_coverage

Topic: fair_division   Node: 5edda554ef5f

Provenance: formalization of a published result. Source: arXiv:2612.14349 Sec. 2

A set function v on subsets of Fin m is a weighted-coverage valuation if there exist a finite feature universe Fin k, a mapping F from Fin m to Finset (Fin k), and nonnegative weights w on Fin k such that for every subset S of Fin m, v(S) is the sum of w(e) over all features e in the union of F(g) for g in S.
-/

/-- A valuation is weighted-coverage if it is the sum of nonnegative weights of features covered by the subset of goods. -/
def is_weighted_coverage {m : ℕ} (v : Finset (Fin m) → ℝ) : Prop :=
  ∃ (k : ℕ) (F : Fin m → Finset (Fin k)) (w : Fin k → ℝ),
    (∀ e, 0 ≤ w e) ∧ ∀ S : Finset (Fin m), v S = ∑ e ∈ S.biUnion F, w e
