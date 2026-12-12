import AFTD.Prelude

/-!
# is_degree_two_coverage

Topic: fair_division   Node: 222303a89df2

Provenance: formalization of a published result. Source: OP-3523

A set function v on subsets of Fin m is a weighted coverage valuation with feature degree at most two if there exist a feature universe Fin k, feature weights w ≥ 0, and item feature sets F such that each feature occurs on at most two goods and v(S) is the sum of weights of features covered by S.
-/

/-- A weighted coverage valuation whose features each occur on at most two goods. -/
def is_degree_two_coverage {m : ℕ} (v : Finset (Fin m) → ℝ) : Prop := ∃ (k : ℕ) (F : Fin m → Finset (Fin k)) (w : Fin k → ℝ),
    (∀ e, 0 ≤ w e) ∧
    (∀ e, (Finset.univ.filter (fun g => e ∈ F g)).card ≤ 2) ∧
    ∀ S, v S = ∑ e ∈ S.biUnion F, w e
