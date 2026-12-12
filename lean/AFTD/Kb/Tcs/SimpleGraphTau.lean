import AFTD.Prelude

/-!
# simple_graph_tau

Topic: graphs   Node: 9d238b9fec96

Provenance: formalization of a published result. Source: arXiv:2612.17055 Section 1

For any natural number n, simple_graph_tau n is defined as the real value ((n : ℝ) - Real.sqrt (((n : ℝ) - 2) ^ 2 + 4)) / 2, where n is cast to the real numbers before arithmetic.
-/

/-- The extremal algebraic connectivity threshold tau_n = (n - sqrt((n - 2)^2 + 4)) / 2 for graphs on n vertices. -/
noncomputable def simple_graph_tau (n : ℕ) : ℝ := ((n : ℝ) - Real.sqrt (((n : ℝ) - 2) ^ 2 + 4)) / 2
