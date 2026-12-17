import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsNonprimeFactorable

/-!
# nonprime_matrix_product_count

Topic: graphs   Node: 2387356a5cf1

Provenance: formalization of a published result. Source: arXiv:2512.24864

For any natural number n, nonprime_matrix_product_count n is the number of simple graphs on Fin n that satisfy simple_graph_is_nonprime_factorable.
-/

open scoped Classical in
/-- The number of labelled simple graphs on Fin n that admit a nonprime matrix product factorization. -/
noncomputable def nonprime_matrix_product_count (n : ℕ) : ℕ := Fintype.card { G : SimpleGraph (Fin n) // simple_graph_is_nonprime_factorable G }
