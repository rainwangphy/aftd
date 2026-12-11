import AFTD.Prelude

/-!
# momentPolynomial

Topic: combinatorics   Node: b9ff36457f11

Provenance: helper lemma. step towards moment_separation_degree_sqrt_ratio

The moment polynomial of two finite sets A, B of naturals: f = sum_{a in A} X^a - sum_{b in B} X^b in Z[X]. Its coefficient at i is 1_{i in A} - 1_{i in B}; two sets have equal j-th power sums for all j iff all signed power sums sum_i [X^i]f · i^j of f vanish.
-/

/-- Signed indicator polynomial of a pair of finite sets of naturals. -/
noncomputable def momentPolynomial (A B : Finset ℕ) : Polynomial ℤ := A.sum (fun a => (Polynomial.X : Polynomial ℤ) ^ a) - B.sum (fun b => (Polynomial.X : Polynomial ℤ) ^ b)
