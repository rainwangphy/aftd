import AFTD.Prelude

/-!
# matrix_row_subset_cols

Topic: combinatorics   Node: 114484b3208b

Provenance: formalization of a published result. Source: arXiv:2612.29378 Theorem 5.2

Given a type m, a finite type n, a type R with zero, an m × n matrix A over R, and a finite set of row indices S : Finset m, `matrix_row_subset_cols A S` is the finite set of column indices j ∈ n such that A i j ≠ 0 for some row i ∈ S.
-/

open scoped Classical in
/-- The finset of columns containing at least one nonzero entry among the rows indexed by S. -/
noncomputable def matrix_row_subset_cols {m n : Type*} [Fintype n] {R : Type*} [Zero R]
    (A : Matrix m n R) (S : Finset m) : Finset n := Finset.filter (fun j => ∃ i ∈ S, A i j ≠ 0) Finset.univ
