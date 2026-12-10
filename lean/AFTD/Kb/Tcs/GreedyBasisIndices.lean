import AFTD.Prelude

/-!
# greedy_basis_indices

Topic: combinatorics   Node: 7cfb6b677569

Provenance: formalization of a published result. Source: arXiv:2612.10695, Section 1

The set of indices belonging to the greedy basis of a sequence of vectors v : Fin N → Fin d → ℝ, formed by scanning in increasing index order and retaining each vector linearly independent of those already retained (equivalently, not in the span of preceding vectors).
-/

open scoped Classical in
/-- The greedy basis index set of a sequence of vectors, selecting each vector not in the linear span of previous ones. -/
noncomputable def greedy_basis_indices {d N : ℕ} (v : Fin N → Fin d → ℝ) : Finset (Fin N) := Finset.univ.filter (fun k ↦ v k ∉ Submodule.span ℝ (v '' {i : Fin N | i < k}))
