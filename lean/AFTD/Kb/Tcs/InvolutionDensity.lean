import AFTD.Prelude

/-!
# involution_density

Topic: combinatorics   Node: 7e97970a5472

Provenance: formalization of a published result. Source: arXiv:2204.09666

The density of elements g in a finite group G satisfying g² = 1.
-/

/-- The density of involutions in a finite group G. -/
noncomputable def involution_density (G : Type*) [Group G] [Fintype G] [DecidableEq G] : ℝ :=
  (Finset.filter (fun g : G => g ^ 2 = 1) Finset.univ).card / (Fintype.card G : ℝ)
