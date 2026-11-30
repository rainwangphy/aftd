import AFTD.Prelude
import AFTD.Kb.Tcs.MinSubspaceIncompatibleFamilySize
import AFTD.Kb.Tcs.SubspaceIncompatibleFamilyDimensionSquared
import AFTD.Kb.Tcs.HasSubspaceCompatibleIncompatibleFamily

/-!
# min_subspace_incompatible_family_size_le_dim_sq

Topic: quantum   Node: 8f5b801a7cf6

Provenance: formalization of a published result. Source: arXiv:2610.37347, Corollary 1

For every natural number d with 2 ≤ d, the minimal size min_subspace_incompatible_family_size d of a subspace-compatible globally incompatible family of binary measurements on C^d is at most d^2.
-/

/-- For d >= 2, the minimal size m(d) is at most d^2. -/
theorem min_subspace_incompatible_family_size_le_dim_sq (d : ℕ) (hd : 2 ≤ d) : min_subspace_incompatible_family_size d ≤ d ^ 2 := Nat.sInf_le (subspace_incompatible_family_dimension_squared d hd)
