import AFTD.Prelude
import AFTD.Kb.Tcs.MinSubspaceIncompatibleFamilySize
import AFTD.Kb.Tcs.SubspaceIncompatibleFamilyThreeThree
import AFTD.Kb.Tcs.HasSubspaceCompatibleIncompatibleFamily

/-!
# min_subspace_incompatible_family_size_le_three

Topic: quantum   Node: 9212563433cc

Provenance: helper lemma. arXiv:2610.37347, after Corollary 1

The minimal size min_subspace_incompatible_family_size 3 of a subspace-compatible globally incompatible family of binary measurements in dimension 3 is at most 3.
-/

/-- The minimal size m(3) is at most 3. -/
theorem min_subspace_incompatible_family_size_le_three : min_subspace_incompatible_family_size 3 ≤ 3 := Nat.sInf_le subspace_incompatible_family_three_three
