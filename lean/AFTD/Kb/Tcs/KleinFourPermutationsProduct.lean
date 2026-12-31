import AFTD.Prelude
import AFTD.Kb.Tcs.V4Perm1
import AFTD.Kb.Tcs.V4Perm2
import AFTD.Kb.Tcs.V4Perm3

/-!
# klein_four_permutations_product

Topic: graphs   Node: 8c5dd26c203e

Provenance: helper lemma. arXiv:2612.47691 Lemma 3

The composition of the three non-trivial permutations (0 1)(2 3), (0 2)(1 3), and (0 3)(1 2) of the Klein four-group is the identity permutation.
-/

/-- The product of the three non-identity permutations of the Klein four-group is the identity. -/
theorem klein_four_permutations_product : v4_perm1 * v4_perm2 * v4_perm3 = 1 := by
  ext x
  fin_cases x <;> rfl
