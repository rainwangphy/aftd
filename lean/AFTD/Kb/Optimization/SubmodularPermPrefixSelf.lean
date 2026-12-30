import AFTD.Prelude
import AFTD.Kb.Optimization.SubmodularPermPrefix

/-!
# submodular_perm_prefix_self

Topic: submodular   Node: 059474cb207a

Provenance: helper lemma. arXiv:2612.43047 Section 3.1

For any natural number n and any permutation π of Fin n (represented as Equiv.Perm (Fin n)), the prefix submodular_perm_prefix π n of length n equals Finset.univ.
-/

/-- The prefix of length n is the universal set. -/
theorem submodular_perm_prefix_self {n : ℕ} (π : Equiv.Perm (Fin n)) : submodular_perm_prefix π n = Finset.univ := by
  simp [submodular_perm_prefix]
