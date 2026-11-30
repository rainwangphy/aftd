import AFTD.Prelude
import AFTD.Kb.Tcs.HasSubspaceCompatibleIncompatibleFamily

/-!
# min_subspace_incompatible_family_size

Topic: quantum   Node: 5e6b7eaeee9a

Provenance: formalization of a published result. Source: arXiv:2610.37347, after Corollary 1

For a natural number d, min_subspace_incompatible_family_size d is the infimum in the natural numbers of the set of all k such that there exists a family of k binary measurements on C^d that is incompatible on C^d yet jointly measurable on every proper subspace of C^d.
-/

/-- The minimum integer k such that there exists a family of k binary measurements on C^d incompatible globally but compatible on all proper subspaces. -/
noncomputable def min_subspace_incompatible_family_size (d : ℕ) : ℕ := sInf {k : ℕ | has_subspace_compatible_incompatible_family d k}
