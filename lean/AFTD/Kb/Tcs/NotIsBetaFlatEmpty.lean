import AFTD.Prelude
import AFTD.Kb.Tcs.IsBetaFlat

/-!
# not_is_beta_flat_empty

Topic: combinatorics   Node: b3af34070ff8

Provenance: helper lemma. folklore

No 5-dimensional subspace is a beta-flat with respect to the empty set of planes in (Fin 6 → ZMod 2).
-/

/-- Sanity lemma: no 5-subspace is a beta-flat for the empty family of planes. -/
theorem not_is_beta_flat_empty (F : Submodule (ZMod 2) (Fin 6 → ZMod 2)) :
    ¬ is_beta_flat ∅ F := by
  rintro ⟨-, h, -⟩
  simp at h
