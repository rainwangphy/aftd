import AFTD.Prelude

/-!
# is_beta_flat

Topic: combinatorics   Node: 0454cb8b2c23

Provenance: formalization of a published result. Source: arXiv:2611.30333 Section 1, line 146

A 5-dimensional subspace F of (Fin 6 → ZMod 2) is a beta-flat with respect to a set K of planes if F contains exactly 5 planes of K and there exists a point (1-dimensional subspace) P contained in all 5 of these planes.
-/

open Classical in
/-- Predicate defining a beta-flat 5-subspace with respect to a set of planes K. -/
def is_beta_flat (K : Finset (Submodule (ZMod 2) (Fin 6 → ZMod 2)))
    (F : Submodule (ZMod 2) (Fin 6 → ZMod 2)) : Prop :=
  Module.finrank (ZMod 2) ↥F = 5 ∧
  (K.filter (fun B => B ≤ F)).card = 5 ∧
  ∃ P : Submodule (ZMod 2) (Fin 6 → ZMod 2),
    Module.finrank (ZMod 2) ↥P = 1 ∧ ∀ B ∈ K, B ≤ F → P ≤ B
