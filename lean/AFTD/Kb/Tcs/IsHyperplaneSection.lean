import AFTD.Prelude

/-!
# is_hyperplane_section

Topic: combinatorics   Node: 0ee15eef252c

Provenance: formalization of a published result. Source: arXiv:2611.30333 Section 3, lines 200-201

A finite set (Finset) K of submodules of the 6-dimensional vector space (Fin 6 → ZMod 2) over ZMod 2 is a hyperplane section if and only if K has cardinality 45, every subspace B ∈ K has finrank 3 over ZMod 2, for every 2-dimensional subspace L of (Fin 6 → ZMod 2), at most one subspace B ∈ K satisfies L ≤ B (that is, (K.filter (fun B => L ≤ B)).card ≤ 1), and for every 1-dimensional subspace P of (Fin 6 → ZMod 2), exactly 5 subspaces B ∈ K satisfy P ≤ B (that is, (K.filter (fun B => P ≤ B)).card = 5).
-/

open Classical in
/-- Predicate defining a hyperplane section on a 6-dimensional binary vector space. -/
def is_hyperplane_section (K : Finset (Submodule (ZMod 2) (Fin 6 → ZMod 2))) : Prop :=
  K.card = 45 ∧
  (∀ B ∈ K, Module.finrank (ZMod 2) ↥B = 3) ∧
  (∀ L : Submodule (ZMod 2) (Fin 6 → ZMod 2),
    Module.finrank (ZMod 2) ↥L = 2 → (K.filter (fun B => L ≤ B)).card ≤ 1) ∧
  (∀ P : Submodule (ZMod 2) (Fin 6 → ZMod 2),
    Module.finrank (ZMod 2) ↥P = 1 → (K.filter (fun B => P ≤ B)).card = 5)
