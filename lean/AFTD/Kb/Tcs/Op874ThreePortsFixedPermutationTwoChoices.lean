import AFTD.Prelude

/-!
# op874_three_ports_fixed_permutation_two_choices

Topic: graphs   Node: db6a9bef312e

Provenance: helper lemma. Local-state compatibility reduction for OP-874, https://arxiv.org/abs/2610.41950, Section 2.

A permutation of three ports fixing a specified port is either the identity or swaps the other two ports.
-/

theorem op874_three_ports_fixed_permutation_two_choices
    (p : Fin 3) (σ : Equiv.Perm (Fin 3)) (h : σ p = p) :
    ∃ i j : Fin 3, i ≠ j ∧ i ≠ p ∧ j ≠ p ∧
      (σ = Equiv.refl (Fin 3) ∨ σ = Equiv.swap i j) := by
  revert p σ
  decide
