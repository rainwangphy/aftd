import AFTD.Prelude
import AFTD.Kb.Tcs.FixedSublattice
import AFTD.Kb.Tcs.EvalProdInvolutions
import AFTD.Kb.Tcs.IsGradedOfRank

/-!
# UnconditionalLattice

Topic: combinatorics   Node: f9db2f57fd14

Provenance: formalization of a published result. Source: arXiv:2612.45590 Definition 1.3

A structure UnconditionalLattice d L for a natural number d and a finite lattice L, specifying a family s : Fin d → L ≃o L of involutive, pairwise commuting order isomorphisms such that for every finset I : Finset (Fin d), the fixed sublattice fixed_sublattice s I is graded of rank d + 1 - I.card, and an element x : L is fixed by eval_prod_involutions s I if and only if s i x = x for all i ∈ I.
-/

/-- An unconditional lattice of rank d + 1. -/
structure UnconditionalLattice (d : ℕ) (L : Type*) [Lattice L] [Fintype L] where
  s : Fin d → L ≃o L
  involutive : ∀ i, s i * s i = 1
  pairwise_comm : ∀ i j, s i * s j = s j * s i
  graded_fixed : ∀ I : Finset (Fin d),
    is_graded_of_rank (fixed_sublattice s I) (d + 1 - I.card)
  fix_prod_eq_fixed : ∀ I : Finset (Fin d),
    ∀ x : L, eval_prod_involutions s I x = x ↔ ∀ i ∈ I, s i x = x
