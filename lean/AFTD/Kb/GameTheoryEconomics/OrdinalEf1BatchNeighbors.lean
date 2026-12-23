import AFTD.Prelude

/-!
# ordinal_ef1_batch_neighbors

Topic: fair_division   Node: 901e57c8c364

Provenance: helper lemma. OP-4259, IN-2620. The lottery variant proposed here uses the owner-change distance of arXiv:2612.18859 §2. Theorem 3 there studies repairs of deterministic allocations. Here both laws are prescribed and each pair of rankings can have its own coupling.

Two permutations from rank positions to labeled goods are neighbors for budget h if deleting the same set of at most h goods makes the two orders agree on all remaining goods.
-/

def ordinal_ef1_batch_neighbors {m : ℕ} (h : ℕ) (π σ : Equiv.Perm (Fin m)) : Prop :=
  ∃ D : Finset (Fin m), D.card ≤ h ∧ ∀ x ∉ D, ∀ y ∉ D,
    (π.symm x < π.symm y ↔ σ.symm x < σ.symm y)
