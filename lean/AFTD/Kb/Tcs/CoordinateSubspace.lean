import AFTD.Prelude

/-!
# coordinate_subspace

Topic: information   Node: c82fa02fe8c0

Provenance: original. Related work: arXiv:2612.27234 Section 2

For a semiring K, a natural number n, and a subset S of {0, ..., n-1}, the coordinate subspace coordinate_subspace K S is the submodule of functions from Fin n to K that vanish outside S.
-/

/-- The coordinate subspace of K^n supported on a subset S of indices. -/
def coordinate_subspace (K : Type*) [Semiring K] {n : ℕ} (S : Finset (Fin n)) :
    Submodule K (Fin n → K) := {
  carrier := { v | ∀ i ∉ S, v i = 0 }
  zero_mem' := by intro i hi; rfl
  add_mem' := by intro a b ha hb i hi; simp [ha i hi, hb i hi]
  smul_mem' := by intro c x hx i hi; simp [hx i hi]
}
