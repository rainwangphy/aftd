import AFTD.Prelude

/-!
# binary_dual_words

Topic: information   Node: 8a1688e7947e

Provenance: helper lemma. PR-3003, arXiv:2612.27233, Lemma V.9 (Rank and nullity), equation (33). Definition used to state the lemma.

The finite set of binary vectors v of length n with dot product zero against every word u of H, namely the dual code as a finite set.
-/

/-- The finite set of binary vectors v of length n with dot product zero against every word u of H, namely the dual code as a finite set. -/
noncomputable def binary_dual_words {n : ℕ} (H : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Finset (Fin n → ZMod 2) := by
  classical
  exact Finset.univ.filter fun v => ∀ u ∈ H, dotProduct v u = 0
