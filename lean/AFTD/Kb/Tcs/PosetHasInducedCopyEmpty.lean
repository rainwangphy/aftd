import AFTD.Prelude
import AFTD.Kb.Tcs.PosetHasInducedCopy

/-!
# poset_has_induced_copy_empty

Topic: combinatorics   Node: 9dbb699836eb

Provenance: helper lemma. arXiv:2612.44961 Sec. 1

For any nonempty poset P and any natural number n, the empty family of subsets of {0, ..., n-1} contains no induced copy of P.
-/

/-- The empty family of subsets contains no induced copy of any nonempty poset P. -/
theorem poset_has_induced_copy_empty (P : Type*) [PartialOrder P] [Nonempty P] (n : ℕ) : ¬ poset_has_induced_copy P (∅ : Finset (Finset (Fin n))) := by
  intro ⟨f, hf⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty P)
  exact Finset.notMem_empty (f p) (hf p)
