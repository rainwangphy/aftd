import AFTD.Prelude

/-!
# zmod_join_complex

Topic: combinatorics   Node: f88fd095fca7

Provenance: formalization of a published result. Source: arXiv:2612.13068, Section 3

For natural numbers p and m, zmod_join_complex p m is the bundled AbstractSimplicialComplex on the vertex type ZMod p × Fin m whose faces are finite nonempty subsets whose elements have pairwise distinct second coordinates in Fin m.
-/

/-- The m-fold join complex of ZMod p is the bundled AbstractSimplicialComplex on ZMod p × Fin m with faces having pairwise distinct second coordinates. -/
def zmod_join_complex (p : ℕ) (m : ℕ) :
    AbstractSimplicialComplex (ZMod p × Fin m) where
  faces := { s | s.Nonempty ∧ (∀ x ∈ s, ∀ y ∈ s, (x : ZMod p × Fin m).2 = (y : ZMod p × Fin m).2 → x = y) }
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, fun t hts ht => ⟨ht, fun x hx y hy h => hs.2 x (hts hx) y (hts hy) h⟩⟩
  singleton_mem v := by
    refine ⟨Finset.singleton_nonempty _, ?_⟩
    intro x hx y hy _
    simp only [Finset.mem_singleton] at hx hy
    rw [hx, hy]
