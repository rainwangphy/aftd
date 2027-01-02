import AFTD.Prelude
import AFTD.Kb.Tcs.ParikhVector

/-!
# abelian_square_parikh_vectors

Topic: combinatorics   Node: f58dbbf83005

Provenance: formalization of a published result. Source: arXiv:2612.43809 Section 2

The Finset (ℕ × ℕ) of Parikh vectors of first halves of Abelian square factors in a binary word w : List (Fin 2), defined as the image under fun (i, j, _) => parikh_vector ((w.take j).drop i) of the triples (i, j, k) ∈ Finset.Iic w.length ×ˢ Finset.Iic w.length ×ˢ Finset.Iic w.length satisfying i < j ∧ j < k and parikh_vector ((w.take j).drop i) = parikh_vector ((w.take k).drop j).
-/

/-- The Finset of Parikh vectors of first halves of Abelian square factors in a binary word. -/
def abelian_square_parikh_vectors (w : List (Fin 2)) : Finset (ℕ × ℕ) :=
  (((Finset.Iic w.length ×ˢ Finset.Iic w.length ×ˢ Finset.Iic w.length).filter
    fun (i, j, k) => i < j ∧ j < k ∧
      parikh_vector ((w.take j).drop i) = parikh_vector ((w.take k).drop j)).image
    fun (i, j, _) => parikh_vector ((w.take j).drop i))
