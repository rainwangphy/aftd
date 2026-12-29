import AFTD.Prelude

/-!
# admissible_words

Topic: combinatorics   Node: 9638aa19648a

Provenance: formalization of a published result. Source: arXiv:2612.42426, Section 1

The finset of admissible words of length r, where words are represented as functions w : Fin r → ℕ with values in Finset.range (m + 1), satisfying for each i : Fin m (with v = i.val + 1) that the number of positions t : Fin r with v ≤ w t is between L v and U v.
-/

/-- The finset of admissible words of length r on {0, ..., m} with entry bounds L and U. -/
def admissible_words (r m : ℕ) (L U : ℕ → ℕ) : Finset (Fin r → ℕ) := (Fintype.piFinset (fun _ : Fin r => Finset.range (m + 1))).filter
    (fun w => ∀ i : Fin m,
      let v := i.val + 1
      L v ≤ ((Finset.univ : Finset (Fin r)).filter (fun t : Fin r => v ≤ w t)).card ∧
      ((Finset.univ : Finset (Fin r)).filter (fun t : Fin r => v ≤ w t)).card ≤ U v)
