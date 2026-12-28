import AFTD.Prelude
import AFTD.Kb.Tcs.AvoidsPattern

/-!
# injective_word_complex

Topic: combinatorics   Node: 4158c45a266f

Provenance: formalization of a published result. Source: arXiv:2612.40442 Section 1

The complex of σ-avoiding injective words over {1, ..., n}, denoted I_n^σ, is the set of all injective words with entries in {1, ..., n} that avoid the pattern σ.
-/

/-- The complex of σ-avoiding injective words over {1, ..., n}. -/
def injective_word_complex (n : ℕ) (σ : List ℕ) : Set (List ℕ) :=
  { w | w.Nodup ∧ w.all (fun x => 1 ≤ x && x ≤ n) = true ∧ avoids_pattern σ w = true }
