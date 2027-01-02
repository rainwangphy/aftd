import AFTD.Prelude
import AFTD.Kb.Tcs.AbelianSquareParikhVectors

/-!
# max_inequivalent_abelian_squares

Topic: combinatorics   Node: 76c4a447ed65

Provenance: formalization of a published result. Source: arXiv:2612.43809 Section 2

The maximum number M₂(n) of inequivalent Abelian squares in a binary word of length n, defined as the supremum of (abelian_square_parikh_vectors w).card over all words w in the Finset (Finset.univ : Finset (Fin n → Fin 2)).image List.ofFn of binary words of length n.
-/

/-- The maximum number M₂(n) of inequivalent Abelian squares in a binary word of length n. -/
def max_inequivalent_abelian_squares (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → Fin 2)).image List.ofFn).sup
    (fun w => (abelian_square_parikh_vectors w).card)
