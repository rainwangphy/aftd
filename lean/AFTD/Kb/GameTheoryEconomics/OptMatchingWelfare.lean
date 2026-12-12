import AFTD.Prelude

/-!
# opt_matching_welfare

Topic: social_choice   Node: b62d83e40020

Provenance: formalization of a published result. Source: arXiv:2612.16854:156

For a natural number n with [Nonempty (Fin n)] and a valuation profile v : Fin n → Fin n → NNReal, opt_matching_welfare n v is the supremum over all permutations M : Equiv.Perm (Fin n) of the sum over all i : Fin n of v i (M i) in NNReal.
-/

/-- Optimal social welfare over all perfect matchings. -/
noncomputable def opt_matching_welfare (n : ℕ) [Nonempty (Fin n)] (v : Fin n → Fin n → NNReal) : NNReal := Finset.univ.sup' Finset.univ_nonempty (fun M : Equiv.Perm (Fin n) => ∑ i, v i (M i))
