import AFTD.Prelude

/-!
# odd_covering_l

Topic: information   Node: 2eaa819e52a9

Provenance: formalization of a published result. Source: arXiv:2612.49172 Sec. 2

For natural numbers q and n, odd_covering_l q n is defined as 1 + n * (q - 1).
-/

/-- The parameter L = 1 + n(q-1) for alphabet size q and block length n. -/
def odd_covering_l (q n : ℕ) : ℕ := 1 + n * (q - 1)
