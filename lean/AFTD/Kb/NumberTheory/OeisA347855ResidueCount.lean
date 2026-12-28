import AFTD.Prelude

/-!
# oeis_a347855_residue_count

Topic: elementary_number_theory   Node: 1a5acb714d19

Provenance: formalization of a published result. Source: arXiv:2612.38078 Lemma 23

The function oeis_a347855_residue_count takes two natural numbers q and n and returns the number of natural numbers k in Finset.Icc 1 n such that q divides n + 3 * k.
-/

/-- The number of natural numbers k between 1 and n such that q divides n + 3k. -/
def oeis_a347855_residue_count (q n : ℕ) : ℕ := ((Finset.Icc 1 n).filter (fun k => q ∣ n + 3 * k)).card
