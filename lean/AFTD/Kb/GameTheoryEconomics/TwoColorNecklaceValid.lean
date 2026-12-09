import AFTD.Prelude

/-!
# two_color_necklace_valid

Topic: fair_division   Node: c9f4d217702f

Provenance: formalization of a published result. Source: arXiv:2612.09956, Section 4.7

An open necklace of even length n >= 4 in two colors has each color appearing a positive even number of times.
-/

/-- An open necklace of even length n >= 4 in two colors has each color appearing a positive even number of times. -/
def two_color_necklace_valid (n : ℕ) (N : Fin n → Bool) : Prop := 4 ≤ n ∧ Even n ∧
  (∀ c : Bool, 0 < (Finset.univ.filter (fun (i : Fin n) => N i = c)).card ∧
    Even (Finset.univ.filter (fun (i : Fin n) => N i = c)).card)
