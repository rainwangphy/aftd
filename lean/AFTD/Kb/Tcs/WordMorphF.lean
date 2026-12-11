import AFTD.Prelude

/-!
# word_morph_F

Topic: combinatorics   Node: 2ac248a007c2

Provenance: formalization of a published result. Source: arXiv:2612.14075, Section 3.1

The morphism F(t) = t x t y t over words over {0, 1}, where 0 represents x and 1 represents y.
-/

/-- The word morphism F(t) = txtyt over binary words. -/
def word_morph_F (t : List (Fin 2)) : List (Fin 2) := t ++ [0] ++ t ++ [1] ++ t
