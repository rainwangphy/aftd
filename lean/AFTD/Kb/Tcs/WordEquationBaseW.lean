import AFTD.Prelude

/-!
# word_equation_base_w

Topic: combinatorics   Node: 42fe72cba3d4

Provenance: formalization of a published result. Source: arXiv:2612.14075, Section 3.3

The 72-letter base word W over {0, 1} formed by concatenating xyxxyyxyxxyxxyyxyyxxyyxyxxyxxyyxyyxx and yyxxyxxyyxyyxyxxyyxxyxxyyxyyxyxxyyxy, with 0 representing x and 1 representing y.
-/

/-- The 72-letter binary base word W from Section 3.3. -/
def word_equation_base_w : List (Fin 2) := [0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0,
   1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1]
