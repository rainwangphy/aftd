import AFTD.Prelude

/-!
# AmalgamColor

Topic: combinatorics   Node: 01b820b9aa46

Provenance: formalization of a published result. Source: arXiv:2611.30718 Definition 2.1

The inductive type AmalgamColor Y α β with four constructors: vertical taking an unordered pair in Sym2 Y, horizontal taking an element of α, diagonal taking an element of α, an element of β, and a Bool, and a nullary constructor loop.
-/

/-- The color palette for the amalgamation coloring c ⊗ d. -/
inductive AmalgamColor (Y α β : Type*) | vertical (e : Sym2 Y)
| horizontal (c : α)
| diagonal (c : α) (d : β) (pos : Bool)
| loop
deriving DecidableEq
