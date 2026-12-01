import AFTD.Prelude

/-!
# MaxLlDupIsLetterDuplicated

Topic: algorithms   Node: d4516a61f034

Provenance: formalization of a published result. Source: arXiv:2611.35916 Definition 2.1

A list is letter-duplicated if it is empty or can be decomposed into a run of a symbol of length at least 2 followed by a letter-duplicated tail whose leading symbol is distinct from that symbol.
-/

/-- Inductive definition of a letter-duplicated list: every run has length at least 2 and adjacent runs have distinct letters. -/
inductive MaxLlDupIsLetterDuplicated {α : Type*} : List α → Prop | nil : MaxLlDupIsLetterDuplicated []
  | cons (a : α) (k : ℕ) (hk : 2 ≤ k) (tail : List α)
      (htail : MaxLlDupIsLetterDuplicated tail)
      (hsep : ∀ h t, tail = h :: t → h ≠ a) :
      MaxLlDupIsLetterDuplicated (List.replicate k a ++ tail)
