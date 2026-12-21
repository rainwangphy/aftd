import AFTD.Prelude

/-!
# FashionType

Topic: combinatorial_games   Node: 066f7ef0b895

Provenance: formalization of a published result. Source: arXiv:2612.25267 Section 1

In the fashion game, each player has a type which is either a conformist or a rebel.
-/

/-- Player types in the fashion game: conformists seek to agree with neighbors, while rebels seek to disagree. -/
inductive FashionType : Type | conformist
  | rebel
deriving DecidableEq, Repr
