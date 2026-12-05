import AFTD.Prelude

/-!
# myhill_nerode_index

Topic: automata   Node: 393e30c70a2a

Provenance: formalization of a published result. Source: arXiv:2612.05989 Sec. 2

The Myhill-Nerode index of a language L is the natural number of distinct left quotients of L, defined as the Nat.card of the range of its left quotient map L.leftQuotient.
-/

/-- The Myhill-Nerode index of a language is the number of distinct left quotients. -/
noncomputable def myhill_nerode_index {α : Type*} (L : Language α) : ℕ := Nat.card (Set.range L.leftQuotient)
