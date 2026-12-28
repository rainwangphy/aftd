import AFTD.Prelude

/-!
# StatusLetter

Topic: online_algorithms   Node: b79f1c018f56

Provenance: formalization of a published result. Source: arXiv:2612.35875 Section 4

A column status is either covered (C), supported (S), or quiet (Q).
-/

/-- The three column statuses in the First-Fit interval coloring analysis: covered (C), supported (S), and quiet (Q). -/
inductive StatusLetter where
  | C : StatusLetter
  | S : StatusLetter
  | Q : StatusLetter
deriving DecidableEq, Repr
