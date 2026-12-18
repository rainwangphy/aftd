import AFTD.Prelude

/-!
# coloring_output

Topic: information   Node: 7d1d328470b1

Provenance: formalization of a published result. Source: scout/2612-27023-capacity-and-reconstructibility-of-coloring-channels.md:195

Given a type α with decidable equality, a finite subset I of α, and a list w of elements of α, the I-colored subsequence coloring_output I w is the list obtained by filtering w to keep only those elements that belong to I.
-/

/-- The I-colored subsequence of a word, keeping only entries belonging to I. -/
def coloring_output {α : Type*} [DecidableEq α] (I : Finset α) (w : List α) : List α := w.filter (· ∈ I)
