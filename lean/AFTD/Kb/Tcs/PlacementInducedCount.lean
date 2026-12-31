import AFTD.Prelude

/-!
# placement_induced_count

Topic: approximation   Node: 84f503d5b43a

Provenance: formalization of a published result. Source: arXiv:2612.46250 Section 2.1

The number of occurrences of s in w induced by the placement family pos is the number of starting positions i where s occurs in w and the interval of the occurrence is contained in the placed interval of some input in S.
-/

/-- The number of occurrences of s in w induced by the placements pos of strings from S. -/
def placement_induced_count {α : Type*} [DecidableEq α]
    (w : List α) (S : Finset (List α)) (pos : List α → ℕ) (s : List α) : ℕ :=
  ((Finset.range (w.length + 1)).filter fun i =>
    (w.drop i).take s.length = s ∧
    ∃ u ∈ S, pos u ≤ i ∧ i + s.length ≤ pos u + u.length).card
