import AFTD.Prelude
import AFTD.Kb.Tcs.PatternRaceProb

/-!
# tournament_realizable_in_pattern_races

Topic: combinatorics   Node: af7d520f7587

Provenance: formalization of a published result. Source: arXiv:2612.33153 Sec. 14, question 5

A directed graph D on vertex type V is realizable in independent pattern races if there exists a coin bias p strictly between 0 and 1 and a word assignment f : V → List Bool such that for all distinct vertices u ≠ v, the winning probability pattern_race_prob p (f u) (f v) is strictly greater than 1 / 2 if and only if D.Adj u v.
-/

/-- A digraph is realizable in independent pattern races if some coin bias and binary words reproduce all its arcs under pattern_race_prob. -/
def tournament_realizable_in_pattern_races {V : Type*} (D : Digraph V) : Prop :=
  ∃ p : ℝ, 0 < p ∧ p < 1 ∧
    ∃ f : V → List Bool,
      ∀ u v : V, u ≠ v → (1 / 2 < pattern_race_prob p (f u) (f v) ↔ D.Adj u v)
