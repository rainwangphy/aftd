import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HeapOptions

/-!
# game_step

Topic: combinatorial_games   Node: 1ed293016c4e

Provenance: formalization of a published result. Source: arXiv:2612.33204 Section 2.1

For octal digits d0, d1, d2 : ℕ and positions M, M' : Multiset ℕ+, game_step d0 d1 d2 M M' holds if there exist a heap h ∈ M and an option R ∈ heap_options d0 d1 d2 h such that M' = M - {h} + R.
-/

/-- Single-step transition relation on positions (multisets of heap sizes) under octal digits d0, d1, d2. -/
def game_step (d0 d1 d2 : ℕ) (M M' : Multiset ℕ+) : Prop :=
  ∃ (h : ℕ+) (R : Multiset ℕ+), h ∈ M ∧ R ∈ heap_options d0 d1 d2 h ∧ M' = M - {h} + R
