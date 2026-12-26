import AFTD.Prelude
import AFTD.Kb.Tcs.ContainsPattern

/-!
# avoids_pattern

Topic: combinatorics   Node: 8a4f6a3dbe25

Provenance: formalization of a published result. Source: arXiv:2612.40442:77

A list w avoids a pattern p if w does not contain p.
-/

/-- Predicate checking whether a word w avoids a permutation pattern p. -/
def avoids_pattern (p : List ℕ) (w : List ℕ) : Bool :=
  !contains_pattern p w
