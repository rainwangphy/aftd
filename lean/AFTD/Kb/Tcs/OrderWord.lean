import AFTD.Prelude
import AFTD.Kb.Tcs.StringOverlapLen

/-!
# order_word

Topic: approximation   Node: b0b452414779

Provenance: formalization of a published result. Source: scout/2612-46250-a-uniform-3-approximation-for-locally-greedy-superstrings.md:271

The word spelled by an order Q of strings, obtained by merging consecutive strings along their maximum proper suffix-prefix overlaps.
-/

/-- The word spelled by an order of strings merged along maximum proper overlaps. -/
def order_word {α : Type*} [DecidableEq α] : List (List α) → List α
| [] => []
| [u] => u
| u :: v :: rest =>
  u.take (u.length - string_overlap_len u v) ++ order_word (v :: rest)
