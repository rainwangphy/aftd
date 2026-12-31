import AFTD.Prelude
import AFTD.Kb.Tcs.StringOverlapLen

/-!
# order_positions

Topic: approximation   Node: 72a6be038921

Provenance: formalization of a published result. Source: scout/2612-46250-a-uniform-3-approximation-for-locally-greedy-superstrings.md:271

The sequence of start positions for the strings in an order Q, starting with 0 for the first string and shifting each subsequent start by the length of the previous string minus the overlap between them.
-/

/-- The placement start positions of an order of strings. -/
def order_positions {α : Type*} [DecidableEq α] : List (List α) → List ℕ
| [] => []
| [_] => [0]
| u :: v :: rest =>
  0 :: (order_positions (v :: rest)).map (fun p => p + u.length - string_overlap_len u v)
