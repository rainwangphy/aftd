import AFTD.Prelude

/-!
# list_switches

Topic: learning   Node: bb3d7e22418c

Provenance: formalization of a published result. Source: arXiv:2611.28727 Fig. 9

The function list_switches counts the number of indices where adjacent elements in a list of booleans differ, defined recursively.
-/

/-- The number of label switches between adjacent elements in a list of booleans. -/
def list_switches : List Bool → ℕ
| a :: b :: l => (if a = b then 0 else 1) + list_switches (b :: l)
| _ => 0
