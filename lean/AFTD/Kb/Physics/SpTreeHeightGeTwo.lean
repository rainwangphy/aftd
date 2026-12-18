import AFTD.Prelude
import AFTD.Kb.Physics.SpTreeHeight
import AFTD.Kb.Physics.SpTreeMinPathLen
import AFTD.Kb.Physics.SpTreeMinCutSize
import AFTD.Kb.Physics.SeriesParallelTree

/-!
# sp_tree_height_ge_two

Topic: quantum_mechanics   Node: 980a71b6979d

Provenance: original. Related work: folklore

Every binary series-parallel reduction tree with shortest terminal path at least two and minimum terminal cut size at least two has height at least two.
-/

/-- Every series-parallel tree with shortest path and minimum cut at least 2 has height at least 2. -/
theorem sp_tree_height_ge_two (H : SeriesParallelTree)
    (hpath : 2 ≤ sp_tree_min_path_len H)
    (hcut : 2 ≤ sp_tree_min_cut_size H) :
    2 ≤ sp_tree_height H := by
  cases H with
  | leaf =>
    revert hpath
    decide
  | series A B =>
    cases A with
    | leaf =>
      cases B with
      | leaf =>
        revert hcut
        decide
      | series B1 B2 =>
        simp [sp_tree_height]
      | parallel B1 B2 =>
        simp [sp_tree_height]
    | series A1 A2 =>
      simp [sp_tree_height]
    | parallel A1 A2 =>
      simp [sp_tree_height]
  | parallel A B =>
    cases A with
    | leaf =>
      cases B with
      | leaf =>
        revert hpath
        decide
      | series B1 B2 =>
        simp [sp_tree_height]
      | parallel B1 B2 =>
        simp [sp_tree_height]
    | series A1 A2 =>
      simp [sp_tree_height]
    | parallel A1 A2 =>
      simp [sp_tree_height]
