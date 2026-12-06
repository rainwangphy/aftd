import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree

/-!
# sp_tree_terminal_bridge_count

Topic: quantum_mechanics   Node: c9464e158ebc

Provenance: original. Related work: He, Hou, Shu and Zhao, arXiv:2612.01750v1, Theorem 4.21 and Corollary 4.28; Hu et al., Science Advances 11, eadt2404 (2025), supplement §S2.

Count elementary edges which individually disconnect the terminals. Assign a leaf count one, sum the two child counts at a series node, and assign zero at any parallel node.
-/

def sp_tree_terminal_bridge_count (H : SeriesParallelTree) : ℕ :=
  match H with
  | .leaf => 1
  | .series A B => sp_tree_terminal_bridge_count A + sp_tree_terminal_bridge_count B
  | .parallel _ _ => 0
