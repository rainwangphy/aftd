import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.CvDiamondTree

/-!
# cv_sp_diamond_decoration_tree

Topic: quantum_mechanics   Node: e3996acff254

Provenance: helper lemma. Explicit same-threshold construction for OP-3076

The diamond motif recursively decorated by placing a two-link path in parallel with two copies of the preceding motif in series.
-/

def cv_sp_diamond_decoration_tree : ℕ → SeriesParallelTree := fun n => Nat.rec cv_diamond_tree (fun _ H => .parallel (.series .leaf .leaf) (.series H H)) n
