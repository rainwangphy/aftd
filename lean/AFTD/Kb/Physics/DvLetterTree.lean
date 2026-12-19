import AFTD.Prelude
import AFTD.Kb.Physics.DvSpSubst
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.SpParallelBundle

/-!
# dv_letter_tree

Topic: quantum_mechanics   Node: cd1500ffe962

Provenance: helper lemma. step towards dv_periodic_diamond_balanced_minimizer_le_32

The series-parallel tree of a single letter bit: for true it is the series composition of two k-fold parallel bundles (P_k followed by squaring); for false it is the k-fold parallel bundle with every leaf replaced by a two-leaf series path (squaring then P_k).
-/

/-- Series-parallel tree representing one repeater letter map dv_repeater_map k b. -/
def dv_letter_tree (k : ℕ) (b : Bool) : SeriesParallelTree := if b then .series (sp_parallel_bundle k) (sp_parallel_bundle k) else dv_sp_subst (sp_parallel_bundle k) (.series .leaf .leaf)
