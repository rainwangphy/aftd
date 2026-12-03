import AFTD.Prelude

/-!
# cut_vertex_smallest_root_target_obstruction_arithmetic

Topic: graphs   Node: 1e33e97151b7

Provenance: helper lemma. A test of the minimum-root target rule toward arXiv:2612.00029, Conjecture 1.

For every integer t, the two weighted core expressions for the branch-to-smallest-target difference differ by minus eleven.
-/

theorem cut_vertex_smallest_root_target_obstruction_arithmetic (t : ℤ) :
    (6+8*t)+16*(10+9*t) - (1+8*((12+10*t)+(10+9*t))) = -11 := by
  ring
