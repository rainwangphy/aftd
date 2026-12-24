import AFTD.Prelude

/-!
# condorcet_rank_layers_obstruction

Topic: social_choice   Node: d42ebcb72f7d

Provenance: helper lemma. OP-4157, IN-2670. Independent rank-gate analysis for condorcet_dimension_le_four. See state/campaigns/condorcet_four_tools/square.md. Background on opposition at https://hexagonmath.org/pdf/2611.00898v1 and https://arxiv.org/abs/2506.22133. Conditional association in directed percolation is discussed in https://arxiv.org/abs/math/0408176 (Theorems 1.2 and 3.1).

For the two real quadruples RankLayers.left and RankLayers.right produced by the three successive updates, the first coordinate of the left times the sum of their third coordinates is strictly larger than the sum of their first coordinates times the third coordinate of the left plus 0.00008.
-/

namespace RankLayers

abbrev Row := ℝ × ℝ × ℝ × ℝ

noncomputable def advance (p : Row) (k : ℕ) : Row :=
  let a := p.1 * 0.01^k
  let b := p.2.1 * 0.61^k
  let c := p.2.2.1 * 0.99^k
  let t := p.2.2.2
  let x := a+0.1*(b-a)+0.5*(c-b)+0.75*(t-c)
  (x,x+0.9*(b-a),c+0.75*(t-c),t)

noncomputable def path (p : Row) := advance (advance (advance p 2) 0) 1
noncomputable def left : Row := path (0.01,0.61,0.99,0.99)
noncomputable def right : Row := path (0,0,0,0.01)

end RankLayers

theorem condorcet_rank_layers_obstruction :
    RankLayers.left.1 * (RankLayers.left.2.2.1+RankLayers.right.2.2.1) >
      (RankLayers.left.1+RankLayers.right.1)*RankLayers.left.2.2.1 + 0.00008 := by
  norm_num [RankLayers.left, RankLayers.right, RankLayers.path, RankLayers.advance]
