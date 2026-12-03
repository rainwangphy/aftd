import AFTD.Prelude
import AFTD.Kb.Tcs.BeadCountExpression

/-!
# bead_count_expression_bridge_sanity

Topic: graphs   Node: 8ea0108d4123

Provenance: helper lemma. Endpoint transfer for an antipodal cycle bead toward arXiv:2612.00029, Conjecture 1.

The size-two-bead expression with two size-two endpoint gadgets and no exterior length counts ten connected sets.
-/

theorem bead_count_expression_bridge_sanity :
    bead_count_expression 1 1 1 0 0 1 2 0 0 = 10 := by
  norm_num [bead_count_expression]
