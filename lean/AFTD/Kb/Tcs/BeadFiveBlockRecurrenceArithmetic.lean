import AFTD.Prelude
import AFTD.Kb.Tcs.BeadCountExpression

/-!
# bead_five_block_recurrence_arithmetic

Topic: graphs   Node: c8d374bd1bd3

Provenance: helper lemma. Five-block path count toward arXiv:2612.00029, Conjecture 1.

The five-block gluing recurrence reduces to the one-bead count expression.
-/

theorem bead_five_block_recurrence_arithmetic (x y z l r q k da db : ℤ) :
    ((2*x+1-da) + l*(l+3)/2 + l*x) +
      (k*(k-1)+1) - 1 + (x+l)*z +
      r*(r+3)/2 + r*(z+(x+l)*q) +
      (2*y+1-db) - 1 + (r+z+(x+l)*q)*y =
    bead_count_expression x y z l r q k da db := by
  unfold bead_count_expression
  have hl : l*(l+3)/2 = 2*l+l*(l-1)/2 := by
    have hh : l*(l+3)=l*(l-1)+4*l := by ring
    rw [hh]
    omega
  have hr : r*(r+3)/2 = 2*r+r*(r-1)/2 := by
    have hh : r*(r+3)=r*(r-1)+4*r := by ring
    rw [hh]
    omega
  rw [hl,hr]
  ring
