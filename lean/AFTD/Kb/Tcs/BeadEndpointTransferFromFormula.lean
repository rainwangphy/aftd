import AFTD.Prelude
import AFTD.Kb.Tcs.BeadCountExpression
import AFTD.Kb.Tcs.CutVertexOneBeadEndpointTransferArithmetic
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# bead_endpoint_transfer_from_formula

Topic: graphs   Node: 82dfbf83f48e

Provenance: helper lemma. Endpoint transfer for an antipodal cycle bead toward arXiv:2612.00029, Conjecture 1.

Under integer triangular-number and side-order hypotheses, the proposed exact bead-count expression strictly decreases under endpoint transfer.
-/

theorem bead_endpoint_transfer_from_formula
    (a x y t T q l r da dap db : ℤ)
    (ha : 2 ≤ a) (hx : 2*x = a*(a-1))
    (ht : 1 ≤ t) (hT : 0 ≤ T) (hq : t ≤ q)
    (hl : 0 ≤ l) (hside : x+l ≤ y+r)
    (hda : 0 ≤ da ∧ da ≤ 1) (hdap : 0 ≤ dap ∧ dap ≤ 1)
    (htwo : a=2 → da=0) (hTri : 2*T = t*(t-1)) :
    bead_count_expression (x+a*t+T) y 1 l r 1 2 dap db <
    bead_count_expression x y (1+2*t+T) l r (1+q) (t+2) da db := by
  have hmain := cut_vertex_one_bead_endpoint_transfer_arithmetic a x t T q l (y+r) (dap-da)
      ha hx ht hT hq hl hside (by omega) (by intro hh; have := htwo hh; omega)
  have hid :
      bead_count_expression x y (1+2*t+T) l r (1+q) (t+2) da db -
      bead_count_expression (x+a*t+T) y 1 l r 1 2 dap db =
      2*T+4*t + (x+l+(y+r))*(T+2*t) + (x+l)*(y+r)*q
          - (l+3+(y+r))*(T+a*t) + (dap-da) := by
    dsimp [bead_count_expression]
    nlinarith only [hTri]
  omega
