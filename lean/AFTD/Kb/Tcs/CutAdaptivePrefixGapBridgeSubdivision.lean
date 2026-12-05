import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cut_adaptive_prefix_gap_bridge_subdivision

Topic: graphs   Node: dc4edd04096a

Provenance: helper lemma. Adaptive branch compression for OP-2743, arXiv:2612.00029.

For two endpieces with effective sizes b at least two and v at least one, suppose H and K satisfy the terminal-prefix rooted-count bounds and J is at least v. Then the explicitly defined doubled weighted difference between the joined construction and the terminal prefix is nondecreasing with the separating bridge length t.
-/

namespace AdaptiveBridge1525

def twiceGap (b v c d H K J M N F t : ℤ) : ℤ :=
  let a := b+v-1
  let l := c+d+t
  -- The end-gadget constant cancels between consecutive bridge lengths.
  2*(M+N)+(t-1)*t+2*(t-1)*(H+K)+2*H*K -
    (l*(2+a*(a-1))+l*(l+1)) +
    (a-2)*(2*(F+J*(t-1+H))-(2+a*(a-1)+2*l))

end AdaptiveBridge1525

theorem cut_adaptive_prefix_gap_bridge_subdivision
    (b v c d H K J M N F t : ℤ) (hb : 2 ≤ b) (hv : 1 ≤ v)
    (hH : 2+b*(b-1)+2*c ≤ 2*H)
    (hK : 2+v*(v-1)+2*d ≤ 2*K) (hJ : v ≤ J) :
    AdaptiveBridge1525.twiceGap b v c d H K J M N F t ≤
    AdaptiveBridge1525.twiceGap b v c d H K J M N F (t+1) := by
  have hpos : 0 ≤ b+v-3 := by omega
  have hj := mul_nonneg hpos (sub_nonneg.mpr hJ)
  have hvv : 0 ≤ (v-1)*(v-2) := by
    by_cases h : v=1
    · simp [h]
    · exact mul_nonneg (by omega) (by omega)
  unfold AdaptiveBridge1525.twiceGap
  linarith only [hH,hK,hj,hvv]
