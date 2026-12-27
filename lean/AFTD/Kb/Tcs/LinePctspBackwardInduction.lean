import AFTD.Prelude
import AFTD.Kb.Tcs.LinePcTspInstance

/-!
# line_pctsp_backward_induction

Topic: online_algorithms   Node: 9524cdc9ca07

Provenance: formalization of a published result. Source: arXiv:2612.40366 Section 5.2

The backward induction value function line_pctsp_backward_induction inst for the online PC-TSP MDP on the line, indexed by the number of steps remaining k : ℕ (from 0 up to inst.n) and current tour interval endpoints L and R, defined recursively by 0 at k = 0, and at k + 1 for k < inst.n by the expected value under inst.pmf ⟨inst.n - 1 - k, _⟩ of min between rejecting (paying penalty plus continuation) and accepting (paying 2 * (max R (loc v) - min L (loc v) - (R - L)) plus continuation), and 0 for k ≥ inst.n.
-/

/-- Backward induction value for the online PC-TSP MDP on the line with tour span [L, R]. -/
def line_pctsp_backward_induction (inst : LinePcTspInstance) : ℕ → ℝ → ℝ → ℝ
| 0, _, _ => 0
| k + 1, L, R =>
  if h : k < inst.n then
    letI := inst.fintypeV
    let item : Fin inst.n := ⟨inst.n - 1 - k, by omega⟩
    ∑ o : Option inst.V, inst.pmf item o * match o with
      | none => line_pctsp_backward_induction inst k L R
      | some v =>
        let rej := inst.w v + line_pctsp_backward_induction inst k L R
        let acc := 2 * (max R (inst.loc v) - min L (inst.loc v) - (R - L)) +
                   line_pctsp_backward_induction inst k (min L (inst.loc v)) (max R (inst.loc v))
        min rej acc
  else 0
