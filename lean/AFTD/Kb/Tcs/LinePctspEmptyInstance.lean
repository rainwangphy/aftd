import AFTD.Prelude
import AFTD.Kb.Tcs.LinePcTspInstance

/-!
# line_pctsp_empty_instance

Topic: online_algorithms   Node: ece1f4861f74

Provenance: formalization of a published result. Source: arXiv:2612.40366 Section 2

The empty Prophet PC-TSP instance on the line metric with zero requests and an empty set of customer locations.
-/

/-- Sanity witness: the empty Prophet PC-TSP instance on the line with zero requests. -/
def line_pctsp_empty_instance : LinePcTspInstance where
  n := 0
  V := Empty
  fintypeV := inferInstance
  decEqV := inferInstance
  loc := Empty.elim
  w := Empty.elim
  w_nonneg := fun v => Empty.elim v
  pmf := fun i => i.elim0
  pmf_nonneg := fun i => i.elim0
  pmf_sum := fun i => i.elim0
