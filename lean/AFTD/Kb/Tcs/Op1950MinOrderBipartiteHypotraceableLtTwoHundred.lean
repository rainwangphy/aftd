import AFTD.Prelude
import AFTD.Kb.Tcs.MinOrderBipartiteHypotraceable
import AFTD.Kb.Tcs.MinOrderBipartiteHypotraceableLeOfExists
import AFTD.Kb.Tcs.ExistsBipartiteHypotraceableOrder150

/-!
# op_1950_min_order_bipartite_hypotraceable_lt_two_hundred

Topic: graphs   Node: e704ddacfdca

Provenance: formalization of a published result. Source: arXiv:2611.23018, Section 3, Question 8

Open Problem OP-1950: the minimum order of a bipartite hypotraceable graph on at least 3 vertices is strictly less than 200.
-/

/-- Open Problem OP-1950: the minimum order of a bipartite hypotraceable graph is strictly less than 200. -/
theorem op_1950_min_order_bipartite_hypotraceable_lt_two_hundred :
    min_order_bipartite_hypotraceable < 200 := by
  have h := min_order_bipartite_hypotraceable_le_of_exists (n := 150) (by norm_num)
    exists_bipartite_hypotraceable_order_150
  omega
