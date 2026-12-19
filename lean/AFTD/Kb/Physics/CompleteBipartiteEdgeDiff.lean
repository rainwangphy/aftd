import AFTD.Prelude
import AFTD.Kb.Physics.CompleteBipartiteIndex

/-!
# complete_bipartite_edge_diff

Topic: quantum_mechanics   Node: f47210d87151

Provenance: helper lemma. step towards op_2906_randomized_complete_bipartite_negativity_rare_failure_sqrt_law

For two index pairs x = (a,b), y = (c,d) and an edge e = (i,j) of K_{m,m}, the indicator (0 or 1) that exactly one of the two partial-transpose edge characters is -1 at e, i.e. the XOR of (a_i = 1 and d_j = 1) and (c_i = 1 and b_j = 1).
-/

/-- Indicator that the two partial-transpose edge characters disagree at edge e. -/
def complete_bipartite_edge_diff {m : ℕ} (x y : complete_bipartite_index m) (e : Fin m × Fin m) : ℕ := if (x.1 e.1 = 1 ∧ y.2 e.2 = 1) ↔ (y.1 e.1 = 1 ∧ x.2 e.2 = 1) then 0 else 1
