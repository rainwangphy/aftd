import AFTD.Prelude
import AFTD.Kb.LogicFoundations.CslibLogicPLInstInhabitedOfBot
import AFTD.Kb.Tcs.ClusterEditingDistance
import AFTD.Kb.Tcs.ClusterEditingCost

/-!
# exists_optimal_cluster_editing_setoid

Topic: graphs   Node: a693007f4040

Provenance: helper lemma. arXiv:2612.12043 Section 1 and Section 3

For every finite simple graph G on a vertex type V, there exists a vertex partition P (represented as an equivalence relation Setoid V) whose cluster editing cost equals the cluster editing distance tau(G).
-/

/-- Every finite simple graph admits an optimal vertex partition achieving the cluster editing distance. -/
theorem exists_optimal_cluster_editing_setoid {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ P : Setoid V, cluster_editing_cost G P = cluster_editing_distance G := Nat.sInf_mem (Set.range_nonempty _)
