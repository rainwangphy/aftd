import AFTD.Prelude
import AFTD.Kb.Tcs.Op1058SunConnected
import AFTD.Kb.Tcs.Op1058SplitConnected
import AFTD.Kb.Tcs.Op1058CounterexampleProduct
import AFTD.Kb.Tcs.Op1058SunLargeBad
import AFTD.Kb.Tcs.Op1058BinarySplitBad
import AFTD.Kb.Tcs.SimpleGraphPowerOne
import AFTD.Kb.Tcs.Op1058Sun
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.SimpleGraphHasWellCoveredPowers
import AFTD.Kb.Tcs.Op1058Split

/-!
# not_op_1058_cartesian_product_factor_has_wcp

Topic: graphs   Node: a1af117f8195

Provenance: original. Related work: arXiv:2611.03956 Question 1.1. Theorems 2.10 and 2.11 provide the three-sun construction and the complete graph lift. The split factor and simultaneous failures answer the question negatively.

There exist two finite connected simple graphs G and H such that every positive power of their Cartesian product is well-covered, but neither G nor H has all its positive powers well-covered.
-/

theorem not_op_1058_cartesian_product_factor_has_wcp :
    ∃ (V W : Type) (_instV : Fintype V) (_instW : Fintype W)
      (G : SimpleGraph V) (H : SimpleGraph W),
      G.Connected ∧ H.Connected ∧ simple_graph_has_well_covered_powers (G □ H) ∧
      ¬ simple_graph_has_well_covered_powers G ∧ ¬ simple_graph_has_well_covered_powers H := by
  refine ⟨_, _, inferInstance, inferInstance,
    op1058_sun □ (⊤ : SimpleGraph (Fin 65536)), (⊤ : SimpleGraph (Fin 2)) □ op1058_split,
    op1058_sun_connected.boxProd SimpleGraph.connected_top,
    SimpleGraph.connected_top.boxProd op1058_split_connected,
    op1058_counterexample_product, fun h => op1058_sun_large_bad (h 2 (by decide)), ?_⟩
  intro h
  apply op1058_binary_split_bad
  rw [← simple_graph_power_one ((⊤ : SimpleGraph (Fin 2)) □ op1058_split)]
  exact h 1 le_rfl
