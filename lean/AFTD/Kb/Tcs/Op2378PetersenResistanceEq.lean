import AFTD.Prelude
import AFTD.Kb.Tcs.Op2378PetersenGraph
import AFTD.Kb.Tcs.Op2378PetersenResistanceUpper
import AFTD.Kb.Tcs.Op2378PetersenResistanceLower
import AFTD.Kb.Tcs.Op2378NatSInfEqOfMemOfLe
import AFTD.Kb.Tcs.SimpleGraphResistance

/-!
# op_2378_petersen_resistance_eq

Topic: graphs   Node: b3f6536ca700

Provenance: helper lemma. step towards op_2378_partial_r_two

The resistance of the witness graph equals 2.
-/

/-- The resistance of the Petersen witness graph is 2. -/
theorem op_2378_petersen_resistance_eq : simple_graph_resistance op_2378_petersen_graph = 2 := by
  obtain ⟨s, hs, hc, hcard⟩ := op_2378_petersen_resistance_upper
  apply op_2378_nat_sInf_eq_of_mem_of_le
  · exact ⟨s, hs, hc, hcard⟩
  · rintro n ⟨t, ht, htc, rfl⟩
    exact op_2378_petersen_resistance_lower t ht htc
