import AFTD.Prelude
import AFTD.Kb.Tcs.Op2378PetersenGraph
import AFTD.Kb.Tcs.Op2378PetersenEvenFactorTwoOdd
import AFTD.Kb.Tcs.Op2378PetersenWeakOddnessLower
import AFTD.Kb.Tcs.Op2378NatSInfEqOfMemOfLe
import AFTD.Kb.Tcs.SimpleGraphWeakOddness
import AFTD.Kb.Tcs.IsEvenFactor

/-!
# op_2378_petersen_weak_oddness_eq

Topic: graphs   Node: cfea94abb77e

Provenance: helper lemma. step towards op_2378_partial_r_two

The weak oddness of the witness graph equals 2.
-/

/-- The weak oddness of the Petersen witness graph is 2. -/
theorem op_2378_petersen_weak_oddness_eq : simple_graph_weak_oddness op_2378_petersen_graph = 2 := by
  obtain ⟨H, hH, h2⟩ := op_2378_petersen_even_factor_two_odd
  apply op_2378_nat_sInf_eq_of_mem_of_le
  · exact ⟨H, hH, h2⟩
  · rintro n ⟨H', hH', rfl⟩
    exact op_2378_petersen_weak_oddness_lower H' hH'
