import AFTD.Prelude
import AFTD.Kb.Tcs.IsSnark
import AFTD.Kb.Tcs.Op2378NatSInfEqOfMemOfLe
import AFTD.Kb.Tcs.Op2378PetersenEdges
import AFTD.Kb.Tcs.Op2378PetersenGraph
import AFTD.Kb.Tcs.Op2378IsPerfectMatching
import AFTD.Kb.Tcs.Op2378PetersenGraphBasic
import AFTD.Kb.Tcs.Op2378PetersenBridgeless
import AFTD.Kb.Tcs.Op2378PetersenMatchings
import AFTD.Kb.Tcs.Op2378PetersenNotThreeEdgeColorable
import AFTD.Kb.Tcs.Op2378PetersenResistanceUpper
import AFTD.Kb.Tcs.Op2378PetersenSingleDeletionNotColorable
import AFTD.Kb.Tcs.Op2378PetersenResistanceLower
import AFTD.Kb.Tcs.Op2378PetersenEvenFactorTwoOdd
import AFTD.Kb.Tcs.Op2378PetersenWeakOddnessLower
import AFTD.Kb.Tcs.Op2378PetersenIsSnark
import AFTD.Kb.Tcs.Op2378PetersenResistanceEq
import AFTD.Kb.Tcs.Op2378PetersenWeakOddnessEq
import AFTD.Kb.Tcs.SimpleGraphWeakOddness
import AFTD.Kb.Tcs.SimpleGraphResistance

/-!
# op_2378_partial_r_two

Topic: graphs   Node: b82107558099

Provenance: formalization of a published result. Source: arXiv:2611.32276 after Theorem 1

There exists a snark G on a finite vertex type V such that the resistance of G is 2 and the weak oddness of G is 2.
-/

/-- For resistance r = 2, there exists a snark with resistance 2 and weak oddness 2. -/
theorem op_2378_partial_r_two :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      is_snark G ∧ simple_graph_resistance G = 2 ∧ simple_graph_weak_oddness G = 2 := ⟨Fin 10, inferInstance, op_2378_petersen_graph, op_2378_petersen_is_snark,
    op_2378_petersen_resistance_eq, op_2378_petersen_weak_oddness_eq⟩
