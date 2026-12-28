import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaQualifiedEndpoint
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaStrictEndpointObstruction

/-!
# not_mixed_manna_endpoint_escape

Topic: fair_division   Node: bc8ab2d9b590

Provenance: original. Related work: OP-13, arXiv:1807.10684 (two-agent transfers). IN-3241, experiments 87199, 87204, 87208. Reuse the crossing of mixed_manna_opposite_violations at a third agent's utility floor. Filter failures by the other possible failure toward that same target before maximizing the source.

There is a counterexample to the following assertion. For three agents with additive real utilities of weakly common signs on each item, consider all complete assignments. Write U_i for own utility. For distinct agents i,j,k call a failure of EF1 i toward j at A qualified if every failure k toward j with U_i strictly above U_i(A) has U_k strictly below U_k(A). A peak is a qualified failure i toward j maximizing U_i among all qualified failures from i to either other agent. Given such a peak, form a region by requiring U_i strictly above U_i(A) and U_k strictly above the source utility in every failure k toward j with U_i strictly above U_i(A). An endpoint is an integrally Pareto-efficient allocation in this region maximizing U_j over the whole region and then U_k on ties. If each agent is the target of some qualified failure then for some distinct i,j,k and some peak i toward j, at least one of its endpoints has no failure k toward i.
-/

theorem not_mixed_manna_endpoint_escape :
    ¬ (∀ (m : ℕ) (v : Fin 3 → Fin m → ℝ), MannaCycle.same v → MannaSweep.escape v) := by
  obtain ⟨v,h,_,_,e⟩ := mixed_manna_strict_endpoint_obstruction
  exact fun g => e (g _ v h)
