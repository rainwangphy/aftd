import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaQualifiedEndpoint
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# ef1_po_mixed_manna_three_of_qualified

Topic: fair_division   Node: 149013381d51

Provenance: helper lemma. OP-13, arXiv:1807.10684 (two-agent transfers). IN-3241, experiments 87199, 87204, 87208. Reuse the crossing of mixed_manna_opposite_violations at a third agent's utility floor. Filter failures by the other possible failure toward that same target before maximizing the source.

Fix any finite number m of items. Assume the following principle for that m. For three agents with additive real utilities of weakly common signs on each item, consider all complete assignments. Write U_i for own utility. For distinct agents i,j,k call a failure of EF1 i toward j at A qualified if every failure k toward j with U_i strictly above U_i(A) has U_k strictly below U_k(A). A peak is a qualified failure i toward j maximizing U_i among all qualified failures from i to either other agent. Given such a peak, form a region by requiring U_i strictly above U_i(A) and U_k strictly above the source utility in every failure k toward j with U_i strictly above U_i(A). An endpoint is an integrally Pareto-efficient allocation in this region maximizing U_j over the whole region and then U_k on ties. If each agent is the target of some qualified failure then for some distinct i,j,k and some peak i toward j, at least one of its endpoints has no failure k toward i. Then for any three signed additive real rows on m items, some complete allocation is EF1 and integrally Pareto efficient.
-/

theorem ef1_po_mixed_manna_three_of_qualified (m : ℕ)
    (step : ∀ v : Fin 3 → Fin m → ℝ, MannaCycle.same v → MannaSweep.escape v)
    (v : Fin 3 → Fin m → ℝ) :
    ∃ A, MixedManna.fair v A ∧ MixedManna.efficient v A := by
  let w := MannaUnify.clip v
  have hs : MannaCycle.same w := MannaUnify.clip_sign v
  suffices h : ∃ A, MixedManna.fair w A ∧ MixedManna.efficient w A by
    obtain ⟨A,h,p⟩ := h
    exact ⟨A,MannaUnify.lower v A h p⟩
  by_contra hn
  obtain ⟨i,j,k,A,B,ij,jk,ki,p,e,g⟩ := step w hs (MannaSweep.incoming hn)
  have z := ((mixed_manna_qualified_endpoint w hs i j k ij jk ki A p).2 B e).1
  apply hn
  refine ⟨B,?_,e.2.1⟩
  intro x y
  by_contra! bad
  obtain ⟨rfl,rfl⟩ := z x y bad
  exact g bad
