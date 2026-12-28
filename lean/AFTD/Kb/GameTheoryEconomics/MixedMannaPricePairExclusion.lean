import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaTwoPositiveAgents
import AFTD.Kb.GameTheoryEconomics.MixedMannaSupportedIsEfficient
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceSquare
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# mixed_manna_price_pair_exclusion

Topic: fair_division   Node: 3288ce1b0cb8

Provenance: original. Related work: OP-13, arXiv:1807.10684. Experiments 84438, 84439 and 84441. Test of simultaneous protection from both directions for a freely chosen pair.

Existentially quantify a three-agent real profile and four complete assignments on six items indexed by two Boolean bits, satisfying all of the following conditions together. For a profile of three real additive utility rows, use four complete assignments indexed by bits a,b. Item g goes to agent 0 if a=1 and otherwise to 2. A distinct c goes to agent 1 if b=1 and otherwise to 2. All other owners stay fixed. Each item goes to a maximizing agent at all four assignments and has weakly common signs across the three agents, all nonnegative or all nonpositive. Write i to j for strict envy by i toward j persisting after every single deletion from their two bundles. Require a failure 0 to 1 in 00, one toward 2 in 01, one from 2 in 10, and one of these three cases. In 11 there is a failure 1 to 0, or there are failures 1 to 2 in 11 and 2 to 0 in 10, or there are failures 2 to 0 in 11 and 1 to 2 in 01. The floors for agents 0, 1 and 2 are their own utilities at 00, 11 and 10 respectively. There exists such a profile with six items, g item 0 and c item 1, worth strictly positive and strictly negative values respectively to agent 2. A complete EF1 Pareto-efficient assignment meeting all floors exists. For each ordered pair of distinct agents i,j, some assignment meeting the floors has a failure i to j with utility zero for i. At every complete EF1 Pareto-efficient assignment even without floor constraints at most one agent has strictly positive utility.
-/

open MannaCount MixedManna

theorem mixed_manna_price_pair_exclusion :
    ∃ (w : Fin 3 → Fin 6 → ℝ) (A : MannaWindow.Corners 6),
      MannaCycle.same w ∧ MannaWindow.cell w 0 1 A ∧ 0 < w 2 0 ∧ w 2 1 < 0 ∧
      MannaWindow.pattern w A ∧ (∃ B, MixedManna.fair w B ∧ MixedManna.efficient w B ∧
        MixedManna.value w (A false false) 0 0 ≤ MixedManna.value w B 0 0 ∧
        MixedManna.value w (A true true) 1 1 ≤ MixedManna.value w B 1 1 ∧
        MixedManna.value w (A true false) 2 2 ≤ MixedManna.value w B 2 2) ∧
      (∀ i j : Fin 3, i ≠ j → ∃ X, MixedManna.value w (A false false) 0 0 ≤ MixedManna.value w X 0 0 ∧
        MixedManna.value w (A true true) 1 1 ≤ MixedManna.value w X 1 1 ∧
        MixedManna.value w (A true false) 2 2 ≤ MixedManna.value w X 2 2 ∧
        MannaSplit.fails w X i j ∧ MixedManna.value w X i i = 0) ∧
      ∀ X, MixedManna.fair w X → MixedManna.efficient w X →
        ∀ i j, i ≠ j → 0 < MixedManna.value w X i i → MixedManna.value w X j j ≤ 0 := by
  refine ⟨MannaCount.v,a,signs,square,prices.1,prices.2,arrows,
    ⟨e,?_,MannaMesh.weightsEff _ _ MannaCount.zero.1,?_⟩,attack,limited⟩
  · exact fun i j => Or.inl (MannaCount.zero.2.2 i j)
  simp only [castZ,Int.cast_le]
  decide +kernel
