import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaComplaintPath
import AFTD.Kb.GameTheoryEconomics.MixedMannaQualifiedEndpoint
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfMinimax
import AFTD.Kb.GameTheoryEconomics.MixedMannaMinimaxFrontier
import AFTD.Kb.GameTheoryEconomics.MixedMannaPrescribedAgentMinimax
import AFTD.Kb.GameTheoryEconomics.MixedMannaLastPairedBarrier
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstStepTop
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceThreePairs

/-!
# mixed_manna_prescribed_pair

Topic: fair_division   Node: 1ac1173848f3

Provenance: helper lemma. IN-3314. Step toward ef1_po_mixed_manna_three_agents, OP-13, arXiv:1807.10684. Reuse the opposite-failure crossing and the minimax frontier from mixed_manna_opposite_violations and mixed_manna_minimax_frontier.

For every finite set of m items and every three real additive valuations of the items, with arbitrary signs, write V(A,i,j) for i's value of j's bundle in an assignment A and U(A,i) for V(A,i,i). A failure from i to j means strict envy even allowing deletion of at most one item in total from the two bundles. For every two distinct agents i and j, there is a complete Pareto efficient assignment A and an assignment D whose three bundles all have value at most U(A,i) to i. Either every EF1 failure in A is from i to j, or every EF1 failure in A is from j to i.
-/

theorem mixed_manna_prescribed_pair (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (i j : Fin 3) (ij : i ≠ j) :
    ∃ A : Fin m → Fin 3, MixedManna.efficient v A ∧
      (∃ D, ∀ l, MixedManna.value v D i l ≤ MixedManna.value v A i i) ∧
      ((∀ x y, MannaSplit.fails v A x y → x=i ∧ y=j) ∨
       (∀ x y, MannaSplit.fails v A x y → x=j ∧ y=i)) := by
  obtain ⟨a,b,A,B,ia,ab,bi,p,q,⟨D,d⟩,f,g,r⟩ := mixed_manna_complaint_path m v i
  rcases MannaGuards.cover i a b j ia ab bi with h|h|h
  · exact (ij h.symm).elim
  · subst j
    exact ⟨A,p,⟨D,d⟩,Or.inl f⟩
  · subst j
    refine ⟨B,q,⟨D,fun l => (d l).trans ?_⟩,Or.inr g⟩
    rcases r with r|⟨u,_⟩
    · exact le_of_eq (by rw [r])
    · exact u.le
