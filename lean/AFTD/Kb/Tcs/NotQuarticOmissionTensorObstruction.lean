import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticTurnOfBalancedIntersections
import AFTD.Kb.Tcs.QuarticPairFlexibilityOfThreeDeletions
import AFTD.Kb.Tcs.QuarticTriangleEdgePins
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.QuarticSelfDualLineCount
import AFTD.Kb.Tcs.QuarticThreeEdgeParity
import AFTD.Kb.Tcs.QuarticDeletedRootMass
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticTwoPinOmissionTransfer
import AFTD.Kb.Tcs.QuarticOmissionCrossingTransfer
import AFTD.Kb.Tcs.QuarticHalfCrossingIdentity
import AFTD.Kb.Tcs.QuarticDoubleDeletionCycleParity
import AFTD.Kb.Tcs.QuarticBoundarySlopeReciprocity
import AFTD.Kb.Tcs.QuarticSingleOmissionSlope
import AFTD.Kb.Tcs.QuarticThirdMomentByOmissions
import AFTD.Kb.Tcs.QuarticSeventeenSeparatedSlice
import AFTD.Kb.Tcs.QuarticOddOmissionCriterion

/-!
# not_quartic_omission_tensor_obstruction

Topic: graphs   Node: 59dd9c7225d7

Provenance: original. Related work: refutes `quartic_omission_tensor_obstruction`

The statement `quartic_omission_tensor_obstruction` is false: In the connected quartic graph of quartic_seventeen_separated_slice, the 84 separating decompositions have zero binary second moments. The edge difference s therefore has zero second moments against every edge. For b = 0 the omission sum equals s(z) times the second moment for every z and both test edges, contradicting the proposed inequality.
-/

open Q3798Graph Q3798Fourier Q3798Fiber in
open scoped Classical in
theorem not_quartic_omission_tensor_obstruction : ¬ (∀ {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4) (p : G.edgeSet)
    (hc : G.Connected) (n : 5≤Fintype.card I) (v : I)
    (m : Nat.card (unord (drop G v) SimpleGraph.IsTree)%4=2)
    (e f : G.edgeSet) (ne : e≠f) (b : F),
    let s := bitAt G p e + bitAt G p f
    (∀ j : G.edgeSet, second G p s (bitAt G p j)=0) →
    ∃ (z : pinned G p) (j k : G.edgeSet),
      omitted G reg p hc z s (bitAt G p j) (bitAt G p k) ≠
        (s z + b * wt G p z) * second G p (bitAt G p j) (bitAt G p k)
) := by
  intro h
  obtain ⟨G,d,c,r,m,_,p,e,f,ne,_,hz⟩ := quartic_seventeen_separated_slice
  letI : DecidableRel G.Adj := d
  have n : 5 ≤ Fintype.card (Fin 17) := by decide
  let s := bitAt G p e + bitAt G p f
  have ht (j k : G.edgeSet) : third G p s (bitAt G p j) (bitAt G p k) = 0 := by
    have a : Q3798Odd.slice G p s 1 j k = 0 := hz j k
    rw [Q3798Odd.formula, show (1:F)+1=0 by decide, zero_mul, add_zero] at a
    exact a
  have hs (j : G.edgeSet) : second G p s (bitAt G p j)=0 := by
    refine Eq.trans ?_ (ht j j)
    unfold second third
    refine Finset.sum_congr rfl fun x _ => ?_
    split
    · exact (by decide : ∀ a b:F, a*b=a*b*b) _ _
    rfl
  obtain ⟨z,j,k,bad⟩ := h G r p c n 0 m e f ne 0 hs
  have t := quartic_third_moment_by_omissions G r p c n s (bitAt G p j) (bitAt G p k) z
  rw [ht,hs,hs,mul_zero,mul_zero,mul_zero,add_zero,add_zero] at t
  apply bad
  rw [zero_mul,add_zero]
  exact (by decide : ∀ a b:F,0=a+b→b=a) _ _ t
