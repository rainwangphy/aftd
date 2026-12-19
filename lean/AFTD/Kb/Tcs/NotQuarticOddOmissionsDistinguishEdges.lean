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
import AFTD.Kb.Tcs.QuarticDoubleDeletionCycleParity
import AFTD.Kb.Tcs.QuarticSixCutOddTriples
import AFTD.Kb.Tcs.QuarticSixCutResidueOfOnto
import AFTD.Kb.Tcs.QuarticThirdMomentByOmissions
import AFTD.Kb.Tcs.QuarticSingleOmissionSlope
import AFTD.Kb.Tcs.QuarticBoundarySlopeReciprocity
import AFTD.Kb.Tcs.QuarticTwoPinOmissionTransfer
import AFTD.Kb.Tcs.QuarticOddDirectionsAfterThreeExclusions
import AFTD.Kb.Tcs.QuarticSeventeenSeparatedSlice
import AFTD.Kb.Tcs.QuarticOddOmissionCriterion

/-!
# not_quartic_odd_omissions_distinguish_edges

Topic: graphs   Node: 63d83393529c

Provenance: original. Related work: refutes `quartic_odd_omissions_distinguish_edges`

The statement `quartic_odd_omissions_distinguish_edges` is false: For a connected simple quartic graph on seventeen vertices the deleted-vertex two-tree count has residue two and exactly 84 of 206 Hamilton decompositions separate a specified pair. All binary second moments on that slice vanish. The odd omission criterion therefore rules out the universal test. This concerns OP-3798 only as a proposed sufficient test for pair flexibility.
-/

open Q3798Graph Q3798Fourier Q3798Fiber in
open scoped Classical in
theorem not_quartic_odd_omissions_distinguish_edges : ¬ (∀ {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4) (p : G.edgeSet)
    (hc : G.Connected) (n : 5≤Fintype.card I) (v : I)
    (m : Nat.card (unord (drop G v) SimpleGraph.IsTree)%4=2)
    (e f : G.edgeSet) (ne : e≠f),
    let s := bitAt G p e + bitAt G p f
    ∀ z : pinned G p, wt G p z=1 → ∃ j k : G.edgeSet,
      omitted G reg p hc z s (bitAt G p j) (bitAt G p k) ≠ 0
) := by
  intro h
  obtain ⟨G,d,c,r,m,_,p,e,f,ne,_,hz⟩ := quartic_seventeen_separated_slice
  letI : DecidableRel G.Adj := d
  have n : 5 ≤ Fintype.card (Fin 17) := by decide
  have t := (quartic_odd_omission_criterion G r p c n 0 m e f ne).mp
    (h G r p c n 0 m e f ne)
  obtain ⟨j,k,hjk⟩ := t 1
  exact hjk (hz j k)
