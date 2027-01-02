import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedGateReplyForcesAllVacancies
import AFTD.Kb.Tcs.LongHoleUnblockedShiftForcesShortcutOrFirstGap
import AFTD.Kb.Tcs.LongHoleUnblockedGrowthWithoutMinimality
import AFTD.Kb.Tcs.LongHoleUnblockedMinimumBranchForcesAllSpokes
import AFTD.Kb.Tcs.LongHoleUnblockedNewGateSpokes
import AFTD.Kb.Tcs.LongHoleUnblockedOpeningForcesFrontGain
import AFTD.Kb.Tcs.LongHoleUnblockedCoreFrontBoundary
import AFTD.Kb.Tcs.LongHoleUnblockedNewGateExcludesFullLosses
import AFTD.Kb.Tcs.LongHoleUnblockedCommonCapCenters
import AFTD.Kb.Tcs.LongHoleUnblockedCoreGrowth
import AFTD.Kb.Tcs.LongHoleCopFailureForcesFanOrAsteroidalCaps
import AFTD.Kb.Tcs.LongHoleFullRegionOffOpenPath
import AFTD.Kb.Tcs.LongHoleUnblockedOpeningGainsGate
import AFTD.Kb.Tcs.LongHoleUnblockedCoreClosedUnderMisses
import AFTD.Kb.Tcs.LongHoleUnblockedFirstGapDegree
import AFTD.Kb.Tcs.LongHoleUnblockedOpeningForcesExit
import AFTD.Kb.Tcs.LongHoleUnblockedFullRegionForcesFrontMiss
import AFTD.Kb.Tcs.LongHoleUnblockedForcesTouchingShortcut
import AFTD.Kb.Tcs.LongHoleUnblockedFullRegionHasEndpoint
import AFTD.Kb.Tcs.LongHoleCopFailureForcesThreeCapsOffShortPaths
import AFTD.Kb.Tcs.LongHoleCopFailureForcesFanPanOrPrism
import AFTD.Kb.Tcs.LongHoleUnblockedMinimumEndpointAttack
import AFTD.Kb.Tcs.LongHoleUnblockedGrowthForcesExit
import AFTD.Kb.Tcs.LongHoleUnblockedStockPersists
import AFTD.Kb.Tcs.LongHoleFullRegionUncoveredExit
import AFTD.Kb.Tcs.LongHoleGateMissForcesCommonContacts
import AFTD.Kb.Tcs.LongHoleUnblockedShiftAlignment
import AFTD.Kb.Tcs.LongHoleUnblockedEndpointGuardsShift
import AFTD.Kb.Tcs.LongHoleUnblockedMinimumMatchedVacancies
import AFTD.Kb.Tcs.LongHoleUnblockedShiftedLineGuardsNeighborhood
import AFTD.Kb.Tcs.LongHoleUnblockedGateMissForcesChargedPrism
import AFTD.Kb.Tcs.LongHoleUnblockedRealizesAllVacancies
import AFTD.Kb.Tcs.LongHoleUnblockedGateMissForcesPanOrPrism
import AFTD.Kb.Tcs.LongHoleUnblockedMinimumGate
import AFTD.Kb.Tcs.LongHoleUnblockedEveryGapCharged
import AFTD.Kb.Tcs.LongHoleUnblockedConsecutiveSubstitutions
import AFTD.Kb.Tcs.LongHoleUnblockedCrossingCapsTouch
import AFTD.Kb.Tcs.LongHoleCopFailureForcesPans
import AFTD.Kb.Tcs.LongHoleUnblockedCycleReplacement
import AFTD.Kb.Tcs.LongHoleUnblockedFailureForcesAsteroidalCaps
import AFTD.Kb.Tcs.LongHoleUnblockedLossForcesOppositeBranches
import AFTD.Kb.Tcs.LongHoleCopFailureForcesHighDegreeAsteroidalTriple
import AFTD.Kb.Tcs.LongHoleCopFailureForcesThreeLosingComponents
import AFTD.Kb.Tcs.LongHoleCopFailureForcesPrivateSquarePairs
import AFTD.Kb.Tcs.LongHoleCopLossForcesHighDegreeInSameComponent
import AFTD.Kb.Tcs.LongHoleCopFailureForcesHighDegreeOnHoleOrCap
import AFTD.Kb.Tcs.LongHoleCopFailureForcesOverlappingCycles
import AFTD.Kb.Tcs.LongHoleTwoConsecutiveLosses
import AFTD.Kb.Tcs.CopFailureOffShortestPath
import AFTD.Kb.Tcs.HasHoleOfLengthAtLeast
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeCopBoundOfHighDegreeTriangleVerticesComplementAcyclic

/-!
# long_hole_unblocked_gate_cycle_forces_opposed_exchanges

Topic: graphs   Node: 304ce45b033e

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite simple graph take c at least three. Assume no induced cycles longer than c+3, no pendant on a (c+3)-cycle and no stopped full line. Let q consist of the induced path P with sites 1 through c followed by e. A pair d,u closes d,P,e,u to an induced cycle. A vertex t outside the closed neighborhood of q sees u. Write A for the vertices seeing u and just site 1 on q. A reply y to z in A means that y in A defeats cops on z and sites 2 through c. A witness at site i against z sees only site i on the line z,P and defeats the cops occupying this line except i. Call a witness n at c against z supported if it misses u or t, and has a neighbor s clear of z,P defeating the cops on this line with one vacancy. This s must miss every member of A, agree with n on all contacts outside the closed neighborhood of P that see z, and see e exactly when n sees u. Suppose every z in A has a reply. For each i from 2 through c, one can find a reply y to z in A, a member a of A, and opposite witnesses m,n at i against a,z respectively. The vertex m sees z and misses y, while n sees y and misses z. At c both can be chosen supported. The reply pair may depend on i.
-/

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared
  LongHolePivot LongHoleExchange
set_option maxHeartbeats 1900000

theorem long_hole_unblocked_gate_cycle_forces_opposed_exchanges {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {q : ℕ → V}
    {H : Set V} {d u t : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (h : LongHoleCircuit.Rim G c H q d u)
    (st : t∈LongHoleRoom.safe G q c) (tu : G.Adj t u)
    (reply : ∀ z∈LongHolePivot.pool G q c u, ∃ y∈LongHolePivot.pool G q c u,
      LongHoleRoom.bad G (LongHolePair.front z
        (fun i => LongHoleRoom.back q c (i+1))) y c c) :
    ∀ i, 2 ≤ i → i≤c →
      ∃ z∈LongHolePivot.pool G q c u, ∃ y∈LongHolePivot.pool G q c u,
        LongHoleRoom.bad G (LongHolePair.front z
          (fun j => LongHoleRoom.back q c (j+1))) y c c ∧
        ∃ a∈LongHolePivot.pool G q c u, ∃ m n,
          G.Adj z m ∧ ¬G.Adj y m ∧ G.Adj y n ∧ ¬G.Adj z n ∧
          LongHoleExchange.Hit G q c a i m ∧ LongHoleExchange.Hit G q c z i n ∧
          (i=c → LongHoleExchange.Rear G q c u t a m ∧ LongHoleExchange.Rear G q c u t z n) := by
  classical
  intro i lo hi
  let A := pool G q c u
  let B (v : V) := {m | G.Adj v m ∧ ∃ a∈A, LongHoleExchange.Hit G q c a i m ∧
    (i=c → LongHoleExchange.Rear G q c u t a m)}
  let D := Finset.univ.filter (· ∈ A)
  have nd : D.Nonempty := ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.first,h.link⟩⟩
  obtain ⟨z,dz,top⟩ := Finset.exists_max_image D (fun k => (B k).ncard) nd
  have az : z∈A := (Finset.mem_filter.mp dz).2
  obtain ⟨y,ay,l⟩ := reply z az
  obtain ⟨n,yn,f,pinN⟩ :=
    long_hole_unblocked_gate_reply_forces_all_vacancies pc hh un np h st tu az ay l i lo hi
  have zn : ¬G.Adj z n := fun v => f.2.1 0 (by omega) (by omega) (.inr v.symm)
  have existsM : ∃ m∈B z, ¬G.Adj y m := by
    by_contra! all
    have sub : B z ⊆ B y := fun m hm => ⟨all m hm,hm.2⟩
    have eq := Set.eq_of_subset_of_ncard_le sub (top y
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ay⟩))
    have w : n∈B y := ⟨yn,z,az,f,pinN⟩
    rw [← eq] at w
    exact zn w.1
  obtain ⟨m,⟨zm,a,aa,g,pinM⟩,ym⟩ := existsM
  exact ⟨z,az,y,ay,l,a,aa,m,n,zm,ym,yn,zn,g,f,fun eq => ⟨pinM eq,pinN eq⟩⟩
