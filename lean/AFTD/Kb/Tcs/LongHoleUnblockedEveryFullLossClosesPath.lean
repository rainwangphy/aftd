import AFTD.Prelude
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
# long_hole_unblocked_every_full_loss_closes_path

Topic: graphs   Node: 2ee07a5bd51b

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite simple graph take c at least three. Suppose there are no induced cycles longer than c+3, no vertex with exactly one neighbor on an induced (c+3)-cycle, and no stopped full line. Let S be a minimum full losing region off an induced path P on c sites with a full loss at r in S. Suppose S is connected and a gate at the first site of P touches S. Then some d,e close d,P,e,r to an induced (c+3)-cycle in that order.
-/

namespace LongHoleActual
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p : ℕ → V} {S T : Set V} {x y a b r : V}
set_option maxHeartbeats 1700000

theorem barrier (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3))
    (bs : base G c S) (rm : Room G p S (c-1)) (hr : r∈T) (k : bad G p r c c)
    (sub : T ⊆ S) (ct : (G.induce T).Connected)
    (first : ∀ z∈T, ∀ a, gate G p (c-1) a → ¬G.Adj a z)
    (hx : x∈T) (hy : y∈S) (xy : G.Adj x y)
    (ga : gate G p (c-1) a) (ay : G.Adj a y) :
    ∃ b, gate G (LongHoleRoom.back p (c-1)) (c-1) b ∧ G.Adj b x := by
  have off : T ⊆ safe G (front a p) c :=
    fun z hz => safeAdd pc rm (sub hz) ga (fun w => first z hz a ga w.symm)
  have l : bad G (front a p) r c 0 := by
    have eq : LongHoleRoom.roster c 0 (front a p) = LongHoleRoom.roster c c p := by
      funext i
      unfold LongHoleRoom.roster pos
      rw [if_neg (by omega),if_pos i.isLt]
      rfl
    rwa [bad,eq]
  obtain ⟨U,ur,br⟩ := getBranch pc rm ga hy ay (sub hr) (off hr) (Nat.zero_le c) l
  have xu := LongHoleSquare.sealSubset br.room.closed off ct hr ur hx
  obtain ⟨b,v,g,vu,bv⟩ := LongHoleFork.opposite pc bs br
  have out : y∉U := fun m => br.room.outside m 0 (by omega) (.inr ay.symm)
  have by' := (LongHoleFork.wall pc hh br g vu bv xu hy xy.symm out).2
  have f : Rim G c (sites (front a p) y b c) (front a p) y b :=
    ⟨br.room.path,internal pc rm hy ay.symm,g.1,g.2,by'.symm,fun _ => Iff.rfl⟩
  exact ⟨b,g.gateBack pc,(LongHolePlain.fill pc np f (off hx) xy.symm).symm⟩

end LongHoleActual

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared
set_option maxHeartbeats 2100000

theorem long_hole_unblocked_every_full_loss_closes_path {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {p : ℕ → V}
    {S : Set V} {r a u : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : LongHoleFork.base G c S) (cs : (G.induce S).Connected)
    (rm : LongHoleRoom.Room G p S (c-1)) (hr : r∈S) (k : LongHoleRoom.bad G p r c c)
    (ga : LongHoleRoom.gate G p (c-1) a) (hu : u∈S) (au : G.Adj a u) :
    ∃ d e, LongHoleCircuit.Rim G c (LongHoleRigid.sites (LongHolePair.front d p) r e c)
      (LongHolePair.front d p) r e := by
  let A := {x | x∈S ∧ (∀ d, gate G p (c-1) d → ¬G.Adj d x) ∧
    (∀ b, gate G (LongHoleRoom.back p (c-1)) (c-1) b → ¬G.Adj b x)}
  by_contra no
  have ra : r∈A := by
    refine ⟨hr,?_,?_⟩
    · intro d gd dr
      obtain ⟨e,h⟩ := LongHoleFront.cycle pc hh un bs rm hr k gd dr
      exact no ⟨d,e,h⟩
    intro b gb br
    obtain ⟨d,h⟩ := LongHoleFront.cycle pc hh un bs (reverseRoom rm) hr (LongHoleSquare.turn k) gb br
    exact no ⟨d,b,LongHoleSide.turn pc rm hr h⟩
  obtain ⟨T,rt,sub,cl,ct⟩ := HolePacking.region ra G
  have ts : T ⊆ S := fun _ h => (sub h).1
  have closed : HolePacking.sealed G S T := by
    intro x hx y hy xy
    apply cl _ hx _ _ xy
    refine ⟨hy,?_,?_⟩
    · intro d gd dy
      obtain ⟨b,gb,bx⟩ := LongHoleActual.barrier pc hh np bs rm rt k ts ct
        (fun _ h => (sub h).2.1) hx hy xy gd dy
      exact (sub hx).2.2 b gb bx
    intro b gb by'
    obtain ⟨d,gd,dx⟩ := LongHoleActual.barrier pc hh np bs (reverseRoom rm) rt (LongHoleSquare.turn k)
      ts ct (fun _ h => (sub h).2.2) hx hy xy gb by'
    exact (sub hx).2.1 d (LongHoleTight.backGate pc gd) dx
  exact (sub (LongHoleSquare.sealSubset closed Set.Subset.rfl cs hr rt hu)).2.1 a ga au
