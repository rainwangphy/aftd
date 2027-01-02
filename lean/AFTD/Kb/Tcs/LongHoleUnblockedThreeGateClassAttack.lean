import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedGateCycleForcesOpposedExchanges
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
import AFTD.Kb.Tcs.LongHoleCopBoundOfDegreeAndCommonNeighbors

/-!
# long_hole_unblocked_three_gate_class_attack

Topic: graphs   Node: 07a4fd19323e

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite simple graph set c equal to three. Suppose there are no induced cycles longer than c+3, no vertex with exactly one neighbor on an induced (c+3)-cycle and no stopped full line. Take an induced path q on c+1 sites. A pair d,u closes it to an induced cycle d,q,u, and a vertex t outside the closed neighborhood of q sees u. Let A consist of the vertices seeing u and just the first site on q. For some z in A, cops on z and all c-1 interior sites of q win against every robber starting in A.
-/

namespace LongHoleThird
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared
  LongHolePivot LongHoleExchange
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {q : ℕ → V} {H : Set V} {d x y u z t m s a v b : V}
set_option maxHeartbeats 2200000
def four (a b c d : V) := front a (front b (front c (fun _ => d)))
omit [Fintype V] [DecidableRel G.Adj] in
theorem revN (e : ¬near G a b) : ¬near G b a := fun f => e (flip f)
omit [Fintype V] [DecidableRel G.Adj] in
theorem line4 {c : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (ac : ¬near G a c) (ad : ¬near G a d) (bd : ¬near G b d) :
    Path G (four a b c d) 3 := by
  refine ⟨frontLine ab (frontLine bc (frontLine cd (fun _ => .inl rfl))),?_,?_⟩
  · intro i hi
    interval_cases i
    · exact ab
    · exact bc
    exact cd
  intro i j l hj
  have : i≤1 := by omega
  interval_cases i <;> interval_cases j <;> first | omega | exact ac | exact ad | exact bd

omit [Fintype V] [DecidableRel G.Adj] in
theorem forced (np : ¬LongHolePan.HasPan G 6)
    (h : Rim G 3 H q a b) (i : ℕ) (hi : i≤3) (xi : G.Adj x (q i))
    (xa : ¬near G x a) (rest : ∀ j, j≤3 → j≠i → ¬near G x (q j)) : G.Adj x b := by
  obtain ⟨v,hv,ne,e⟩ := LongHolePlain.second (by omega) np h (q i)
    ((h.sites _).mpr (.inr (.inr ⟨i,hi,rfl⟩))) xi
  rcases (h.sites _).mp hv with rfl|rfl|⟨j,hj,rfl⟩
  · exact (xa (.inr e)).elim
  · exact e
  exact (rest j hj (fun eq => ne (by rw [eq])) (.inr e)).elim

omit [DecidableRel G.Adj] in
theorem forceLast (hh : ¬HasHoleOfLengthAtLeast G 7)
    (np : ¬LongHolePan.HasPan G 6) (h : Rim G 3 H q d u)
    (st : t∈safe G q 3) (tu : G.Adj t u) (az : z∈pool G q 3 u) (ay : y∈pool G q 3 u)
    (yz : ¬near G y z) (zm : G.Adj z m) (ym : ¬near G y m)
    (mc : G.Adj m (q 2)) (m1 : ¬near G m (q 0)) (m2 : ¬near G m (q 1))
    (ms : G.Adj m s) (ss : s∈safe G q 2) (sz : ¬near G s z) (sy : ¬near G s y)
    (sa : ¬near G s a) (az' : G.Adj a z) (ay' : G.Adj a y)
    (ma : ¬near G m a) (ap : a∈safe G q 2)
    (vy : G.Adj v y) (vm : ¬near G v m) (vz : ¬near G v z) (v1 : ¬near G v (q 0)) :
    G.Adj v (q 2) := by
  have z2 := az.1.2 1 (by omega) (by omega)
  have z3 := az.1.2 2 (by omega) (by omega)
  have y2 := ay.1.2 1 (by omega) (by omega)
  have y3 := ay.1.2 2 (by omega) (by omega)
  by_contra no
  have v3 : ¬near G v (q 2) := fun e => no (e.resolve_left
    (fun eq => y3 (.inr (eq ▸ vy.symm))))
  have v2 : G.Adj v (q 1) := by
    by_contra neg
    apply vz
    refine .inr (LongHoleExchange.contact (by omega) hh np h st tu az ay ?_ vy)
    intro i hi
    change i ≤ 2 at hi
    interval_cases i
    · exact v1
    · exact fun e => neg (e.resolve_left (fun eq => y2 (.inr (eq ▸ vy.symm))))
    exact v3
  let L := four z m (q 2) (q 1)
  have path : Path G L 3 := line4 zm mc (h.path.edge 1 (by omega)).symm z3 z2 m2
  have ga : gate G L 3 a := by
    refine ⟨az',?_⟩
    intro i lo hi
    interval_cases i
    · exact revN ma
    · exact ap 2 (by omega)
    exact ap 1 (by omega)
  have clear : y∈safe G L 3 := by
    intro i hi
    interval_cases i
    · exact yz
    · exact ym
    · exact y3
    exact y2
  have miss (i) (hi : i<3) : ¬near G v (L i) := by
    interval_cases i
    · exact vz
    · exact vm
    exact v3
  have av := LongHoleCross.through (by omega) hh path clear ga ay' vy v2 miss
  have rim : Rim G 3 (sites L a v 3) L a v :=
    ⟨path,ga,v2,miss,av,fun _ => Iff.rfl⟩
  have sv : G.Adj s v := by
    refine forced np rim 1 (by omega) ms.symm sa ?_
    intro j hi ne
    interval_cases j
    · exact sz
    · omega
    · exact ss 2 (by omega)
    exact ss 1 (by omega)
  let B := four m z (q 0) y
  have pathB : Path G B 3 := line4 zm.symm az.1.1 ay.1.1.symm m1 (revN ym) (revN yz)
  have rimB : Rim G 3 (sites B s v 3) B s v := by
    refine ⟨pathB,⟨ms.symm,?_⟩,vy,?_,sv,fun _ => Iff.rfl⟩
    · intro i lo hi
      interval_cases i
      · exact sz
      · exact ss 0 (by omega)
      exact sy
    intro i hi
    interval_cases i
    · exact vm
    · exact vz
    exact v1
  apply no
  apply SimpleGraph.Adj.symm
  refine forced np rimB 0 (by omega) mc.symm (revN (ss 2 (by omega))) ?_
  intro i hi ne
  interval_cases i
  · omega
  · exact revN z3
  · exact revN (h.path.far 0 2 (by omega) (by omega))
  exact revN y3

end LongHoleThird
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared
  LongHolePivot LongHoleExchange LongHoleThird
set_option maxHeartbeats 2500000

theorem long_hole_unblocked_three_gate_class_attack {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ → V}
    {H : Set V} {d u t : V}
    (hh : ¬HasHoleOfLengthAtLeast G 7)
    (un : ¬LongHoleFork.stopped G 3) (np : ¬LongHolePan.HasPan G 6)
    (h : LongHoleCircuit.Rim G 3 H q d u)
    (st : t∈LongHoleRoom.safe G q 3) (tu : G.Adj t u) :
    ∃ z∈LongHolePivot.pool G q 3 u, ∀ y∈LongHolePivot.pool G q 3 u,
      ¬LongHoleRoom.bad G (LongHolePair.front z
        (fun i => LongHoleRoom.back q 3 (i+1))) y 3 3 := by
  by_contra! all
  obtain ⟨z,az,y,ay,l,b,ab,m,n,zm,ym,_,_,_,_,re⟩ :=
    long_hole_unblocked_gate_cycle_forces_opposed_exchanges le_rfl hh un np h st tu all 3
      (by omega) le_rfl
  obtain ⟨hit,om,s,j,ms,ss,_,_,avoid,transfer,_⟩ := (re rfl).1
  have yz : ¬near G y z := fun e =>
    l (Op606Rotation.covered_win ⟨⟨0,by decide⟩,flip e⟩)
  have mc : G.Adj m (q 2) := hit.1
  have m1 : ¬near G m (q 0) := hit.2.1 1 (by omega) (by omega)
  have m2 : ¬near G m (q 1) := hit.2.1 2 (by omega) (by omega)
  have ym' : ¬near G y m := fun e => ym (e.resolve_left
    (fun eq => m1 (.inr (eq ▸ ay.1.1))))
  have sp : s∈safe G q 2 := fun i hi => ss (i+1) (by omega)
  have sz (k) (ak : k∈pool G q 3 u) : ¬near G s k := fun e =>
    avoid k ak (e.resolve_left (fun eq => sp 0 (by omega) (.inr (eq.symm ▸ ak.1.1))))
  have both : ∃ a, G.Adj a z ∧ G.Adj a y ∧ a∈safe G q 2 ∧ ¬G.Adj m a := by
    rcases om with nu|nt
    · exact ⟨u,az.2.symm,ay.2.symm,fun i hi => h.miss i (by omega),nu⟩
    have sees (k) (ak : k∈pool G q 3 u) := LongHolePlain.fill le_rfl np
      (LongHolePivot.hole h ak).reverse (fun i _ => st (3-i) (by omega)) tu.symm
    exact ⟨t,sees z az,sees y ay,fun i hi => st i (by omega),nt⟩
  obtain ⟨a,az',ay',ap,ma⟩ := both
  have ma' : ¬near G m a := fun e => ma
    (e.resolve_left (fun eq => ap 2 (by omega) (.inr (eq ▸ mc))))
  have sa : ¬near G s a := fun e => ma ((transfer a ap (LongHoleExchange.contact le_rfl hh np h st tu ab az ap az')).mpr
    (e.resolve_left (fun eq => sz z az (.inr (eq.symm ▸ az')))))
  let p := front m (front z q)
  have path : Path G p 2 := by
    refine ⟨frontLine zm.symm (frontLine az.1.1 h.path.walk),?_,?_⟩
    · intro i hi
      interval_cases i
      · exact zm.symm
      exact az.1.1
    intro i j lo hi
    rw [show i=0 by omega,show j=2 by omega]
    exact m1
  have c1 := revN (h.path.far 0 2 (by omega) (by omega))
  have cz := revN (az.1.2 2 (by omega) (by omega))
  have gate3 : gate G p 2 (q 2) := by
    refine ⟨mc.symm,?_⟩
    intro i lo hi
    interval_cases i
    · exact cz
    exact c1
  have see (v) (vy : G.Adj v y) (off : v∈safe G p 2) : G.Adj v (q 2) :=
    forceLast hh np h st tu az ay yz zm ym' mc m1 m2 ms sp (sz z az) (sz y ay) sa
      az' ay' ma' ap vy (off 0 (by omega)) (off 1 (by omega)) (off 2 (by omega))
  let σ := Equiv.swap (0 : Fin 3) 1
  let D := LongHoleRoom.roster 3 3 p
  let B (i) := D (σ i)
  let C := LongHoleRoom.roster 3 3 (front z (fun i => LongHoleRoom.back q 3 (i+1)))
  have b2 : B 2=q 0 := by
    change D (σ 2)=_
    rw [show σ 2=2 by simp [σ,Equiv.swap_apply_def]]
    rfl
  have mv (i : Fin 3) : near G (C i) (B i) := by
    fin_cases i
    · change near G z (B 0)
      change near G z (D (σ 0))
      rw [show σ 0=1 by simp [σ]]
      exact .inl rfl
    · change near G (q 2) (D (σ 1))
      rw [show σ 1=0 by simp [σ]]
      exact .inr mc.symm
    change near G (q 1) (B 2)
    rw [b2]
    exact .inr (h.path.edge 0 (by omega)).symm
  have danger : G.Adj (B 2) y := by rw [b2]; exact ay.1.1.symm
  obtain ⟨v,vy,k,clear⟩ := LongHoleHistory.reply l mv ⟨2,danger⟩
  have lv : bad G p v 3 3 := fun win => k (Op606Triangle.reindex σ win)
  have off : v∈safe G p 2 := by
    intro i hi
    have w := clear (σ.symm ⟨i,by omega⟩)
    simpa only [B,D,Equiv.apply_symm_apply,LongHoleRoom.roster,pos,if_pos (show i<3 by omega)] using w
  have vc := see v vy off
  obtain ⟨w,j,e,sw,_,_⟩ := LongHoleFork.fromFull le_rfl un path gate3 off lv
  have vw := (e.resolve_left (fun eq => sw 0 (by omega) (.inr (eq.symm ▸ vc)))).symm
  let L := front (q 2) p
  have rim : Rim G 3 (sites L v y 3) L v y := by
    refine ⟨pushPath le_rfl path gate3,⟨vc,?_⟩,ay.1.1,?_,vy,fun _ => Iff.rfl⟩
    · rintro (_|i) lo hi
      · omega
      exact off i (by omega)
    intro i hi
    interval_cases i
    · exact ay.1.2 2 (by omega) (by omega)
    · exact ym'
    exact yz
  have wy := LongHolePlain.fill le_rfl np rim sw vw
  exact sw 0 (by omega) (.inr (see w wy (dropSafe le_rfl sw)))
