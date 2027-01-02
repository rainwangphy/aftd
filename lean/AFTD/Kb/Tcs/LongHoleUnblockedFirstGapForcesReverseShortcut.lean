import AFTD.Prelude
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
# long_hole_unblocked_first_gap_forces_reverse_shortcut

Topic: graphs   Node: 67470f293c42

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite simple graph take c at least three. Suppose there are no induced cycles longer than c+3, no vertex with exactly one neighbor on an induced (c+3)-cycle, and no stopped full line. For an oriented path L with c+1 vertices, a last gate m and a vertex v, define escape(L,m,v) as follows. Write A for all first gates of L seeing m. Some vertex w seeing exactly the ends of L misses some z in A, and either w sees v and loses against cops on z and all interior sites of L, or w sees another member of A nonadjacent to z. Take q=g,P with P on c sites, and an induced cycle g,P,e,y. A vertex clear of q sees e. Suppose y loses against cops on a neighbor z of site one of P and sites 2 through c. Assume that every first gate of q missing e has no full P-loss in its closed neighborhood. Then escape(reverse(q),y,y) holds.
-/

namespace LongHoleReturn
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared LongHolePivot
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {q : ℕ → V} {H : Set V} {y z e t b w : V}
set_option maxHeartbeats 2000000

omit [Fintype V] [DecidableRel G.Adj] in
theorem reply (pc : 3≤c)
    (bz : gate G (LongHoleRoom.back q c) c b) (by' : G.Adj b y)
    (z1 : G.Adj z (q 1)) (l : bad G (front z (fun i => q (i+1))) y c 1) :
    ∃ w, G.Adj w y ∧ ¬near G w b ∧ tail G q c w ∧
      bad G (front b (fun i => LongHoleRoom.back (LongHoleRoom.back q c) c (i+1))) w c c ∧
      ∃ v, near G v w ∧ bad G q v c 0 := by
  let D (i : Fin c) := if i.val=c-1 then b else q (i.val+1)
  have last : D ⟨c-1,by omega⟩ = b := if_pos rfl
  have bc : G.Adj b (q c) := by simpa only [LongHoleRoom.back,Nat.sub_zero] using bz.1
  have mv (i : Fin c) :
      near G (LongHoleRoom.roster c 1 (front z (fun j => q (j+1))) i) (D i) := by
    rw [LongHoleRoom.roster,pos]
    by_cases a : i.val=0
    · simp only [D,a,if_pos (show 0<1 by omega),if_neg (show (0:ℕ)≠c-1 by omega)]
      exact .inr z1
    rw [if_neg (by omega)]
    change near G (q (i.val+1)) (D i)
    unfold D
    split
    · rw [show i.val+1=c by omega]
      exact .inr bc.symm
    exact .inl rfl
  obtain ⟨w,wy,ld,off⟩ := LongHoleHistory.reply l mv ⟨⟨c-1,by omega⟩,by rw [last];exact by'⟩
  have wb : ¬near G w b := by rw [← last];exact off _
  have sy : tail G q c w := by
    intro i lo hi
    have m := off ⟨i-1,by omega⟩
    simpa only [D,if_neg (by omega : i-1≠c-1),Nat.sub_add_cancel lo] using m
  have back (i : Fin c) : near G (D i) (LongHoleRoom.roster c 0 q i) := by
    rw [LongHoleRoom.roster,pos,if_neg (by omega)]
    unfold D
    split
    · rw [show i.val+1=c by omega]
      exact .inr bc
    exact .inl rfl
  obtain ⟨v,vw,lv⟩ : ∃ v, near G v w ∧ bad G q v c 0 := by
    by_contra! win
    apply ld
    exact .step _ _ _ (fun i => (back i).imp_left Eq.symm)
      (fun v e => Classical.byContradiction (win v (e.imp_right SimpleGraph.Adj.symm)))
  refine ⟨w,wy,wb,sy,?_,v,vw,lv⟩
  let f (i : Fin c) : Fin c := ⟨if i.val=0 then c-1 else i.val-1,by split <;> omega⟩
  have inj : Function.Injective f := by
    intro i j e
    have a := congrArg Fin.val e
    dsimp only [f] at a
    apply Fin.ext
    split_ifs at a <;> omega
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have eq : LongHoleRoom.roster c c
      (front b (fun i => LongHoleRoom.back (LongHoleRoom.back q c) c (i+1))) =
      fun i => D (σ i) := by
    funext i
    rw [LongHoleRoom.roster,pos,if_pos i.isLt]
    obtain ⟨_|i,hi⟩ := i
    · exact last.symm
    change q (c-(c-(i+1))) = D ⟨i,by omega⟩
    rw [Nat.sub_sub_self (show i+1≤c by omega)]
    exact (if_neg (show i≠c-1 by omega)).symm
  rw [bad,eq]
  intro win
  have h := Op606Triangle.reindex σ.symm win
  apply ld
  simpa only [Equiv.apply_symm_apply] using h

omit [DecidableRel G.Adj] in
theorem opposite (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3)) (h : Rim G c H q y e)
    (st : t∈safe G q c) (te : G.Adj t e)
    (ab : b∈pool G (LongHoleRoom.back q c) c y)
    (wy : G.Adj w y) (wb : ¬near G w b)
    (sp : ∀ i, 1 ≤ i → i≤c → ¬near G w (q i)) :
    G.Adj w (q 0) ∧ ¬G.Adj w e := by
  have s : w∈safe G (front b (LongHoleRoom.back q c)) c := by
    rintro (_|i) hi
    · exact wb
    exact sp (c-i) (by omega) (by omega)
  have f := (LongHolePivot.hole h.reverse ab).shift pc
  have w0 := LongHolePlain.fill pc np f s wy.symm
  rw [LongHoleRoom.back,Nat.sub_self] at w0
  refine ⟨w0,?_⟩
  intro we
  have gw : gate G q c w := ⟨w0,sp⟩
  have hw : Rim G c (sites q w e c) q w e :=
    ⟨h.path,gw,h.last,h.miss,we,fun _ => Iff.rfl⟩
  have tw := LongHolePlain.fill pc np hw.reverse (fun i _ => st (c-i) (by omega)) te.symm
  have ty := LongHolePlain.fill pc np h.reverse (fun i _ => st (c-i) (by omega)) te.symm
  have sb : t∈safe G (LongHoleRoom.back q c) c := fun i _ => st (c-i) (by omega)
  have tb := LongHolePlain.fill pc np (LongHolePivot.hole h.reverse ab).reverse
    (fun i _ => sb (c-i) (by omega)) ty.symm
  have wc : G.Adj w (LongHoleRoom.back q c c) := by rw [LongHoleRoom.back,Nat.sub_self];exact w0
  have miss (i) (hi : i<c) : ¬near G w (LongHoleRoom.back q c i) := sp (c-i) (by omega) (by omega)
  exact wb (.inr (LongHoleCross.through pc hh h.reverse.path sb ab.1 tb.symm tw.symm wc miss).symm)

end LongHoleReturn

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared LongHolePivot
set_option maxHeartbeats 2200000

theorem long_hole_unblocked_first_gap_forces_reverse_shortcut {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {q : ℕ → V}
    {H : Set V} {y e t z : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (h : LongHoleCircuit.Rim G c H q y e)
    (st : t∈LongHoleRoom.safe G q c) (te : G.Adj t e)
    (z1 : G.Adj z (q 1))
    (l : LongHoleRoom.bad G (LongHolePair.front z (fun i => q (i+1))) y c 1)
    (guardG : ∀ w, LongHoleRoom.gate G q c w → ¬G.Adj w e →
      ∀ v, LongHoleTrace.near G v w → ¬LongHoleRoom.bad G q v c 0) :
    LongHolePivot.escape G (LongHoleRoom.back q c) c y y := by
  by_contra no
  let p := LongHoleRoom.back q c
  have ty := LongHolePlain.fill pc np h.reverse (fun i _ => st (c-i) (by omega)) te.symm
  have stb := LongHolePivot.stable pc hh np h.reverse (fun i _ => st (c-i) (by omega))
    ty no
  have path : Path G (LongHoleRoom.back p c) (c-1) :=
    ⟨h.reverse.reverse.path.walk,fun i hi => h.reverse.reverse.path.edge _ (by omega),
      fun i j ij hj => h.reverse.reverse.path.far _ _ ij (by omega)⟩
  apply long_hole_unblocked_growth_without_minimality pc hh un np path stb
    ⟨e,⟨h.reverse.first,h.reverse.link⟩,fun _ _ => Iff.rfl⟩ (fun _ a => LongHolePivot.rev pc h.reverse a.1)
  intro b cb
  have ab := cb.1
  obtain ⟨w,wy,wb,tailw,lw,v,vw,lv⟩ := LongHoleReturn.reply pc ab.1 ab.2 z1 l
  have wc : near G w (q c) := by
    by_contra miss
    have sp (i) (lo : 1 ≤ i) (hi : i≤c) : ¬near G w (q i) := by
      rcases hi.lt_or_eq with lt|rfl
      · exact tailw i lo (by omega)
      exact miss
    have m := LongHoleReturn.opposite pc hh np h st te ab wy wb sp
    exact guardG w ⟨m.1,sp⟩ m.2 v vw lv
  have wc' := lastHit pc h.path tailw wc
  have tw : tail G p c w := fun i lo hi => tailw (c-i) (by omega) (by omega)
  have w0 : G.Adj w (p 0) := by simpa only [p,LongHoleRoom.back,Nat.sub_zero] using wc'
  have we : ¬near G w (p c) := fun e =>
    no ⟨w,⟨w0,lastHit pc h.reverse.path tw e,tw⟩,b,ab,fun e => wb (.inr e),.inl ⟨wy,lw⟩⟩
  refine ⟨w,LongHolePivot.same no cb ?_ (fun e => wb (.inr e)),lw⟩
  exact ⟨⟨w0,fun i lo hi => by
    rcases hi.lt_or_eq with k|rfl
    · exact tw i lo (by omega)
    exact we⟩,wy⟩
