import AFTD.Prelude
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
# long_hole_unblocked_shift_forces_shortcut_or_first_gap

Topic: graphs   Node: af1b51660645

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite simple graph take c at least three. Suppose there are no induced cycles longer than c+3, no vertex with exactly one neighbor on an induced (c+3)-cycle, and no stopped full line. For an oriented path L with c+1 vertices, a last gate m and a vertex v, define escape(L,m,v) as follows. Write A for all first gates of L seeing m. Some vertex w seeing exactly the ends of L misses some z in A, and either w sees v and loses against cops on z and all interior sites of L, or w sees another member of A nonadjacent to z. Let q=P,e be a path extending c sites of P, closed by d,u to an induced cycle d,P,e,u. A vertex off the closed neighborhood of q sees u. The first gate g of q misses u and loses against cops on u and sites 2 through c of P. Let A consist of the first gates of q adjacent to u. Then either escape(q,u,g) holds or for some z in A a neighbor of g clear of P loses against cops on z and sites 2 through c of P.
-/

namespace LongHolePivot
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {q : ℕ → V} {H : Set V} {d x y u z t g : V}
set_option maxHeartbeats 1900000

def pool (G : SimpleGraph V) (q : ℕ → V) (c : ℕ) (u : V) : Set V :=
  {z | gate G q c z ∧ G.Adj z u}

omit [Fintype V] [DecidableRel G.Adj] in
theorem hole (h : Rim G c H q d u) (az : z∈pool G q c u) :
    Rim G c (sites q z u c) q z u :=
  ⟨h.path,az.1,h.last,h.miss,az.2,fun _ => Iff.rfl⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem rev (pc : 3≤c) (h : Rim G c H q d u) (az : z∈pool G q c u) :
    Rim G c (sites (front u (LongHoleRoom.back q c)) z (q 0) c)
      (front u (LongHoleRoom.back q c)) z (q 0) := by
  have k := (hole h az).reverse.shift pc
  rw [show LongHoleRoom.back q c c=q 0 by rw [LongHoleRoom.back,Nat.sub_self]] at k
  exact ⟨k.path,k.first,k.last,k.miss,k.link,fun _ => Iff.rfl⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem clear (pc : 3≤c) (az : z∈pool G q c u) :
    z∈safe G (LongHoleRoom.back q c) (c-1) :=
  fun i hi => az.1.2 (c-i) (by omega) (by omega)

omit [Fintype V] [DecidableRel G.Adj] in
theorem interior (pc : 3≤c) (sy : LongHoleStock.tail G (LongHoleRoom.back q c) c y) :
    LongHoleStock.tail G q c y := by
  intro i lo hi
  have s := sy (c-i) (by omega) (by omega)
  rwa [LongHoleRoom.back,Nat.sub_sub_self (by omega : i≤c)] at s

omit [Fintype V] [DecidableRel G.Adj] in
theorem endHit (pc : 3≤c) (h : Path G q c)
    (sy : LongHoleStock.tail G q c y) (m : near G y (q 0)) : G.Adj y (q 0) :=
  m.resolve_left (fun eq => sy 1 (by omega) (by omega) (.inr (eq.symm ▸ h.edge 0 (by omega))))

omit [Fintype V] [DecidableRel G.Adj] in
theorem lastHit (pc : 3≤c) (h : Path G q c)
    (sy : LongHoleStock.tail G q c y) (m : near G y (q c)) : G.Adj y (q c) := by
  apply m.resolve_left
  intro eq
  have e := h.edge (c-1) (by omega)
  rw [Nat.sub_add_cancel (show 1≤c by omega)] at e
  exact sy (c-1) (by omega) le_rfl (.inr (eq.symm ▸ e.symm))

omit [Fintype V] [DecidableRel G.Adj] in
theorem classify (pc : 3≤c) (np : ¬LongHolePan.HasPan G (c+3))
    (h : Rim G c H q d u) (az : z∈pool G q c u)
    (sy : LongHoleStock.tail G q c y) (yz : ¬G.Adj y z)
    (y0 : G.Adj y (q 0)) (yc : ¬near G y (q c)) : y∈pool G q c u := by
  have gy : gate G q c y := ⟨y0,fun i lo hi => by
    rcases hi.lt_or_eq with w|rfl
    · exact sy i lo (by omega)
    exact yc⟩
  refine ⟨gy,?_⟩
  by_contra no
  have off : y∈safe G (front u (LongHoleRoom.back q c)) c := by
    rintro (_|i) hi
    · exact fun m => no (m.resolve_left (fun e => yc (.inr (e.symm ▸ h.last))))
    exact gy.2 (c-i) (by omega) (by omega)
  exact yz (LongHolePlain.fill pc np (rev pc h az).reverse
    (fun i _ => off (c-i) (by omega)) y0.symm)

def escape (G : SimpleGraph V) (q : ℕ → V) (c : ℕ) (u g : V) : Prop :=
  ∃ w, LongHoleStock.shortcut G q c w ∧ ∃ z∈pool G q c u, ¬G.Adj w z ∧
    ((G.Adj w g ∧ bad G (front z (fun i => LongHoleRoom.back q c (i+1))) w c c) ∨
      ∃ i∈pool G q c u, ¬G.Adj i z ∧ G.Adj w i)

def classOf (G : SimpleGraph V) (q : ℕ → V) (c : ℕ) (u d : V) : Set V :=
  {i | i∈pool G q c u ∧ ∀ w, LongHoleStock.shortcut G q c w → (G.Adj w d ↔ G.Adj w i)}

omit [Fintype V] [DecidableRel G.Adj] in
theorem same (no : ¬escape G q c u g) (az : z∈classOf G q c u d)
    (ay : y∈pool G q c u) (yz : ¬G.Adj y z) : y∈classOf G q c u d := by
  refine ⟨ay,?_⟩
  intro w sw
  rw [az.2 w sw]
  exact ⟨fun wz => Classical.byContradiction fun miss =>
    no ⟨w,sw,y,ay,miss,.inr ⟨z,az.1,fun h => yz h.symm,wz⟩⟩,
    fun wy => Classical.byContradiction fun miss =>
    no ⟨w,sw,z,az.1,miss,.inr ⟨y,ay,yz,wy⟩⟩⟩

omit [DecidableRel G.Adj] in
theorem stable (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3)) (h : Rim G c H q d u)
    (st : t∈safe G q c) (tu : G.Adj t u)
    (no : ¬escape G q c u g) :
    LongHoleStock.Stable G (LongHoleRoom.back q c) c (classOf G q c u d) := by
  refine ⟨fun _ l => clear pc l.1,?_⟩
  intro i z y ci cz v yz sy
  rcases v with eq|yi
  · exact eq.symm ▸ ci
  have ai := ci.1
  have az := cz.1
  have tail := interior pc sy
  by_cases m : near G y (q 0)
  · have y0 := endHit pc h.path tail m
    apply same no cz _ yz
    apply classify pc np h az tail yz y0
    intro yc
    have sw : LongHoleStock.shortcut G q c y := ⟨y0,lastHit pc h.path tail yc,tail⟩
    exact yz ((cz.2 y sw).mp ((ci.2 y sw).mpr yi))
  exfalso
  by_cases n : near G y (q c)
  · have yc := lastHit pc h.path tail n
    have miss (j) (hj : j<c) : ¬near G y (q j) := by
      by_cases a : j=0
      · rwa [a]
      exact tail j (by omega) (by omega)
    have f : Rim G c (sites q i y c) q i y :=
      ⟨h.path,ai.1,yc,miss,yi.symm,fun _ => Iff.rfl⟩
    have it := LongHolePlain.fill pc np (hole h ai).reverse
      (fun j _ => st (c-j) (by omega)) tu.symm
    have zt := LongHolePlain.fill pc np (hole h az).reverse
      (fun j _ => st (c-j) (by omega)) tu.symm
    have ty := LongHolePlain.fill pc np f st it.symm
    exact yz (LongHoleCross.through pc hh h.path st az.1 zt.symm ty.symm yc miss).symm
  have s : y∈safe G q c := by
    intro j hj
    rcases hj.lt_or_eq with k|rfl
    · by_cases a : j=0
      · rwa [a]
      exact tail j (by omega) (by omega)
    exact n
  have yu := LongHolePlain.fill pc np (hole h ai) s yi.symm
  exact yz (LongHolePlain.fill pc np (hole h az).reverse
    (fun j _ => s (c-j) (by omega)) yu.symm)

omit [Fintype V] [DecidableRel G.Adj] in
theorem turn (pc : 3≤c) (v : V) (l : bad G (front v (fun i => q (i+1))) y c c) :
    bad G (front v (fun i => LongHoleRoom.back q c (i+1))) y c c := by
  let idx (i : Fin c) : Fin c := ⟨if i.val=0 then 0 else c-i.val,by split <;> omega⟩
  have inj : Function.Injective idx := by
    intro i k e
    have w := congrArg Fin.val e
    dsimp only [idx] at w
    apply Fin.ext
    split_ifs at w <;> omega
  let σ := Equiv.ofBijective idx (Finite.injective_iff_bijective.mp inj)
  intro win
  have t := Op606Triangle.reindex σ win
  have eq : (fun i => LongHoleRoom.roster c c (front v (fun j => LongHoleRoom.back q c (j+1))) (σ i)) =
      LongHoleRoom.roster c c (front v (fun j => q (j+1))) := by
    funext i
    change front v (fun j => LongHoleRoom.back q c (j+1)) (pos c (idx i).val) =
      front v (fun j => q (j+1)) (pos c i.val)
    rw [pos,pos,if_pos (idx i).isLt,if_pos i.isLt]
    obtain ⟨_|i,hi⟩ := i
    · rfl
    change front v (fun j => LongHoleRoom.back q c (j+1)) (c-(i+1)) = q (i+1)
    rw [show c-(i+1)=c-(i+1)-1+1 by omega]
    change q (c-(c-(i+1)-1+1)) = q (i+1)
    congr 1
    omega
  rw [eq] at t
  exact l t

end LongHolePivot

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared LongHolePivot
set_option maxHeartbeats 2200000

theorem long_hole_unblocked_shift_forces_shortcut_or_first_gap {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {q : ℕ → V}
    {H : Set V} {g d u t : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (h : LongHoleCircuit.Rim G c H q d u)
    (st : t∈LongHoleRoom.safe G q c) (tu : G.Adj t u)
    (gg : LongHoleRoom.gate G q c g) (gu : ¬G.Adj g u)
    (lg : LongHoleRoom.bad G (LongHolePair.front u (fun i => q (i+1))) g c c) :
    LongHolePivot.escape G q c u g ∨
    ∃ z∈LongHolePivot.pool G q c u, ∃ y∈LongHoleRoom.safe G q (c-1),
      G.Adj y g ∧ LongHoleRoom.bad G (LongHolePair.front z q) y c 1 := by
  by_contra no
  have avoid : ¬LongHolePivot.escape G q c u g := fun a => no (.inl a)
  have stb := LongHolePivot.stable pc hh np h st tu avoid
  have path : Path G (LongHoleRoom.back q c) (c-1) :=
    ⟨h.reverse.path.walk,fun i hi => h.reverse.path.edge _ (by omega),
      fun i j ij hj => h.reverse.path.far _ _ ij (by omega)⟩
  apply long_hole_unblocked_growth_without_minimality pc hh un np path stb
    ⟨d,⟨h.first,h.link⟩,fun _ _ => Iff.rfl⟩ (fun _ a => LongHolePivot.rev pc h a.1)
  intro z cz
  have az := cz.1
  have zg := LongHolePlain.headLink pc np (LongHolePivot.hole h az) gg gu
  let D (v : V) := LongHoleRoom.roster c c (front v (fun i => q (i+1)))
  have zero (v : V) : D v ⟨0,by omega⟩ = v := by
    simp only [D,LongHoleRoom.roster,pos,if_pos (show 0<c by omega)]; rfl
  have rest (v) (i : Fin c) (lo : 0 < i.val) : D v i = q i.val := by
    simp only [D,LongHoleRoom.roster,pos,if_pos i.isLt]
    obtain ⟨_|i,hi⟩ := i
    · exact (Nat.lt_irrefl 0 lo).elim
    rfl
  have mv (i : Fin c) : near G (D u i) (D z i) := by
    by_cases b : i.val=0
    · have e : i=⟨0,by omega⟩ := Fin.ext b
      rw [e,zero,zero]
      exact .inr az.2.symm
    rw [rest u i (by omega),rest z i (by omega)]
    exact .inl rfl
  obtain ⟨y,yg,l,off⟩ := LongHolePair.answer (by omega) lg mv (by rw [zero];exact zg)
  have yz : ¬G.Adj y z := fun e => off ⟨0,by omega⟩ (by rw [zero];exact .inr e)
  have sy : LongHoleStock.tail G q c y := by
    intro i lo hi
    have v := off ⟨i,by omega⟩
    rw [rest z ⟨i,by omega⟩ lo] at v
    exact v
  by_cases m : near G y (q 0)
  · have y0 := endHit pc h.path sy m
    have l' := LongHolePivot.turn (q:=q) pc z l
    have a := classify pc np h az sy yz y0 (fun yc =>
      avoid ⟨y,⟨y0,lastHit pc h.path sy yc,sy⟩,z,az,yz,.inl ⟨yg,l'⟩⟩)
    exact ⟨y,LongHolePivot.same avoid cz a yz,l'⟩
  have sp : y∈safe G q (c-1) := by
    intro i hi
    by_cases a : i=0
    · rwa [a]
    exact sy i (by omega) hi
  have ro : LongHoleRoom.roster c 1 (front z q) = D z := by
    funext i
    unfold D
    rw [LongHoleRoom.roster,LongHoleRoom.roster,pos,pos,if_pos i.isLt]
    obtain ⟨_|i,hi⟩ := i
    · rfl
    rw [if_neg (by dsimp;omega)]
    rfl
  exact (no (.inr ⟨z,az,y,sp,yg,by rwa [bad,ro]⟩)).elim
