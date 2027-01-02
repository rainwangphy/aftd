import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedNewGateExcludesFullLosses
import AFTD.Kb.Tcs.LongHoleUnblockedCommonCapCenters
import AFTD.Kb.Tcs.LongHoleUnblockedCoreFrontBoundary
import AFTD.Kb.Tcs.LongHoleUnblockedOpeningGainsGate
import AFTD.Kb.Tcs.LongHoleUnblockedCoreClosedUnderMisses
import AFTD.Kb.Tcs.LongHoleUnblockedFirstGapDegree
import AFTD.Kb.Tcs.LongHoleUnblockedOpeningForcesExit
import AFTD.Kb.Tcs.LongHoleUnblockedFullRegionForcesFrontMiss
import AFTD.Kb.Tcs.LongHoleUnblockedForcesTouchingShortcut
import AFTD.Kb.Tcs.LongHoleUnblockedFullRegionHasEndpoint
import AFTD.Kb.Tcs.LongHoleCopFailureForcesThreeCapsOffShortPaths
import AFTD.Kb.Tcs.LongHoleFullRegionOffOpenPath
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
import AFTD.Kb.Tcs.LongHoleUnblockedReplacementPersists

/-!
# long_hole_unblocked_new_gate_spokes

Topic: graphs   Node: f71e81e0731d

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

In a finite simple graph take c at least three. Assume no induced cycle longer than c+3, no vertex outside an induced (c+3)-cycle having precisely one neighbor on it, and no stopped full line. Fix an induced path P on c sites, numbered 1 to c. Let S be a minimum full losing region off its closed neighborhood. Let r be a full loser in S for P. The core consists of all vertices in S closing every pair of end gates that r closes to an induced (c+3)-cycle through P. Let r close the pair a,b with a at the first site, and let a neighbor x of r lie in a branch T off a,P within S. Suppose the original full line P wins throughout T. Suppose x closes a first gate g missed by r with a rear gate e. Let u see e. Suppose g survives against cops on u and sites 2 through c. For each of the c sites there is a neighbor y of g which sees only that site on P,e and survives against all of P,e except that site.
-/

namespace LongHoleSpoke
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p q : ℕ → V} {S T H K : Set V} {x y a b d e r u g : V}
set_option maxHeartbeats 1600000

omit [Fintype V] [DecidableRel G.Adj] in
theorem extend (pc : 3≤c) (path : Path G p (c-1))
    (f : Rim G c H (front g p) x e) :
    ∃ q, Path G q c ∧ (∀ i, i<c → q i=p i) ∧ q c=e ∧ gate G q c g := by
  let q := LongHoleRoom.back (front e (LongHoleRoom.back p (c-1))) c
  have eq (i) (hi : i<c) : q i=p i := by
    unfold q LongHoleRoom.back
    rw [show c-i=c-1-i+1 by omega]
    change p (c-1-(c-1-i))=_
    rw [Nat.sub_sub_self (show i≤c-1 by omega)]
  have last : q c=e := by simp only [q,LongHoleRoom.back,Nat.sub_self];rfl
  have gg := entrance pc f
  have ep (i : ℕ) (hi : i<c-1) : ¬near G e (p i) := f.miss (i+1) (by omega)
  have far (i j) (lt : i+1<j) (lim : j≤c) : ¬near G (q i) (q j) := by
    rw [eq i (by omega)]
    rcases lim.lt_or_eq with l|rfl
    · rw [eq j l]
      exact path.far i j lt (by omega)
    rw [last]
    exact fun hit => ep i (by omega) (flip hit)
  have edge (i) (hi : i<c) : G.Adj (q i) (q (i+1)) := by
    rw [eq i hi]
    rcases lt_or_eq_of_le (show i + 1 ≤ c by omega) with lt|h
    · rw [eq (i+1) lt]
      exact path.edge i (by omega)
    rw [h,last]
    have e' := f.last
    rw [← h] at e'
    exact e'.symm
  have walk (i) : near G (q i) (q (i+1)) := by
    by_cases hi : i<c
    · exact .inr (edge i hi)
    unfold q LongHoleRoom.back
    rw [show c-i=0 by omega,show c-(i+1)=0 by omega]
    exact .inl rfl
  refine ⟨q,⟨walk,edge,far⟩,eq,last,by rw [eq 0 (by omega)];exact gg.1,?_⟩
  intro i lo hi
  rcases hi.lt_or_eq with l|rfl
  · rw [eq i l]
    exact gg.2 i lo (by omega)
  rw [last]
  exact fun hit => f.miss 0 (by omega) (flip hit)

omit [Fintype V] [DecidableRel G.Adj] in
theorem alignRear (pc : 3≤c) (path : Path G q c) (eq : ∀ i, i<c → q i=p i)
    (ue : G.Adj u (q c)) (l : bad G (front u (fun i => p (i+1))) g c c)
    (k : ℕ) (kc : k<c) :
    ∃ y, near G y g ∧ bad G q y c k ∧ ∀ i, i ≤ c → i ≠ k → ¬near G y (q i) := by
  let s := front u (fun i => p (i+1))
  let f (i : Fin c) : Fin c := ⟨if i.val=0 then c-1 else i.val-1,by split <;> omega⟩
  have inj : Function.Injective f := by
    intro i j e
    have w := congrArg Fin.val e
    dsimp only [f] at w
    apply Fin.ext
    split_ifs at w <;> omega
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  let D (i : Fin c) := LongHoleRoom.roster c k q (σ i)
  have mv (i : Fin c) : near G (LongHoleRoom.roster c c s i) (D i) := by
    change near G (s (pos c i.val)) (q (pos k (f i).val))
    rw [pos,if_pos i.isLt]
    by_cases zero : i.val=0
    · rw [show (f i).val=c-1 from if_pos zero,zero,pos,if_neg (by omega),
        Nat.sub_add_cancel (show 1≤c by omega)]
      exact .inr ue
    have h : s i.val = p i.val := by
      obtain ⟨_|i,hi⟩ := i
      · exact (zero rfl).elim
      rfl
    rw [h,← eq i.val i.isLt,show (f i).val=i.val-1 from if_neg zero]
    apply LongHoleRoom.move path.walk <;> unfold pos <;> split <;> omega
  obtain ⟨y,yg,loss⟩ : ∃ y, near G y g ∧ ¬CopsCanWinFrom G c D y := by
    by_contra! win
    exact l (.step _ _ D (fun i => (mv i).imp_left Eq.symm)
      (fun z w => win z (w.imp_right SimpleGraph.Adj.symm)))
  have ly : bad G q y c k := fun win => loss (Op606Triangle.reindex σ win)
  refine ⟨y,yg,ly,?_⟩
  intro i hi ne hit
  apply ly
  rcases lt_or_gt_of_ne ne with lt|gt
  · refine Op606Rotation.covered_win ⟨⟨i,by omega⟩,flip ?_⟩
    simpa only [LongHoleRoom.roster,pos,if_pos lt] using hit
  refine Op606Rotation.covered_win ⟨⟨i-1,by omega⟩,flip ?_⟩
  have hne : ¬ i - 1 < k := by omega
  have hlo : 1 ≤ i := by omega
  simpa only [LongHoleRoom.roster,pos,if_neg hne, Nat.sub_add_cancel hlo] using hit

end LongHoleSpoke

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock LongHoleShared
set_option maxHeartbeats 2100000

theorem long_hole_unblocked_new_gate_spokes {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {p : ℕ → V}
    {S T H K : Set V} {r x a b g e u : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : LongHoleFork.base G c S) (hr : r∈S) (k : LongHoleRoom.bad G p r c c)
    (h : LongHoleCircuit.Rim G c H (LongHolePair.front a p) r b)
    (t : LongHoleFork.Branch G c S T p a)
    (xt : x∈T) (xr : G.Adj x r)
    (guardT : ∀ z∈T, ¬LongHoleRoom.bad G p z c c)
    (gr : ¬G.Adj g r)
    (f : LongHoleCircuit.Rim G c K (LongHolePair.front g p) x e)
    (ue : G.Adj u e) (l : LongHoleRoom.bad G (LongHolePair.front u (fun i => p (i+1))) g c c) :
    ∃ q, LongHolePair.Path G q c ∧ (∀ i, i<c → q i=p i) ∧ q c=e ∧ LongHoleRoom.gate G q c g ∧
    ∀ i, i<c → ∃ y, G.Adj y g ∧ G.Adj y (q i) ∧
      (∀ j, j≤c → j≠i → ¬LongHoleTrace.near G y (q j)) ∧ LongHoleRoom.bad G q y c i := by
  have rm := t.parent
  obtain ⟨q,path,eq,last,gg⟩ := LongHoleSpoke.extend pc rm.path f
  refine ⟨q,path,eq,last,gg,?_⟩
  have ug : G.Adj u (q c) := by rw [last];exact ue
  have hold := (long_hole_unblocked_new_gate_excludes_full_losses pc hh un np bs hr k
    h t xt xr guardT gr f).2
  intro i hi
  obtain ⟨y,yg,ly,off⟩ := LongHoleSpoke.alignRear pc path eq ug l i hi
  have ye : ¬near G y e := by rw [← last]; exact off c le_rfl hi.ne'
  have guardZero (hi0 : i=0) (v) (hv : v∈T) (vy : near G v y) : False := by
    obtain ⟨d,w,xd,_,_⟩ := LongHoleSide.opposite pc hh un np bs rm hr k (t.sub xt) xr gr f
    have room := (long_hole_unblocked_common_cap_centers pc hh un np hr k h w t xt xr xd).2
    have wins (z) (hz : z∈T) :
        CopsCanWinFrom G c (LongHoleRoom.roster c c (LongHoleRoom.back (front d p) c)) z := by
      by_contra losing
      have eq : LongHoleRoom.roster c c (LongHoleRoom.back (front d p) c) =
          LongHoleRoom.roster c c (LongHoleRoom.back p (c-1)) := by
        funext i
        simp only [LongHoleRoom.roster,pos,if_pos i.isLt,LongHoleRoom.back]
        rw [show c-i.val=c-1-i.val+1 by omega]; rfl
      rw [eq] at losing
      have orig : bad G p z c c := by
        have rev := LongHoleSquare.turn (show bad G (LongHoleRoom.back p (c-1)) z c c from losing)
        have e' : LongHoleRoom.roster c c (LongHoleRoom.back (LongHoleRoom.back p (c-1)) (c-1)) =
            LongHoleRoom.roster c c p := by
          funext i
          simp only [LongHoleRoom.roster,pos,if_pos i.isLt,LongHoleRoom.back]
          rw [Nat.sub_sub_self (show i.val≤c-1 by omega)]
        rwa [bad,e'] at rev
      exact guardT z hz orig
    have guards := (long_hole_unblocked_endpoint_guards_shift G c pc hh un np
      (reverseRoom room) t.conn (endGate w.last w.miss) xt f.link.symm wins).1 v hv y vy
    subst i
    have move := reverseBad ly (Nat.zero_le c)
    rw [Nat.sub_zero] at move
    have ro : LongHoleRoom.roster c c (LongHoleRoom.back q c) =
        LongHoleRoom.roster c c (front e (LongHoleRoom.back (front d p) c)) := by
      funext i
      simp only [LongHoleRoom.roster,pos,if_pos i.isLt,LongHoleRoom.back]
      obtain ⟨_|i,hi⟩ := i
      · exact last
      change q (c-(i+1)) = front d p (c-i)
      rw [eq _ (by omega),show c-i=c-(i+1)+1 by omega]
      rfl
    exact move (by rwa [ro])
  have adj : G.Adj y g := yg.resolve_left (fun w => by
    by_cases zero : i=0
    · exact guardZero zero x xt (.inr (w.symm ▸ f.first.1))
    exact off 0 (by omega) (Ne.symm zero) (.inr (w.symm ▸ gg.1)))
  refine ⟨y,adj,?_,off,ly⟩
  by_contra miss
  have sy : y∈safe G q c := by
    intro j hj
    by_cases ji : j=i
    · subst j
      exact fun m => miss (m.resolve_left (fun ey => by
        have gg' : G.Adj (q i) g := ey ▸ adj
        by_cases iz : i=0
        · subst i
          have bad := off 1 (by omega) (by omega) (.inr (ey.symm ▸ path.edge 0 (by omega)))
          exact bad
        exact gg.2 i (by omega) hi.le (.inr gg'.symm)))
    exact off j hj ji
  have pclear : y∈safe G p (c-1) := fun j hj => by rw [← eq j (by omega)];exact sy j (by omega)
  have cy := LongHolePlain.pull pc np f pclear adj ye
  have hy := rm.closed _ (t.sub xt) _ pclear cy.symm
  obtain ⟨yt,inside⟩ := hold y hy adj.symm (fun w => ye (.inr w))
  obtain ⟨z,zy,lz,oz⟩ := align path.walk (le_refl c) ly
  have sz : z∈safe G p (c-1) := by
    intro j hj
    rw [← eq j (by omega)]
    exact oz j (by omega) (by omega)
  have zt := zy.elim (fun m => show z∈T from m.symm ▸ yt)
    (fun w => inside z (rm.closed _ hy _ sz w.symm) w.symm)
  have lineEq : LongHoleRoom.roster c c q = LongHoleRoom.roster c c p := by
    funext i
    simp only [LongHoleRoom.roster,pos,if_pos i.isLt,eq i.val i.isLt]
  apply guardT z zt
  rwa [bad,lineEq] at lz
