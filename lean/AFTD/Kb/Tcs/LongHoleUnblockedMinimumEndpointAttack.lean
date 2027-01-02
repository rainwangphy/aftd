import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedStockPersists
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
import AFTD.Kb.Tcs.LongHoleUnblockedForcesSparseCharge
import AFTD.Kb.Tcs.LongHoleUnblockedReplacementPersists

/-!
# long_hole_unblocked_minimum_endpoint_attack

Topic: graphs   Node: f3f30db6dff7

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Let a,d close a path p on sites zero to c into an induced cycle of length c+3. Let R be a connected component off the closed neighborhood of p, minimal among such components with an endpoint full loss and allowing any path. Suppose u inside R sees a and loses at the first c sites of p. For c at least three in a finite graph with no longer hole, no outside vertex with exactly one neighbor on a hole of length c+3 and no stopped full line, a second vertex b missing d closes a,p(0),...,p(c−1) with u. A vertex x of R missing a sees both u and b and loses against a,p(0),...,p(c−1) with one vacancy after a. For every k in R seeing a,b, there is a neighbor y of x that loses at k,p(1),...,p(c−1) and is clear of those guards. If y stays in R it sees a and b.
-/

namespace LongHoleStock
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c j : ℕ} {p : ℕ → V} {R H : Set V} {a b d x u v : V}
set_option maxHeartbeats 2000000

omit [Fintype V] [DecidableRel G.Adj] in
theorem push (pc : 3≤c) (h : Rim G c H (front a p) u b)
    (pj : 0<j) (l : bad G (front a p) x c j) (xu : G.Adj x u) :
    ∃ y, G.Adj y x ∧ ¬near G y u ∧ LongHoleStock.tail G p c y ∧
      bad G (front u (fun i => p (i+1))) y c c := by
  let D := LongHoleRoom.roster c c (front u (fun i => p (i+1)))
  have zero : D ⟨0,by omega⟩ = u := by
    simp only [D,LongHoleRoom.roster,pos,if_pos (show 0<c by omega)]; rfl
  have rest (i : Fin c) (posi : 0 < i.val) : D i = p i.val := by
    simp only [D,LongHoleRoom.roster,pos,if_pos i.isLt]
    generalize i.val = k at *
    rcases k with _|k
    · omega
    rfl
  have mv (i : Fin c) : near G (LongHoleRoom.roster c j (front a p) i) (D i) := by
    by_cases s : i.val=0
    · have e : i = ⟨0,by omega⟩ := Fin.ext s
      rw [e,zero,LongHoleRoom.roster,pos,if_pos pj]
      exact .inr h.first.1.symm
    rw [rest i (by omega)]
    change near G (front a p (pos j i.val)) (front a p (i.val+1))
    exact LongHoleRoom.move h.path.walk _ _ (by unfold pos; split <;> omega)
      (by unfold pos; split <;> omega)
  obtain ⟨y,yx,k,m⟩ := LongHolePair.answer (by omega) l mv (by rw [zero]; exact xu.symm)
  refine ⟨y,yx,?_,?_,k⟩
  · have t := m ⟨0,by omega⟩
    rwa [zero] at t
  intro i lo hi
  have t := m ⟨i,by omega⟩
  rw [rest ⟨i,by omega⟩ (by dsimp; omega)] at t
  exact t

omit [Fintype V] [DecidableRel G.Adj] in
theorem pivot (pc : 3≤c) {y : V} (ub : G.Adj u b)
    (l : bad G (front u (fun i => p (i+1))) y c c)
    (win : ∀ C : Fin c → V, (∀ i, near G (C i)
      (LongHoleRoom.roster c c (front b (LongHoleRoom.back (front a p) c)) i)) →
        CopsCanWinFrom G c C y) : False := by
  let q := front b (LongHoleRoom.back (front a p) c)
  let s := front u (fun i => p (i+1))
  let f (i : Fin c) : Fin c := ⟨if i.val=0 then 0 else c-i.val,by split <;> omega⟩
  have inj : Function.Injective f := by
    intro i k e
    have w := congrArg Fin.val e
    dsimp only [f] at w
    apply Fin.ext
    split_ifs at w <;> omega
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  let D (i : Fin c) := LongHoleRoom.roster c c s (σ i)
  have first (i : Fin c) (hi : i.val=0) : D i=u := by
    change s (pos c (f i).val) = u
    rw [pos,if_pos (f i).isLt,show (f i).val=0 from if_pos hi]; rfl
  have rest (i : Fin c) (hi : 0 < i.val) : D i=p (c-i.val) := by
    change s (pos c (f i).val) = _
    rw [pos,if_pos (f i).isLt,show (f i).val=c-i.val from if_neg hi.ne']
    generalize he : c-i.val = t
    cases t with
    | zero => omega
    | succ t => rfl
  have same (i : Fin c) (hi : 0 < i.val) : D i=q i.val := by
    rw [rest i hi,show i.val=i.val-1+1 by omega]
    change p (c-(i.val-1+1)) = front a p (c-(i.val-1))
    rw [show c-(i.val-1)=c-(i.val-1+1)+1 by omega]; rfl
  apply l
  suffices v : CopsCanWinFrom G c D y by
    simpa only [D,Equiv.apply_symm_apply] using Op606Triangle.reindex σ.symm v
  apply win D
  intro i
  change near G (D i) (q (pos c i.val))
  rw [pos,if_pos i.isLt]
  by_cases zero : i.val=0
  · rw [first i zero,zero]
    exact .inr ub
  exact .inl (same i (by omega))

end LongHoleStock

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
set_option maxHeartbeats 2400000

theorem long_hole_unblocked_minimum_endpoint_attack {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {p : ℕ → V} {R H : Set V} {a d u : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (sm : LongHoleEnd.minimal G c R)
    (w : LongHoleRoom.Room G p R c) (conn : (G.induce R).Connected)
    (f : LongHoleCircuit.Rim G c H p a d)
    (hu : u∈R) (ua : G.Adj u a) (l : LongHoleRoom.bad G p u c c) :
    ∃ b x, LongHoleCircuit.Rim G c (LongHoleRigid.sites (LongHolePair.front a p) u b c)
        (LongHolePair.front a p) u b ∧
      ¬LongHoleTrace.near G d b ∧ x∈R ∧ ¬LongHoleTrace.near G x a ∧
      G.Adj x u ∧ G.Adj x b ∧
      (∃ j, 0<j ∧ j≤c ∧ LongHoleRoom.bad G (LongHolePair.front a p) x c j) ∧
      ∀ k∈R, G.Adj k a → G.Adj k b →
        ∃ y, G.Adj y x ∧ ¬LongHoleTrace.near G y k ∧ LongHoleStock.tail G p c y ∧
          LongHoleRoom.bad G (LongHolePair.front k (fun i => p (i+1))) y c c ∧
          (y∈R → G.Adj y a ∧ G.Adj y b) := by
  let q := front a p
  have hq := f.shift pc
  obtain ⟨x,hx,xu,sx,j,jc,lx⟩ := (long_hole_unblocked_shift_alignment G c pc hh un np
    w conn f.first hu ua.symm).1 u hu l
  have xa : ¬near G x a := sx 0 (by omega)
  have xu' := xu.resolve_left (fun eq => xa (.inr (eq.symm ▸ ua)))
  have xd : ¬near G x d := by
    rintro (eq|e)
    · exact w.outside hx c le_rfl (.inr (eq.symm ▸ f.last))
    exact xa (.inr (LongHolePlain.fill pc np f.reverse ((reverseRoom w).outside hx) e.symm))
  obtain ⟨T,xt,sub,cl,ct⟩ := HolePacking.region sx G
  have tr := LongHoleSquare.sealSubset (LongHoleCircuit.confine pc hh f w conn hu ua.symm)
    sub ct xt hx
  have out : u∉T := fun e => sub e 0 (by omega) (.inr ua)
  have room : Room G q T c := ⟨hq.path,sub,cl⟩
  have cannot {s : ℕ → V} (st : Room G s T c) (z : V) (hz : z∈T) :
      CopsCanWinFrom G c (LongHoleRoom.roster c c s) z := by
    by_contra k
    exact out (sm T tr ⟨ct,s,st,z,hz,k⟩ hu)
  have pj : 0<j := by
    by_contra nj
    rw [show j=0 by omega] at lx
    have r := reverseBad lx (Nat.zero_le c)
    rw [Nat.sub_zero] at r
    exact r (cannot (reverseRoom room) x xt)
  obtain ⟨b,bx,k,miss⟩ := align hq.path.walk (le_refl c) lx
  have off (i) (hi : i<c) := miss i hi.le hi.ne
  have bc : G.Adj b (q c) := by
    by_contra no
    have sb : b∈safe G q c := by
      intro i hi
      by_cases lt : i<c
      · exact off i lt
      rw [show i=c by omega]
      exact fun e => no (e.resolve_left (fun eq => sx c le_rfl (show near G x (q c) from eq ▸ flip bx)))
    have bt : b∈T := bx.elim (fun eq => eq.symm ▸ xt) (fun e => cl _ xt _ sb e.symm)
    exact k (cannot room b bt)
  have xb := (bx.resolve_left (fun eq => sx c le_rfl (.inr (eq ▸ bc)))).symm
  have gu : gate G q c u := by
    refine ⟨ua,?_⟩
    rintro (_|i) lo hi
    · omega
    exact w.outside hu i (by omega)
  have ub := LongHoleRoom.cross pc hh hq.path gu xt xu'.symm sub ct xt xb bc off
  have rim : Rim G c (sites q u b c) q u b := ⟨hq.path,gu,bc,off,ub,fun _ => Iff.rfl⟩
  have db : ¬near G d b := by
    rintro (eq|e)
    · exact xd (.inr (eq.symm ▸ xb))
    have rr : Rim G c (sites q d b c) q d b := ⟨hq.path,hq.first,bc,off,e,fun _ => Iff.rfl⟩
    exact xd (.inr (LongHolePlain.fill pc np rr.reverse ((reverseRoom room).outside xt) xb.symm))
  have pivot := (long_hole_unblocked_endpoint_guards_shift G c pc hh un np
    (reverseRoom room) ct (endGate bc off) xt xb.symm (cannot (reverseRoom room))).2
  refine ⟨b,x,rim,db,hx,xa,xu',xb,⟨j,pj,jc,lx⟩,?_⟩
  intro k hk ka kb
  have kr := LongHoleUp.center rim (fun i hi => w.outside hk i (by omega)) ka kb
  have xk := LongHolePlain.fill pc np kr.reverse ((reverseRoom room).outside xt) xb.symm
  obtain ⟨y,yx,yk,rest,ly⟩ := LongHoleStock.push pc kr pj lx xk
  refine ⟨y,yx,yk,rest,ly,?_⟩
  intro yr
  have ya : G.Adj y a := by
    by_contra no
    have sy : y∈safe G q c := by
      rintro (_|i) hi
      · exact fun e => no (e.resolve_left (fun eq => w.outside yr 0 (by omega)
          (.inr (eq.symm ▸ f.first.1))))
      exact w.outside yr i (by omega)
    have yt := cl _ xt _ sy yx.symm
    exact LongHoleStock.pivot pc kb ly (pivot y yt)
  refine ⟨ya,?_⟩
  by_contra miss
  exact yk (.inr (LongHolePlain.pull pc np kr (fun i _hi => w.outside yr i (by omega))
    ya (fun e => miss (e.resolve_left (fun eq => yk (.inr (eq.symm ▸ kb.symm)))))))
