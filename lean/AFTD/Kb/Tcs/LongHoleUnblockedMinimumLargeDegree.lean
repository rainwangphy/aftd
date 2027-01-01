import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedTwoGateAttack
import AFTD.Kb.Tcs.LongHoleCopFailureForcesThreeCapsOffShortPaths
import AFTD.Kb.Tcs.LongHoleUnblockedShiftedLineGuardsNeighborhood
import AFTD.Kb.Tcs.LongHoleUnblockedGateMissForcesChargedPrism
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
import AFTD.Kb.Tcs.LongHoleUnblockedLossForcesAvoidedHole
import AFTD.Kb.Tcs.LongHoleUnblockedMinimumMatchedVacancies
import AFTD.Kb.Tcs.LongHoleCopFailureForcesFanOrAsteroidalCaps
import AFTD.Kb.Tcs.LongHoleUnblockedForcesPanOrPrism
import AFTD.Kb.Tcs.LongHoleUnblockedReplacementPersists
import AFTD.Kb.Tcs.LongHoleUnblockedForcesSparseCharge
import AFTD.Kb.Tcs.LongHoleUnblockedRealizesAllVacancies
import AFTD.Kb.Tcs.LongHoleCopBoundOfDegreeAndCommonNeighbors

/-!
# long_hole_unblocked_minimum_large_degree

Topic: graphs   Node: 532cd77b4d56

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Let c be at least three. Assume a finite graph has no hole longer than c+3, no pendant on a hole of length c+3 and no blocked full path. Inside a minimum full region S take a minimum region T as in LongHoleShadow.Deep avoiding the whole hole closed by a,b around a path p on sites zero to c. Suppose x in T defeats a roster on p with one interior gap j, and two neighbors u and v of x close the same path into another such hole. Then x has degree at least c+4.
-/

namespace LongHoleShadow
open LongHoleTrace LongHoleRoom LongHolePair LongHoleFork LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {c j : ℕ} {S T H : Set V} {p : ℕ → V} {a b u v x : V}
set_option maxHeartbeats 1400000

theorem lastMove (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : base G c S) (w : Deep G c S T p a b) (sm : LongHoleShadow.Min G c S T)
    (h : Rim G c H p u v) (hx : x∈T) (ux : G.Adj u x) (vx : G.Adj v x)
    (jc : j<c) (l : bad G p x c j) :
    ∃ y, G.Adj y x ∧ ¬near G y v ∧
      (∀ i<c, i≠j → ¬near G y (p i)) ∧ (G.Adj y (p j) ∨ G.Adj y (p c)) := by
  let D (i : Fin c) := if i.val=c-1 then v else p (pos j i.val)
  have mv (i : Fin c) : near G (LongHoleRoom.roster c j p i) (D i) := by
    change near G (p (pos j i.val)) _
    by_cases en : i.val=c-1
    · rw [show pos j i.val=c by unfold pos; split <;> omega]
      simpa only [D,if_pos en] using (show near G (p c) v from .inr h.last.symm)
    exact .inl (by simp [D,en])
  have dv : D ⟨c-1,by omega⟩=v := if_pos rfl
  obtain ⟨y,yx,ly,off⟩ := LongHoleHistory.reply l mv ⟨⟨c-1,by omega⟩,by rw [dv]; exact vx⟩
  have yv : ¬near G y v := by rw [← dv]; exact off _
  have miss (i : ℕ) (hi : i<c) (ij : i≠j) : ¬near G y (p i) := by
    obtain ⟨d,hd,eq⟩ : ∃ d : Fin c, d.val<c-1 ∧ pos j d.val=i := by
      rcases lt_or_gt_of_ne ij with lt|gt
      · exact ⟨⟨i,hi⟩,by dsimp;omega,if_pos lt⟩
      exact ⟨⟨i-1,by omega⟩,by dsimp;omega,by simp only [pos]; split <;> omega⟩
    simpa only [D,if_neg hd.ne,eq] using off d
  refine ⟨y,yx,yv,miss,?_⟩
  by_contra! no
  have hy : y∈T := by
    apply w.room.closed _ hx _ _ yx.symm
    intro i hi e
    have edge := e.resolve_left (fun eq => w.room.outside hx i hi (.inr (eq ▸ yx.symm)))
    rcases lt_or_eq_of_le hi with lt|rfl
    · exact miss i lt (fun eq => no.1 (eq ▸ edge)) e
    exact no.2 edge
  let f (i : Fin c) : Fin c := ⟨if i.val=c-1 then 0 else i.val+1,by split <;> omega⟩
  have inj : Function.Injective f := by
    intro i d e
    have z := congrArg Fin.val e
    dsimp only [f] at z
    apply Fin.ext
    split_ifs at z <;> omega
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  let L := LongHoleRoom.roster c c (front u p)
  have step (i : Fin c) : near G (D i) (L (σ i)) := by
    change near G (D i) (front u p (pos c (f i).val))
    rw [show pos c (f i).val=(f i).val from if_pos (f i).isLt]
    by_cases en : i.val=c-1
    · rw [show (f i).val=0 from if_pos en]
      change near G (D i) u
      simpa only [D,if_pos en] using (show near G v u from .inr h.link.symm)
    rw [show (f i).val=i.val+1 from if_neg en]
    change near G (D i) (p i.val)
    simp only [D,if_neg en]
    apply LongHoleRoom.move h.path.walk <;> unfold pos <;> split <;> omega
  have ward := long_hole_unblocked_shifted_line_guards_neighborhood G c pc hh un np
    bs w sm h.first hx ux
  exact ly (.step D y (fun i => L (σ i)) (fun i => (step i).imp_left Eq.symm)
    (fun z e => Op606Triangle.reindex σ (ward.1 y hy z (e.imp_left Eq.symm))))

theorem flank (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : base G c S) (w : Deep G c S T p a b) (sm : LongHoleShadow.Min G c S T)
    (h : Rim G c H p u v) (hx : x∈T) (ux : G.Adj u x) (vx : G.Adj v x)
    (pj : 0<j) (jc : j<c) (l : bad G p x c j) :
    ∃ A : Finset V, A.card=5 ∧ ∀ z∈A, G.Adj z x ∧
      ∀ i, 0 < i → i<c → i≠j → ¬G.Adj z (p i) := by
  classical
  let P (z : V) := G.Adj z x ∧ ∀ i, 0 < i → i<c → i≠j → ¬G.Adj z (p i)
  obtain ⟨r,rx,rv,rm,rc⟩ := lastMove pc hh un np bs w sm h hx ux vx jc l
  obtain ⟨s,sx,su,smiss,sc⟩ := lastMove pc hh un np bs w.reverse sm h.reverse hx vx ux
    (by omega : c-j<c) (reverseBad l jc.le)
  have so (i) (lo : 0 < i) (hi : i≤c) (ne : i≠j) : ¬near G s (p i) := by
    have e := smiss (c-i) (by omega) (by omega)
    rwa [LongHoleRoom.back,show c-(c-i)=i by omega] at e
  have r0 := rm 0 (by omega) pj.ne
  have sl := so c (by omega) (le_refl _) jc.ne'
  have rs : r≠s := by
    intro eq
    subst s
    have rj := rc.resolve_right (fun e => sl (.inr e))
    have hj := (h.sites (p j)).mpr (.inr (.inr ⟨j,jc.le,rfl⟩))
    obtain ⟨z,hz,ne,rz⟩ := LongHolePlain.second pc np h _ hj rj
    rcases (h.sites _).mp hz with rfl|rfl|⟨i,ic,rfl⟩
    · exact su (.inr rz)
    · exact rv (.inr rz)
    rcases lt_or_eq_of_le ic with lt|rfl
    · exact rm _ lt (fun e => ne (congrArg p e)) (.inr rz)
    exact sl (.inr rz)
  have ur : u≠r := fun eq => r0 (.inr (eq ▸ h.first.1))
  have vs : v≠s := fun eq => sl (.inr (eq ▸ h.last))
  have vr : v≠r := fun eq => rv (.inl eq.symm)
  have us : u≠s := fun eq => su (.inl eq.symm)
  have pr : P r := ⟨rx,fun i _ hi ne e => rm i hi ne (.inr e)⟩
  have ps : P s := ⟨sx,fun i lo hi ne e => so i lo hi.le ne (.inr e)⟩
  obtain ⟨z,pz,uz,vz,rz,sz⟩ : ∃ z, P z ∧ u≠z ∧ v≠z ∧ r≠z ∧ s≠z := by
    obtain ⟨z,zx,zu,zv,onlyz,i,hi,d,hd,ne,zi,zd⟩ :=
      long_hole_unblocked_two_gate_attack G c pc hh un np bs w sm h hx ux jc l 0 j pj pj jc
    have it := onlyz i hi (.inr zi)
    have dt := onlyz d hd (.inr zd)
    have gap (no : ¬near G z (p 0) ∨ ¬near G z (p c)) : G.Adj z (p j) := by
      by_cases e : i=j
      · rwa [← e]
      have e' : d=j := by
        rcases no with no|no
        · have ai : i≠0 := fun a => no (.inr (a ▸ zi))
          have ad : d≠0 := fun a => no (.inr (a ▸ zd))
          omega
        · have ai : i≠c := fun a => no (.inr (a ▸ zi))
          have ad : d≠c := fun a => no (.inr (a ▸ zd))
          omega
      rwa [← e']
    by_cases er : r=z
    · have rj : G.Adj r (p j) := er.symm ▸ gap (.inl (er ▸ r0))
      have bl := LongHoleShadow.stop pc hh np bs w.reverse sm h.reverse.first hx vx hx
      obtain ⟨t,tx,tc,tv,miss⟩ := LongHoleRoom.force pc w.reverse.room.path h.reverse.first vx
        (reverseBad l jc.le) (by omega) bl 0 (by omega)
      rw [LongHoleRoom.back,Nat.sub_zero] at tc
      have off (k) (lo : 0<k) (hi : k<c) : ¬near G t (p k) := by
        have t' := miss (c-k) (by omega) (by omega)
        rwa [LongHoleRoom.back,show c-(c-k)=k by omega] at t'
      exact ⟨t,⟨tx,fun k lo hi _ e => off k lo hi (.inr e)⟩,
        fun e => h.first.2 c (by omega) le_rfl (.inr (e.symm ▸ tc)),fun e => tv (.inl e.symm),
        fun e => off j pj jc (.inr (e ▸ rj)),fun e => sl (.inr (e.symm ▸ tc))⟩
    by_cases es : s=z
    · have sj : G.Adj s (p j) := es.symm ▸ gap (.inr (es ▸ sl))
      have bl := LongHoleShadow.stop pc hh np bs w sm h.first hx ux hx
      obtain ⟨t,tx,t0,tu,miss⟩ := LongHoleRoom.force pc w.room.path h.first ux l jc.le bl 0 pj
      exact ⟨t,⟨tx,fun k lo hi _ e => miss k hi lo.ne' (.inr e)⟩,fun e => tu (.inl e.symm),
        fun e => h.miss 0 (by omega) (.inr (e.symm ▸ t0)),fun e => r0 (.inr (e.symm ▸ t0)),
        fun e => miss j jc pj.ne' (.inr (e ▸ sj))⟩
    exact ⟨z,⟨zx,fun k lo hi nk e => by have := onlyz k hi.le (.inr e); omega⟩,
      fun e => zu (.inl e.symm),fun e => zv (.inl e.symm),er,es⟩
  have pu : P u := ⟨ux,fun i lo hi _ e => h.first.2 i lo hi.le (.inr e)⟩
  have pv : P v := ⟨vx,fun i _ hi _ e => h.miss i hi (.inr e)⟩
  refine ⟨{u,v,r,s,z},?_,?_⟩
  · simp [h.link.ne,ur,us,uz,vr,vs,vz,rs,rz,sz]
  intro t ht
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl <;> assumption

end LongHoleShadow

open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleCircuit LongHoleRigid
set_option maxHeartbeats 1900000

theorem long_hole_unblocked_minimum_large_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (pc : 3≤c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (un : ¬LongHoleFork.stopped G c)
    (np : ¬LongHolePan.HasPan G (c+3))
    {S T H : Set V} {p : ℕ → V} {a b u v x : V} {j : ℕ}
    (bs : LongHoleFork.base G c S)
    (w : LongHoleShadow.Deep G c S T p a b)
    (sm : LongHoleShadow.Min G c S T)
    (h : LongHoleCircuit.Rim G c H p u v)
    (hx : x∈T) (ux : G.Adj u x) (vx : G.Adj v x)
    (pj : 0<j) (jc : j<c) (l : LongHoleRoom.bad G p x c j) :
    c+4 ≤ G.degree x := by
  classical
  have sx := w.room.outside hx
  obtain ⟨xa,xb⟩ := w.away x hx
  have ub : ¬G.Adj u b := by
    intro ed
    have alt : Rim G c (sites p u b c) p u b :=
      ⟨h.path,h.first,w.rim.last,w.rim.miss,ed,fun _ => Iff.rfl⟩
    exact xb (.inr (LongHolePlain.fill pc np alt sx ux))
  have av : ¬G.Adj a v := by
    intro ed
    have alt : Rim G c (sites p a v c) p a v :=
      ⟨h.path,w.rim.first,h.last,h.miss,ed,fun _ => Iff.rfl⟩
    exact xa (.inr (LongHolePlain.fill pc np alt.reverse (w.reverse.room.outside hx) vx))
  have au := LongHolePlain.headLink pc np w.rim h.first ub
  have bv := LongHolePlain.headLink pc np w.rim.reverse h.reverse.first (fun e => av e.symm)
  obtain ⟨t,d,xt,pd,dh,hit⟩ := LongHoleShadow.third pc hh np un bs sm w hx jc.le l
  obtain ⟨i,lo,hi,ends⟩ := LongHoleShadow.inside pc hh w.rim h au bv av ub sx
    xa xb ux vx pj jc xt pd dh hit
  have onp (k : ℕ) (hk : k≤c) := (w.rim.sites (p k)).mpr (.inr (.inr ⟨k,hk,rfl⟩))
  have tj := (hit _ (onp j jc.le)).2.mpr (.inl rfl)
  obtain ⟨s,ls,hs,sj,ts⟩ : ∃ s, 0 < s ∧ s<c ∧ s≠j ∧ G.Adj t (p s) := by
    by_cases e : i=j
    · exact ⟨i+1,by omega,hi,by omega,(ends _ (onp (i+1) hi.le)).2.mpr (.inr rfl)⟩
    exact ⟨i,lo,by omega,e,(ends _ (onp i (by omega))).2.mpr (.inl rfl)⟩
  obtain ⟨A,ca,pa⟩ := LongHoleShadow.flank pc hh un np bs w sm h hx ux vx pj jc l
  have bl := LongHoleShadow.stop pc hh np bs w sm h.first hx ux hx
  have br := LongHoleShadow.stop pc hh np bs w.reverse sm h.reverse.first hx vx hx
  have wit (k : ℕ) (lk : 0<k) (kc : k<c) (ne : k≠j) :
      ∃ y, G.Adj y x ∧ G.Adj y (p k) ∧ ∀ i, 0 < i → i<c → i≠k → ¬G.Adj y (p i) := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · obtain ⟨y,yx,yk,_,rest⟩ := LongHoleRoom.force pc h.path h.first ux l jc.le bl k lt
      exact ⟨y,yx,yk,fun r _ ri rk e => rest r ri rk (.inr e)⟩
    obtain ⟨y,yx,yk,_,rest⟩ := LongHoleRoom.force pc h.reverse.path h.reverse.first vx
      (reverseBad l jc.le) (by omega) br (c-k) (by omega)
    rw [LongHoleRoom.back,show c-(c-k)=k by omega] at yk
    refine ⟨y,yx,yk,?_⟩
    intro r pr rc rk ed
    have off := rest (c-r) (by omega) (by omega)
    rw [LongHoleRoom.back,show c-(c-r)=r by omega] at off
    exact off (.inr ed)
  let f (i : Fin (c-2)) := pos j (i.val+1)
  have here (k) : 0 < f k ∧ f k<c ∧ f k≠j := by
    unfold f pos
    split_ifs <;> omega
  choose y yx yk rest using fun k => wit (f k) (here k).1 (here k).2.1 (here k).2.2
  have inj : Function.Injective y := by
    intro k r eq
    have e : f r=f k := by
      by_contra ne
      exact rest k _ (here r).1 (here r).2.1 ne (eq.symm ▸ yk r)
    apply Fin.ext
    unfold f pos at e
    split_ifs at e <;> omega
  let B := Finset.univ.image y
  have tb : t ∉ B := by
    intro hz
    obtain ⟨k,_,eq⟩ := Finset.mem_image.mp hz
    exact rest k j pj jc (here k).2.2.symm (eq.symm ▸ tj)
  have dis : Disjoint A (insert t B) := by
    apply Finset.disjoint_left.mpr
    intro z hz mem
    rcases Finset.mem_insert.mp mem with rfl|mem
    · exact (pa _ hz).2 s ls hs sj ts
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp mem
    exact (pa _ hz).2 _ (here k).1 (here k).2.1 (here k).2.2 (yk k)
  have sub : A ∪ insert t B ⊆ G.neighborFinset x := by
    intro z hz
    apply (G.mem_neighborFinset _ _).mpr
    rcases Finset.mem_union.mp hz with ha|hb
    · exact (pa _ ha).1.symm
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact xt
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hb
    exact (yx k).symm
  have bound := Finset.card_le_card sub
  rw [G.card_neighborFinset_eq_degree,Finset.card_union_of_disjoint dis,ca,
    Finset.card_insert_of_notMem tb] at bound
  simp [B,Finset.card_image_of_injective _ inj] at bound
  omega
