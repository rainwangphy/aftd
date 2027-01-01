import AFTD.Prelude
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
# long_hole_gate_miss_forces_common_contacts

Topic: graphs   Node: b696e8010532

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Fix c at least three and exclude induced cycles longer than c+3 and vertices outside an induced cycle of length c+3 with exactly one neighbor on that cycle. Suppose a private entrance into a minimum full losing region S misses a robber losing there against the full line of c guards. Then there is a connected proper subregion R off an induced path q with c edges, minimal among such regions carrying a full loss at one end of a path. A pair closing q to an induced cycle of length c+3 touches R. For every such pair whose first vertex touches R, every losing robber in R against any c consecutive sites on that cycle sees both vertices of the pair. No blocked-path hypothesis is needed.
-/

namespace LongHoleEnd
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond
  LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} {c : ℕ} {p : ℕ → V}
    {S T R H : Set V} {a b u r y : V}
set_option maxHeartbeats 1600000

def endRoom (G : SimpleGraph V) (c : ℕ) (R : Set V) : Prop :=
  (G.induce R).Connected ∧ ∃ p, Room G p R c ∧ ∃ x ∈ R, bad G p x c c

def minimal (G : SimpleGraph V) (c : ℕ) (R : Set V) : Prop :=
  ∀ U ⊆ R, endRoom G c U → R ⊆ U

theorem get [Fintype V] [DecidableRel G.Adj]
    (pc : 3 ≤ c) (rm : Room G p S (c-1))
    (hr : r∈S) (l : bad G p r c c) (ga : gate G p (c-1) a)
    (hu : u∈S) (au : G.Adj a u) (no : ¬G.Adj a r) :
    ∃ R ⊆ S, R ≠ S ∧ endRoom G c R ∧ minimal G c R := by
  classical
  have clear : ¬near G r a := by
    rintro (eq|e)
    · exact rm.outside hr 0 (by omega) (.inr (eq.symm ▸ ga.1))
    exact no e.symm
  have k : bad G (front a p) r c 0 := by
    have eq : LongHoleRoom.roster c 0 (front a p) = LongHoleRoom.roster c c p := by
      funext i
      unfold LongHoleRoom.roster pos
      rw [if_neg (by omega),if_pos i.isLt]
      rfl
    rwa [bad,eq]
  obtain ⟨U,ru,w⟩ := getBranch pc rm ga hu au hr (extendSafe pc (rm.outside hr) clear)
    (Nat.zero_le c) k
  have useU : endRoom G c U := by
    have rev := reverseBad k (Nat.zero_le c)
    rw [Nat.sub_zero] at rev
    exact ⟨w.conn,_,reverseRoom w.room,r,ru,rev⟩
  let P (n : ℕ) := ∃ R ⊆ U, endRoom G c R ∧ R.ncard=n
  have ex : ∃ n, P n := ⟨_,U,Set.Subset.rfl,useU,rfl⟩
  obtain ⟨R,sub,good,eq⟩ := Nat.find_spec ex
  refine ⟨R,sub.trans w.sub,fun e => w.proper (Set.Subset.antisymm w.sub (e ▸ sub)),good,?_⟩
  intro X xs h
  have le : R.ncard ≤ X.ncard := eq.le.trans (Nat.find_min' ex ⟨X,xs.trans sub,h,rfl⟩)
  exact (Set.eq_of_subset_of_ncard_le xs le).symm.subset

theorem rear [Fintype V] (pc : 3≤c) (bs : base G c S) (sub : R ⊆ S) (pr : R ≠ S)
    (w : Room G p R c) {j : ℕ} (hr : r∈R) (l : bad G p r c j) :
    ∃ e u, u∈R ∧ G.Adj e u ∧ G.Adj e (p c) ∧ ∀ i, i<c → ¬near G e (p i) := by
  by_contra no
  let q := p
  have cl : HolePacking.sealed G (safe G q (c-1)) R := by
    intro u hu y hy uy
    apply w.closed _ hu _ _ uy
    intro i hi hit
    by_cases lt : i<c
    · exact hy i (by omega) hit
    rw [show i=c by omega] at hit
    apply no
    have edge := hit.resolve_left (fun eq => w.outside hu c le_rfl (.inr (eq ▸ uy)))
    exact ⟨y,u,hu,uy.symm,edge,fun i li => hy i (by omega)⟩
  have rm : Room G q R (c-1) := ⟨⟨w.path.walk,fun i hi => w.path.edge i (by omega),
    fun i k ik kc => w.path.far i k ik (by omega)⟩,
    fun _ hv i hi => w.outside hv i (by omega),cl⟩
  obtain ⟨x,e,k,miss⟩ := align w.path.walk le_rfl l
  have sx : x∈safe G q (c-1) := fun i hi => miss i (by omega) (by omega)
  have hx := e.elim (fun eq => show x∈R from eq.symm ▸ hr)
    (fun d => cl _ hr _ sx d.symm)
  have qq : quiet G c (c-1) q x := by
    have eq : hold c (c-1) q = LongHoleRoom.roster c c q := by
      funext i
      simp only [hold,LongHoleRoom.roster,pos,if_pos i.isLt,min_eq_left (by omega : i.val≤c-1)]
    unfold quiet
    rw [eq]
    exact k
  exact pr (Set.eq_of_subset_of_ncard_le sub
    (bs R (c-1) sub ⟨by omega,q,x,rm,hx,qq⟩).1)


variable [Fintype V] [DecidableRel G.Adj]

theorem contact (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3)) (sm : minimal G c R)
    (h : Rim G c H p a b) (ly : bad G p y c c)
    (keep : HolePacking.sealed G {x | ∀ v∈H, ¬near G x v} R)
    (touched : ∃ x∈R, ∃ v∈H, near G x v)
    (yr : y∈R) : ∃ v∈H, near G y v := by
  by_contra! away
  have make {q : ℕ → V} {u v : V} {U : Set V}
      (k : Rim G c H q u v) (room : Room G q U c) (conn : (G.induce U).Connected)
      (yu : y∈U) (l : bad G q y c c)
      (miss : ∀ z∈U, ¬near G z u ∧ ¬near G z v) : False := by
    have out : U ⊆ {x | ∀ t∈H, ¬near G x t} := by
      intro z hz t ht
      rcases (k.sites t).mp ht with e|e|⟨i,hi,e⟩
      · exact e.symm ▸ (miss z hz).1
      · exact e.symm ▸ (miss z hz).2
      exact e.symm ▸ room.outside hz i hi
    have ur := LongHoleSquare.sealSubset keep out conn yu yr
    have ru := sm U ur ⟨conn,q,room,y,yu,l⟩
    obtain ⟨x,hx,t,ht,e⟩ := touched
    exact out (ru hx) t ht e
  have sy : y∈safe G p c := fun i hi =>
    away _ ((h.sites _).mpr (.inr (.inr ⟨i,hi,rfl⟩)))
  obtain ⟨U,yu,su,cl,conn⟩ := HolePacking.region sy G
  have room : Room G p U c := ⟨h.path,su,cl⟩
  by_cases hit : ∃ r∈U, G.Adj a r
  · obtain ⟨r,hr,ar⟩ := hit
    have shift := h.shift pc
    have sy' : y∈safe G (front a p) c := fun i hi =>
      away _ ((shift.sites _).mpr (.inr (.inr ⟨i,hi,rfl⟩)))
    obtain ⟨W,yw,sw,cw,connW⟩ := HolePacking.region sy' G
    have wu := LongHoleSquare.sealSubset (LongHoleCircuit.confine pc hh h room conn hr ar)
      sw connW yw yu
    have miss (z) (hz : z∈W) : ¬near G z b ∧ ¬near G z (p c) := by
      have last := su (wu hz) c le_rfl
      refine ⟨?_,last⟩
      rintro (e|ed)
      · exact last (.inr (e.symm ▸ h.last))
      exact last (.inr (LongHolePlain.fill pc np shift (sw hz) ed.symm))
    have gap : bad G (front a p) y c 0 := by
      have eq : LongHoleRoom.roster c 0 (front a p) = LongHoleRoom.roster c c p := by
        funext i
        unfold LongHoleRoom.roster pos
        rw [if_neg (by omega),if_pos i.isLt]
        rfl
      unfold bad
      rwa [eq]
    have rev := reverseBad gap (Nat.zero_le c)
    rw [Nat.sub_zero] at rev
    have w : Room G (front a p) W c := ⟨shift.path,sw,cw⟩
    exact make shift.reverse (reverseRoom w) connW yw rev (fun x hx => (miss x hx).symm)
  have miss (z) (hz : z∈U) : ¬near G z a ∧ ¬near G z b := by
    have za : ¬near G z a := by
      rintro (e|ed)
      · exact su hz 0 (by omega) (.inr (e.symm ▸ h.first.1))
      exact hit ⟨z,hz,ed.symm⟩
    refine ⟨za,?_⟩
    rintro (e|ed)
    · exact za (.inr (e.symm ▸ h.link.symm))
    exact za (.inr (LongHolePlain.fill pc np h.reverse
      ((reverseRoom room).outside hz) ed.symm))
  exact make h room conn yu ly miss

theorem both (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3)) (sm : minimal G c R)
    (room : Room G p R c) (h : Rim G c H p a b) (hr : r∈R) (ar : G.Adj a r)
    {q : ℕ → V} {d e : V} (k : Rim G c H q d e) (hy : y∈R) (l : bad G q y c c) :
    G.Adj a y ∧ G.Adj b y := by
  have keep : HolePacking.sealed G {x | ∀ v∈H, ¬near G x v} R := by
    intro x hx z hz xz
    exact room.closed x hx z (fun i hi =>
      hz _ ((h.sites _).mpr (.inr (.inr ⟨i,hi,rfl⟩)))) xz
  have touch : ∃ x∈R, ∃ v∈H, near G x v :=
    ⟨r,hr,a,(h.sites _).mpr (.inl rfl),.inr ar.symm⟩
  obtain ⟨v,hv,hit⟩ := contact pc hh np sm k l keep touch hy
  have sy := room.outside hy
  rcases (h.sites v).mp hv with rfl|rfl|⟨i,hi,rfl⟩
  · have edge := hit.resolve_left (fun eq => sy 0 (by omega) (.inr (eq.symm ▸ h.first.1)))
    exact ⟨edge.symm,(LongHolePlain.fill pc np h sy edge.symm).symm⟩
  · have edge := hit.resolve_left (fun eq => sy c le_rfl (.inr (eq.symm ▸ h.last)))
    exact ⟨(LongHolePlain.fill pc np h.reverse ((reverseRoom room).outside hy)
      edge.symm).symm,edge.symm⟩
  exact (sy i hi hit).elim

end LongHoleEnd

open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond
  LongHoleCircuit LongHoleRigid LongHoleEnd
set_option maxHeartbeats 2100000

theorem long_hole_gate_miss_forces_common_contacts {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (pc : 3≤c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (np : ¬LongHolePan.HasPan G (c+3))
    {S : Set V} {p : ℕ → V} {a r u : V}
    (bs : LongHoleFork.base G c S) (rm : LongHoleRoom.Room G p S (c-1))
    (hr : r∈S) (l : LongHoleRoom.bad G p r c c) (ga : LongHoleRoom.gate G p (c-1) a)
    (hu : u∈S) (au : G.Adj a u) (no : ¬G.Adj a r) :
    ∃ (R : Set V) (q : ℕ → V) (d e y : V),
      R ⊆ S ∧ R ≠ S ∧ (G.induce R).Connected ∧ LongHoleEnd.minimal G c R ∧
      LongHoleRoom.Room G q R c ∧ y∈R ∧ LongHoleRoom.bad G q y c c ∧
      LongHoleCircuit.Rim G c (LongHoleRigid.sites q d e c) q d e ∧ G.Adj d y ∧ G.Adj e y ∧
      ∀ (H : Set V) (z w : V), LongHoleCircuit.Rim G c H q z w →
        (∃ x∈R, G.Adj z x) →
        ∀ f g h, LongHoleCircuit.Rim G c H f g h →
        ∀ t∈R, LongHoleRoom.bad G f t c c → G.Adj z t ∧ G.Adj w t := by
  obtain ⟨R,sub,pr,⟨conn,q,room,y,hy,ly⟩,sm⟩ := LongHoleEnd.get pc rm hr l ga hu au no
  obtain ⟨e,x,hx,ex,ec,off⟩ := LongHoleEnd.rear pc bs sub pr room hy ly
  obtain ⟨d,v,hv,dv,d0,rest⟩ := LongHoleEnd.rear pc bs sub pr (reverseRoom room) hy
    (reverseBad ly (le_refl c))
  have gd : gate G q c d := by
    refine ⟨by simpa only [LongHoleRoom.back,Nat.sub_self] using d0,?_⟩
    intro i lo hi
    have h := rest (c-i) (by omega)
    rwa [LongHoleRoom.back,show c-(c-i)=i by omega] at h
  have de := LongHoleRoom.cross pc hh room.path gd hv dv room.outside conn hx ex.symm ec off
  have rim : Rim G c (sites q d e c) q d e :=
    ⟨room.path,gd,ec,off,de,fun _ => Iff.rfl⟩
  have hits := LongHoleEnd.both pc hh np sm room rim hv dv rim hy ly
  refine ⟨R,q,d,e,y,sub,pr,conn,sm,room,hy,ly,rim,hits.1,hits.2,?_⟩
  rintro H z w h ⟨x,hx,zx⟩ f g b k t ht lt
  exact LongHoleEnd.both pc hh np sm room h hx zx k ht lt
