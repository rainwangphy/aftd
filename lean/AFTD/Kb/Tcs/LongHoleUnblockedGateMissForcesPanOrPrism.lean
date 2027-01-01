import AFTD.Prelude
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
# long_hole_unblocked_gate_miss_forces_pan_or_prism

Topic: graphs   Node: b35d32acc08d

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Let c be at least three. Suppose a finite graph has no induced cycle longer than c+3 and no blocked full path. Let S be a connected minimum full losing region off a path p on c sites. A full loser in S against p misses a vertex a that sees just the first site of p and has a neighbor in S. Then either some induced cycle of length c+3 has an outside vertex adjacent to exactly one cycle site, or a path of c edges has two pairs of closing vertices giving such cycles, with both corresponding closing vertices adjacent and both crossed edges absent. This is an induced prism with connecting paths of lengths c, one and one.
-/

namespace LongHolePlain
open LongHoleTrace LongHoleRoom LongHolePair LongHoleCircuit
variable {V : Type*} {G : SimpleGraph V} {c : ℕ} {H : Set V} {p : ℕ → V} {a b x : V}
set_option maxHeartbeats 1200000

theorem second (pc : 3≤c) (np : ¬LongHolePan.HasPan G (c+3))
    (h : Rim G c H p a b) (u : V) (hu : u∈H) (xu : G.Adj x u) :
    ∃ v∈H, v≠u ∧ G.Adj x v := by
  by_contra none
  have path : Path G (front a p) (c+1) := by
    rcases h.path.push h.first.1 (by omega : 0<c) h.first.2 with w|⟨i,lo,hi,_⟩
    · exact w
    omega
  have miss (i) (lo : 1 ≤ i) (hi : i<c+1) : ¬near G b (front a p i) := by
    obtain _|i := i
    · omega
    exact h.miss i (by omega)
  obtain ⟨f,hf⟩ := path.loop (x:=b) (show G.Adj b (front a p 0) from h.link.symm)
    (by omega : 2≤c+1) le_rfl h.last miss
  have inside (i) : f i∈H := by
    rw [hf,h.sites]
    obtain ⟨_|(_|k),hi⟩ := i
    · exact .inr (.inl rfl)
    · exact .inl rfl
    exact .inr (.inr ⟨k,by omega,rfl⟩)
  obtain ⟨j,ej⟩ : ∃ j, f j = u := by
    rcases (h.sites u).mp hu with e|e|⟨k,hk,e⟩
    · exact ⟨⟨1,by omega⟩,(hf _).trans e.symm⟩
    · exact ⟨⟨0,by omega⟩,(hf _).trans e.symm⟩
    exact ⟨⟨k+2,by omega⟩,(hf _).trans e.symm⟩
  have only (i) (e : G.Adj x (f i)) : i=j := by
    apply f.injective
    rw [ej]
    exact Classical.byContradiction (fun ne => none ⟨f i,inside i,ne,e⟩)
  apply np
  refine ⟨f,x,j,fun i => ⟨?_,⟨only i,?_⟩⟩⟩
  · intro hi
    let l : Fin (c+1+2) := ⟨if i.val=0 then c+2 else i.val-1,by split <;> omega⟩
    let r : Fin (c+1+2) := ⟨if i.val=c+2 then 0 else i.val+1,by split <;> omega⟩
    have left : G.Adj x (f l) := by
      rw [hi,f.map_rel_iff,Op606Canonical.cycle_nat]
      simp only [l,ne_eq,Fin.ext_iff]
      split_ifs <;> omega
    have right : G.Adj x (f r) := by
      rw [hi,f.map_rel_iff,Op606Canonical.cycle_nat]
      simp only [r,ne_eq,Fin.ext_iff]
      split_ifs <;> omega
    have e := congrArg Fin.val ((only l left).trans (only r right).symm)
    dsimp only [l,r] at e
    split_ifs at e <;> omega
  · intro e
    rwa [e,ej]

end LongHolePlain

namespace LongHolePlain
open LongHoleTrace LongHoleRoom LongHolePair LongHoleFork
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {p : ℕ → V} {c : ℕ} {S : Set V} {a r u : V}
set_option maxHeartbeats 1500000

theorem choose (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (bs : base G c S) (rm : Room G p S (c-1)) (hr : r∈S)
    (l : bad G p r c c) (ga : gate G p (c-1) a) (hu : u∈S) (au : G.Adj a u)
    (no : ¬G.Adj a r) :
    ∃ (q : ℕ → V) (T : Set V) (d b w : V), Branch G c S T q d ∧ r∈T ∧
      bad G q r c c ∧ rearDoor G c q d b ∧ w∈T ∧ G.Adj b w ∧ G.Adj b r := by
  classical
  have make (q : ℕ → V) (d w : V) (rq : Room G q S (c-1))
      (loss : bad G q r c c) (gd : gate G q (c-1) d) (hw : w∈S)
      (dw : G.Adj d w) (miss : ¬G.Adj d r) :
      ∃ T, r∈T ∧ Branch G c S T q d := by
    have off : ¬near G r d := by
      rintro (eq|ed)
      · exact rq.outside hr 0 (by omega) (.inr (eq.symm ▸ gd.1))
      · exact miss ed.symm
    have k : bad G (front d q) r c 0 := by
      have eq : LongHoleRoom.roster c 0 (front d q) = LongHoleRoom.roster c c q := by
        funext i
        unfold LongHoleRoom.roster pos
        rw [if_neg (by omega),if_pos i.isLt]
        rfl
      unfold bad
      rwa [eq]
    exact getBranch pc rq gd hw dw hr (extendSafe pc (rq.outside hr) off) (Nat.zero_le c) k
  obtain ⟨T,rt,hT⟩ := make p a u rm l ga hu au no
  let P (n : ℕ) := ∃ (q : ℕ → V) (U : Set V) (d : V),
    Branch G c S U q d ∧ r∈U ∧ bad G q r c c ∧ U.ncard = n
  have ex : ∃ n, P n := ⟨_,p,T,a,hT,rt,l,rfl⟩
  obtain ⟨q,U,d,t,ru,loss,eq⟩ := Nat.find_spec ex
  obtain ⟨b,w,bq,hw,bw⟩ := opposite pc bs t
  refine ⟨q,U,d,b,w,t,ru,loss,bq,hw,bw,?_⟩
  by_contra miss
  have rl := LongHoleSquare.turn loss
  obtain ⟨W,rw',br⟩ := make (LongHoleRoom.back q (c-1)) b w (reverseRoom t.parent)
    rl (bq.gateBack pc) (t.sub hw) bw miss
  have sub := LongHoleSquare.sealSubset (holdBoundary pc hh t bq hw bw)
    br.room.outside br.conn rw' ru
  have le : U.ncard ≤ W.ncard := eq.le.trans (Nat.find_min' ex ⟨_,W,b,br,rw',rl,rfl⟩)
  have eq' := Set.eq_of_subset_of_ncard_le sub le
  exact br.room.outside (show w∈W from eq'.symm ▸ hw) 0 (by omega) (.inr bw.symm)

end LongHolePlain
namespace LongHolePlain
open LongHoleTrace LongHoleRoom LongHolePair LongHoleCircuit LongHoleFork LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} {c : ℕ} {p : ℕ → V} {S T H : Set V}
    {a b x r u v w d : V}
set_option maxHeartbeats 1300000

theorem fill (pc : 3≤c) (np : ¬LongHolePan.HasPan G (c+3))
    (h : Rim G c H p a b) (s : x∈safe G p c) (ax : G.Adj a x) : G.Adj x b := by
  obtain ⟨v,hv,ne,e⟩ := second pc np h a ((h.sites a).mpr (.inl rfl)) ax.symm
  rcases (h.sites v).mp hv with eq|eq|⟨i,hi,rfl⟩
  · exact (ne eq).elim
  · rwa [← eq]
  exact (s i hi (.inr e)).elim


def prism (G : SimpleGraph V) (c : ℕ) : Prop :=
  ∃ (p : ℕ → V) (a b u v : V),
    Rim G c (sites p a b c) p a b ∧ Rim G c (sites p u v c) p u v ∧
    G.Adj a u ∧ G.Adj b v ∧ ¬G.Adj a v ∧ ¬G.Adj u b

theorem headLink (pc : 3≤c) (np : ¬LongHolePan.HasPan G (c+3))
    (h : Rim G c H p a b) (g : gate G p c u) (e : ¬G.Adj u b) : G.Adj a u := by
  obtain ⟨v,hv,ne,uv⟩ := second pc np h (p 0)
    ((h.sites _).mpr (.inr (.inr ⟨0,by omega,rfl⟩))) g.1
  rcases (h.sites v).mp hv with eq|eq|⟨i,hi,rfl⟩
  · exact eq ▸ uv.symm
  · exact (e (eq ▸ uv)).elim
  exact (g.2 i (Nat.pos_of_ne_zero (fun w => ne (congrArg p w))) hi (.inr uv)).elim

theorem meet [Fintype V] (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3)) (nf : ¬prism G c)
    (h : Rim G c H p a b) {K : Set V} (k : Rim G c K p u v)
    (s : x∈safe G p c) (ux : G.Adj u x) : G.Adj u b := by
  by_contra no
  have xv := fill pc np k s ux
  have xb : ¬G.Adj x b := fun e =>
    no (LongHoleCross.through pc hh h.path s k.first ux e.symm h.last h.miss)
  have av : ¬G.Adj a v := by
    intro hit
    have alt : Rim G c (sites p a v c) p a v :=
      ⟨h.path,h.first,k.last,k.miss,hit,fun _ => Iff.rfl⟩
    have xa := fill pc np alt.reverse (fun i hi => s (c-i) (by omega)) xv.symm
    exact xb (fill pc np h s xa.symm)
  have au := headLink pc np h k.first no
  have bv := headLink pc np h.reverse k.reverse.first (fun e => av e.symm)
  exact nf ⟨p,a,b,u,v,⟨h.path,h.first,h.last,h.miss,h.link,fun _ => Iff.rfl⟩,
    ⟨k.path,k.first,k.last,k.miss,k.link,fun _ => Iff.rfl⟩,au,bv,av,no⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem oldRim (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (cs : (G.induce S).Connected) (t : Branch G c S T p a)
    (bq : rearDoor G c p a b) (hw : w∈T) (bw : G.Adj b w) :
    ∃ v, Rim G c (sites (front b (LongHoleRoom.back p (c-1))) v a c)
      (front b (LongHoleRoom.back p (c-1))) v a := by
  obtain ⟨x,hx,v,hv,vx,out⟩ : ∃ x∈T, ∃ v∈S, G.Adj v x ∧ v∉T := by
    by_contra no
    have cl : HolePacking.sealed G S T := by
      intro z hz y hy zy
      exact Classical.byContradiction (fun o => no ⟨z,hz,y,hy,zy.symm,o⟩)
    exact t.proper (Set.Subset.antisymm t.sub
      (LongHoleSquare.sealSubset cl Set.Subset.rfl cs (t.sub hw) hw))
  obtain ⟨av,bv⟩ := wall pc hh t bq hw bw hx hv vx out
  let q := LongHoleRoom.back p (c-1)
  have rr := reverseRoom t.parent
  have gv : gate G (front b q) c v := by
    refine ⟨bv.symm,?_⟩
    rintro (_|i) lo hi
    · omega
    exact rr.outside hv i (by omega)
  refine ⟨v,pushPath pc rr.path (bq.gateBack pc),gv,?_,?_,av.symm,fun _ => Iff.rfl⟩
  · rw [show c=(c-1)+1 by omega]
    change G.Adj a (p (c-1-(c-1)))
    simpa only [Nat.sub_self] using t.door.1
  rintro (_|i) hi
  · exact fun e => bq.2 0 (by omega) (flip e)
  exact t.door.2 (c-1-i) (by omega) (by omega)

end LongHolePlain

open LongHoleTrace LongHoleRoom LongHolePair LongHoleCircuit LongHoleFork LongHoleRigid

theorem long_hole_unblocked_gate_miss_forces_pan_or_prism {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (pc : 3≤c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (un : ¬LongHoleFork.stopped G c)
    {S : Set V} {p : ℕ → V} {a r u : V}
    (bs : LongHoleFork.base G c S) (cs : (G.induce S).Connected) (rm : LongHoleRoom.Room G p S (c-1))
    (hr : r∈S) (l : LongHoleRoom.bad G p r c c) (ga : LongHoleRoom.gate G p (c-1) a)
    (hu : u∈S) (au : G.Adj a u) (no : ¬G.Adj a r) :
    LongHolePan.HasPan G (c+3) ∨ (∃ (p : ℕ → V) (a b u v : V),
      LongHoleCircuit.Rim G c (LongHoleRigid.sites p a b c) p a b ∧
      LongHoleCircuit.Rim G c (LongHoleRigid.sites p u v c) p u v ∧
      G.Adj a u ∧ G.Adj b v ∧ ¬G.Adj a v ∧ ¬G.Adj u b) := by
  apply Classical.byContradiction
  intro nb
  have badCase := not_or.mp nb
  obtain ⟨p',T,d,b,w,t,rt,k,bq,wt,bw,br⟩ :=
    LongHolePlain.choose pc hh bs rm hr l ga hu au no
  obtain ⟨v,h⟩ := LongHolePlain.oldRim pc hh cs t bq wt bw
  have rr := reverseRoom t.parent
  have gb := bq.gateBack pc
  obtain ⟨z,j,zr,sz,jc,lz⟩ := fromFull pc un rr.path gb (rr.outside hr)
    (LongHoleSquare.turn k)
  have rz := (zr.resolve_left (fun eq => sz 0 (by omega) (.inr (eq.symm ▸ br.symm)))).symm
  have zs := rr.closed _ hr _ (dropSafe pc sz) rz
  obtain ⟨U,hz,g⟩ := getBranch pc rr gb hr br zs sz jc lz
  obtain ⟨e,m,door,hm,em⟩ := LongHoleFork.opposite pc bs g
  have er := (wall pc hh g door hm em hz hr rz (fun ru =>
    g.room.outside ru 0 (by omega) (.inr br.symm))).2
  have gr : gate G (front b (LongHoleRoom.back p' (c-1))) c r := by
    refine ⟨br.symm,?_⟩
    rintro (_|i) lo hi
    · omega
    exact rr.outside hr i (by omega)
  have h' : Rim G c (sites (front b (LongHoleRoom.back p' (c-1))) r e c)
      (front b (LongHoleRoom.back p' (c-1))) r e :=
    ⟨h.path,gr,door.1,door.2,er.symm,fun _ => Iff.rfl⟩
  exact t.room.outside rt 0 (by omega)
    (.inr (LongHolePlain.meet pc hh badCase.1 badCase.2 h h' sz rz))
