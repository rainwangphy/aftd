import AFTD.Prelude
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
# long_hole_unblocked_minimum_matched_vacancies

Topic: graphs   Node: 366c49bbe48d

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Let c be at least three and suppose the finite graph has no hole longer than c+3, no pendant on a hole of length c+3 and no blocked full path. Let S be a minimum full losing region and let T be a minimal region as in LongHoleShadow.Deep, meaning a proper connected component inside S off a path q of c+1 sites, carrying a gapped loss and missing both vertices closing q into a hole of length c+3. Then this hole admits a cyclic numbering under which T avoids the entire closed neighborhood of the hole and contains a loss against c distinct sites of it. For every such loss and every vacant site k, rotate the hole so k is at zero. Some neighbor of the robber defeats the full line of sites 2 through c+1 and sees zero and precisely one of sites 1 and c+2. Every vertex adjacent to T and clear of this full line that sees the opposite site of the pair must be equal or adjacent to the selected site. Thus the edges capped by these replies have a consistent side at every vacancy.
-/

namespace LongHoleShadow
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond
  LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {c : ℕ} {p : ℕ → V} {H S T D : Set V} {a b y : V}
set_option maxHeartbeats 1800000

theorem notEnd (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3)) (un : ¬stopped G c) (bs : base G c S)
    (sm : LongHoleShadow.Min G c S T) (w : Deep G c S D p a b) (dt : D ⊆ T)
    (yd : y∈D) (ly : bad G p y c c) : False := by
  have eq := Set.eq_of_subset_of_ncard_le dt (sm D p a b w)
  have md : LongHoleShadow.Min G c S D := eq.symm ▸ sm
  obtain ⟨u,r,hr,ur,uc,off⟩ := LongHoleShadow.rear pc bs w.reverse
  have gu : gate G p c u := by
    refine ⟨by simpa only [LongHoleRoom.back,Nat.sub_self] using uc,?_⟩
    intro i lo hi
    have h := off (c-i) (by omega)
    rwa [LongHoleRoom.back,show c-(c-i)=i by omega] at h
  exact (LongHoleShadow.exitAt pc hh np un bs w md gu hr ur yd ly).1 rfl

theorem noBlank (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3)) (un : ¬stopped G c)
    (bs : base G c S) (sm : LongHoleShadow.Min G c S T)
    (h : Rim G c H p a b) (ly : bad G p y c c)
    (away : ∀ v∈H, ¬near G y v)
    (keep : HolePacking.sealed G {x | ∀ v∈H, ¬near G x v} T)
    (yt : y∈T) (proper : T ≠ S) (sub : T ⊆ S) : False := by
  have make {q : ℕ → V} {u v : V} {U : Set V} {j : ℕ}
      (k : Rim G c H q u v) (room : Room G q U c) (conn : (G.induce U).Connected)
      (yu : y∈U) (jc : j≤c) (l : bad G q y c j)
      (miss : ∀ z∈U, ¬near G z u ∧ ¬near G z v) :
      Deep G c S U q u v ∧ U ⊆ T := by
    have out : U ⊆ {x | ∀ t∈H, ¬near G x t} := by
      intro z hz t ht
      rcases (k.sites t).mp ht with e|e|⟨i,hi,e⟩
      · exact e.symm ▸ (miss z hz).1
      · exact e.symm ▸ (miss z hz).2
      exact e.symm ▸ room.outside hz i hi
    have ut := LongHoleSquare.sealSubset keep out conn yu yt
    exact ⟨⟨ut.trans sub,fun eq => proper (Set.Subset.antisymm sub (eq ▸ ut)),
      room,conn,⟨y,yu,j,jc,l⟩,⟨k.path,k.first,k.last,k.miss,k.link,fun _ => Iff.rfl⟩,miss⟩,ut⟩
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
    obtain ⟨w,wt⟩ := make shift ⟨shift.path,sw,cw⟩ connW yw (Nat.zero_le c) gap miss
    have rev := reverseBad gap (Nat.zero_le c)
    rw [Nat.sub_zero] at rev
    exact notEnd pc hh np un bs sm w.reverse wt yw rev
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
  obtain ⟨w,ut⟩ := make h room conn yu (le_refl c) ly miss
  exact notEnd pc hh np un bs sm w ut yu ly

end LongHoleShadow
namespace LongHoleShadow
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond
  LongHoleCircuit LongHoleRigid

theorem blankCap {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {c : ℕ} {H : Set V} {p : ℕ → V} {a b x y : V}
    (pc : 3≤c) (np : ¬LongHolePan.HasPan G (c+3)) (h : Rim G c H p a b)
    (ly : bad G p y c c) (xy : near G x y) (out : ∀ v∈H, ¬near G x v)
    (hit : ¬∀ v∈H, ¬near G y v) :
    G.Adj x y ∧ G.Adj y b ∧
      ((G.Adj y a ∧ ¬near G y (p c)) ∨ (G.Adj y (p c) ∧ ¬near G y a)) := by
  have e := xy.resolve_left (fun eq => hit (eq ▸ out))
  have edge (v : V) (hv : v∈H) (yv : near G y v) : G.Adj y v :=
    yv.resolve_left (fun eq => out v hv (eq ▸ xy))
  have ha := (h.sites a).mpr (.inl rfl)
  have hb := (h.sites b).mpr (.inr (.inl rfl))
  have hp (i : ℕ) (hi : i≤c) := (h.sites (p i)).mpr (.inr (.inr ⟨i,hi,rfl⟩))
  have off (i : ℕ) (hi : i<c) : ¬near G y (p i) := by
    intro nearSite
    apply ly
    apply Op606Rotation.covered_win
    refine ⟨⟨i,hi⟩,flip ?_⟩
    simpa only [LongHoleRoom.roster,LongHoleRoom.pos,if_pos hi] using nearSite
  refine ⟨e,?_⟩
  by_cases lastSite : near G y (p c)
  · have yc := edge _ (hp c le_rfl) lastSite
    have miss : ¬near G y a := by
      intro ya
      have alt : Rim G c (sites p a y c) p a y :=
        ⟨h.path,h.first,yc,off,(edge a ha ya).symm,fun _ => Iff.rfl⟩
      have sx : x∈safe G (LongHoleRoom.back p c) c :=
        fun i _ => out _ (hp (c-i) (by omega))
      exact out a ha (.inr (LongHolePlain.fill pc np alt.reverse sx e.symm))
    have byEdge := LongHolePlain.headLink pc np h.reverse (endGate yc off)
      (fun ya => miss (.inr ya))
    exact ⟨byEdge.symm,.inr ⟨yc,miss⟩⟩
  have sy : y∈safe G p c := by
    intro i hi
    rcases lt_or_eq_of_le hi with lt|rfl
    · exact off i lt
    exact lastSite
  have ya : G.Adj y a := by
    by_contra no
    have yb : G.Adj y b := by
      by_contra nb
      apply hit
      intro v hv
      rcases (h.sites v).mp hv with rfl|rfl|⟨i,hi,rfl⟩
      · exact fun yv => no (edge _ ha yv)
      · exact fun yv => nb (edge _ hb yv)
      exact sy i hi
    exact no (LongHolePlain.fill pc np h.reverse (fun i _ => sy (c-i) (by omega)) yb.symm)
  exact ⟨LongHolePlain.fill pc np h sy ya.symm,.inl ⟨ya,lastSite⟩⟩

end LongHoleShadow
namespace LongHoleShadow
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond
  LongHoleCircuit LongHoleRigid
set_option maxHeartbeats 1500000

theorem uniqueSide {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {c : ℕ} {p : ℕ → V} {H T : Set V} {a b x y u v : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (h : Rim G c H p a b)
    (conn : (G.induce T).Connected) (clear : ∀ x∈T, ∀ v∈H, ¬near G x v)
    (hx : x∈T) (hy : y∈T) (xu : G.Adj x u) (yv : G.Adj y v)
    (ua : G.Adj u a) (uc : ¬near G u (p c)) (vc : G.Adj v (p c)) (va : ¬near G v a)
    (su : u∈safe G p (c-1)) (sv : v∈safe G p (c-1)) : False := by
  have st : T ⊆ safe G p c := by
    intro z hz i hi
    exact clear z hz (p i) ((h.sites _).mpr (.inr (.inr ⟨i,hi,rfl⟩)))
  have full : u∈safe G p c := by
    intro i hi
    rcases lt_or_eq_of_le hi with lt|rfl
    · exact su i (by omega)
    exact uc
  obtain ⟨U,hu,sub,cl,cu⟩ := HolePacking.region full G
  have xU : x∈U := cl _ hu _ (st hx) xu.symm
  have yU : y∈U := LongHoleSquare.sealSubset cl st conn hx xU hy
  have av := LongHoleRoom.cross pc hh h.path h.first hu ua.symm sub cu yU yv vc
    (fun i hi => sv i (by omega))
  exact va (.inr av.symm)

end LongHoleShadow
namespace LongHoleShadow
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond
  LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} {c : ℕ} {p : ℕ → V} {S T H : Set V}
    {a b x : V}
set_option maxHeartbeats 1600000

theorem Deep.cycle (pc : 3≤c) (w : Deep G c S T p a b) :
    ∃ (f : SimpleGraph.cycleGraph (c+3) ↪g G),
      Set.range f = sites p a b c ∧ ∃ x∈T, ∃ s : Fin c → Fin (c+3),
        Function.Injective s ∧ ¬CopsCanWinFrom G c (fun i => f (s i)) x := by
  have h := w.rim
  have path : Path G (front a p) (c+1) := by
    rcases h.path.push h.first.1 (by omega : 0<c) h.first.2 with t|⟨i,lo,hi,_⟩
    · exact t
    omega
  have miss (i) (lo : 1 ≤ i) (hi : i<c+1) : ¬near G b (front a p i) := by
    obtain _|i := i
    · omega
    exact h.miss i (by omega)
  obtain ⟨f,hf⟩ := path.loop (x:=b) (show G.Adj b (front a p 0) from h.link.symm)
    (by omega : 2≤c+1) le_rfl h.last miss
  obtain ⟨z,hz,j,jc,l⟩ := w.loss
  let s (i : Fin c) : Fin (c+3) := ⟨pos j i.val+2,by unfold pos; split <;> omega⟩
  refine ⟨f,?_,z,hz,s,?_,?_⟩
  · ext v
    rw [h.sites]
    constructor
    · rintro ⟨i,rfl⟩
      rw [hf]
      obtain ⟨_|(_|k),hi⟩ := i
      · exact .inr (.inl rfl)
      · exact .inl rfl
      exact .inr (.inr ⟨k,by omega,rfl⟩)
    rintro (rfl|rfl|⟨k,hk,rfl⟩)
    · exact ⟨⟨1,by omega⟩,hf _⟩
    · exact ⟨⟨0,by omega⟩,hf _⟩
    exact ⟨⟨k+2,by omega⟩,hf _⟩
  · intro i k eq
    have e := congrArg Fin.val eq
    dsimp only [s,pos] at e
    apply Fin.ext
    split_ifs at e <;> omega
  have eq : (fun i => f (s i)) = LongHoleRoom.roster c j p := by
    funext i
    exact hf (s i)
  rw [eq]
  exact l

theorem Deep.clear (w : Deep G c S T p a b) (x) (hx : x∈T) :
    ∀ v∈sites p a b c, ¬near G x v := by
  intro v hv
  rcases (w.rim.sites v).mp hv with rfl|rfl|⟨i,hi,rfl⟩
  · exact (w.away x hx).1
  · exact (w.away x hx).2
  exact w.room.outside hx i hi

theorem Deep.keep (w : Deep G c S T p a b) :
    HolePacking.sealed G {x | ∀ v∈sites p a b c, ¬near G x v} T := by
  intro x hx y hy e
  exact w.room.closed x hx y (fun i hi => hy _ ((w.rim.sites _).mpr
    (.inr (.inr ⟨i,hi,rfl⟩)))) e

end LongHoleShadow

namespace LongHoleShadow
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond
  LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {c : ℕ} {p : ℕ → V} {S T H : Set V} {a b x : V}
set_option maxHeartbeats 1500000

theorem capSite (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (np : ¬LongHolePan.HasPan G (c+3)) (un : ¬stopped G c) (bs : base G c S)
    (sm : LongHoleShadow.Min G c S T)
    (h : Rim G c H p a b) (clear : ∀ x∈T, ∀ v∈H, ¬near G x v)
    (keep : HolePacking.sealed G {x | ∀ v∈H, ¬near G x v} T)
    (conn : (G.induce T).Connected) (proper : T ≠ S) (sub : T ⊆ S)
    (xt : x∈T) {y : V} (xy : near G x y) (ly : bad G p y c c) :
    G.Adj x y ∧ G.Adj y b ∧ ∃ d e,
      ((d = a ∧ e = p c) ∨ (d = p c ∧ e = a)) ∧
      G.Adj y d ∧ ¬near G y e ∧
      ∀ t∈T, ∀ z, G.Adj t z → z∈safe G p (c-1) → G.Adj z e → near G z d := by
  have hit : ¬∀ v∈H, ¬near G y v := by
    intro off
    have yt := xy.elim (fun eq => eq ▸ xt) (fun e => keep _ xt _ off e)
    exact noBlank pc hh np un bs sm h ly off keep yt proper sub
  have sy : y∈safe G p (c-1) := by
    intro i hi touch
    have lt : i<c := by omega
    apply ly
    refine Op606Rotation.covered_win ⟨⟨i,lt⟩,flip ?_⟩
    simpa only [LongHoleRoom.roster,pos,if_pos lt] using touch
  obtain ⟨edge,yb,r⟩ := blankCap pc np h ly xy (clear x xt) hit
  refine ⟨edge,yb,?_⟩
  rcases r with ⟨ya,yc⟩|⟨yc,ya⟩
  · refine ⟨a,p c,.inl ⟨rfl,rfl⟩,ya,yc,?_⟩
    intro t ht z tz sz zc
    exact Classical.byContradiction fun za =>
      uniqueSide pc hh h conn clear xt ht edge tz ya yc zc za sy sz
  refine ⟨p c,a,.inr ⟨rfl,rfl⟩,yc,ya,?_⟩
  intro t ht z tz sz za
  exact Classical.byContradiction fun zc =>
    uniqueSide pc hh h conn clear ht xt tz edge za zc yc ya sz sy

end LongHoleShadow

open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond
  LongHoleCircuit LongHoleRigid
set_option maxHeartbeats 2000000

theorem long_hole_unblocked_minimum_matched_vacancies {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (pc : 3≤c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (un : ¬LongHoleFork.stopped G c)
    (np : ¬LongHolePan.HasPan G (c+3))
    {S T : Set V} {q₀ : ℕ → V} {d₀ e₀ : V}
    (bs : LongHoleFork.base G c S)
    (w : LongHoleShadow.Deep G c S T q₀ d₀ e₀)
    (sm : LongHoleShadow.Min G c S T) :
    ∃ f : SimpleGraph.cycleGraph (c+3) ↪g G,
      Set.range f = LongHoleRigid.sites q₀ d₀ e₀ c ∧
      (∀ t∈T, ∀ i, ¬LongHoleTrace.near G t (f i)) ∧
      (∃ x∈T, ∃ s : Fin c → Fin (c+3), Function.Injective s ∧
        ¬CopsCanWinFrom G c (fun i => f (s i)) x) ∧
      ∀ x∈T, ∀ s : Fin c → Fin (c+3), Function.Injective s →
        ¬CopsCanWinFrom G c (fun i => f (s i)) x →
        ∀ k, k∉Set.range s →
          let F := Op606Rotation.turn f k
          let q := LongHoleCircuit.arc F
          ∃ y, LongHoleRoom.bad G q y c c ∧ G.Adj x y ∧ G.Adj y (F 0) ∧ ∃ d e,
            ((d = F 1 ∧ e = q c) ∨ (d = q c ∧ e = F 1)) ∧
            G.Adj y d ∧ ¬LongHoleTrace.near G y e ∧
            ∀ t∈T, ∀ z, G.Adj t z → z∈LongHoleRoom.safe G q (c-1) →
              G.Adj z e → LongHoleTrace.near G z d := by
  obtain ⟨f,ran,ex⟩ := w.cycle pc
  refine ⟨f,ran,fun t ht i => w.clear t ht _ (ran ▸
    (show f i∈Set.range f from ⟨i,rfl⟩)),ex,?_⟩
  intro x xt s hs loss k off
  let F := Op606Rotation.turn f k
  let q := fun i => s i - k
  have hq : Function.Injective q := by
    intro i j eq
    apply hs
    have r' := congrArg (fun t => t+k) eq
    simpa only [q,sub_add_cancel] using r'
  have oq (i) : q i ≠ 0 := fun eq => off ⟨i,sub_eq_zero.mp eq⟩
  have loss' : ¬CopsCanWinFrom G c (fun i => F (q i)) x := by
    change ¬CopsCanWinFrom G c (fun i => f (s i-k+k)) x
    simpa only [sub_add_cancel] using loss
  obtain ⟨y,xy,ly⟩ := LongHoleTriple.lineUp pc F q hq oq loss'
  have h := frame pc F
  have ran' : Set.range F=Set.range f := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i+k,rfl⟩
    rintro ⟨i,rfl⟩
    exact ⟨i-k,by change f (i-k+k)=f i; rw [sub_add_cancel]⟩
  rw [ran',ran] at h
  exact ⟨y,ly,LongHoleShadow.capSite pc hh np un bs sm h w.clear w.keep w.conn
    w.proper w.sub xt xy ly⟩
