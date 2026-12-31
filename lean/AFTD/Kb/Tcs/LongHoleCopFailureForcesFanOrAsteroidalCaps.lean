import AFTD.Prelude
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
# long_hole_cop_failure_forces_fan_or_asteroidal_caps

Topic: graphs   Node: 228184cab1c4

Provenance: original. Related work: OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 for cutoffs at least seven. Uses the induced path pursuit of OP-606 and the minimum region in long_hole_cop_loss_forces_high_degree_in_same_component.

For every integer c at least three, suppose a finite connected simple graph with no induced cycle longer than c+3 requires more than c cops. Then one of two configurations must occur. The first is an induced path indexed 0 through c+1 whose first vertex has degree at least c+2 and for each index j from 2 through c+1 some vertex off the path sees exactly sites 0 and j on it. The second is an asteroidal triple of vertices of degree at least c+2. This means that each pair is joined by a connected set avoiding the closed neighborhood of the third. Each member v has an induced cycle of length c+3, indexed 0 through c+2 in order, on which its only neighbors are 0 and 1, with v outside the cycle. A neighbor of v sees 2, misses 1 and sees at least one of 0 and c+2. A neighbor of v also sees c+2, misses 0 and sees at least one of 1 and 2. The two neighbors can coincide. The cycles can depend on v.
-/

namespace LongHoleShape
open LongHoleRoom LongHoleTrace LongHolePair LongHoleFork LongHoleBeyond
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V}
    {c j : ℕ} {a b r : V}
set_option maxHeartbeats 1600000

def fan (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (c : ℕ) : Prop :=
  ∃ f : SimpleGraph.pathGraph (c+2) ↪g G,
    c+2 ≤ G.degree (f ⟨0,by omega⟩) ∧
    ∀ j : Fin (c+2), 2 ≤ j.val → ∃ x, (∀ i, x≠f i) ∧
        ∀ i : Fin (c+2), G.Adj x (f i) ↔ i.val=0 ∨ i=j

def double (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (c : ℕ) (v : V) : Prop :=
  c+2 ≤ G.degree v ∧
    ∃ f : SimpleGraph.cycleGraph (c+3) ↪g G,
      (∀ i, v ≠ f i ∧ (G.Adj v (f i) ↔ i.val=0 ∨ i.val=1)) ∧
      (∃ x, G.Adj x v ∧ G.Adj x (f ⟨2,by omega⟩) ∧ ¬G.Adj x (f ⟨1,by omega⟩) ∧
        (G.Adj x (f ⟨0,by omega⟩) ∨ G.Adj x (f ⟨c+2,by omega⟩))) ∧
      (∃ y, G.Adj y v ∧ G.Adj y (f ⟨c+2,by omega⟩) ∧ ¬G.Adj y (f ⟨0,by omega⟩) ∧
        (G.Adj y (f ⟨1,by omega⟩) ∨ G.Adj y (f ⟨2,by omega⟩)))

variable [Fintype V] [DecidableRel G.Adj]

theorem getFan (pc : 3≤ c) (s : stopped G c) : fan G c := by
  obtain ⟨p,r,a,h,ga,ar,hr,l,blk⟩ := s
  have path := pushPath pc h ga
  have off (i) (li : i< c) := hr i (by omega)
  have hi := LongHoleLocal.fullHigh pc h.walk path ar off l blk
  have long : Path G (front r (front a p)) (c+1) := by
    have m (i) (li : 1 ≤ i) (ui : i≤ c) : ¬near G r (front a p i) := by
      obtain _|i := i
      · omega
      exact off i (by omega)
    rcases path.push (x:=r) (show G.Adj r (front a p 0) from ar.symm)
        (by omega : 0< c) m with u|⟨i,lt,le,_⟩
    · exact u
    omega
  obtain ⟨f,hf⟩ := LongHoleSquare.pathEmbed (c:=c+2) (by omega) long
  refine ⟨f,?_,?_⟩
  · rw [hf]
    exact hi.1
  intro j lo
  let k := j.val-2
  obtain ⟨x,xr,xk,xa,_,miss⟩ :=
    LongHoleSquare.postReply pc h.walk path ar off l blk k (by unfold k; omega)
  refine ⟨x,?_,?_⟩
  · intro i
    rw [hf]
    obtain ⟨_|(_|i),lim⟩ := i
    · exact xr.ne
    · exact fun eq => xa (.inl eq)
    change x≠p i
    by_cases eq : i=k
    · exact eq.symm ▸ xk.ne
    exact fun e => miss i (by omega) eq (.inl e)
  intro i
  rw [hf]
  obtain ⟨_|(_|i),lim⟩ := i
  · exact iff_of_true xr (.inl rfl)
  · exact iff_of_false (fun e => xa (.inr e)) (by simp [Fin.ext_iff]; omega)
  change G.Adj x (p i) ↔ _
  rw [Fin.ext_iff]
  constructor
  · intro e
    have eq : i=k := by
      by_contra ne
      exact miss i (by omega) ne (.inr e)
    right
    dsimp
    unfold k at eq
    omega
  intro w
  have eq : i=k := by dsimp at w; unfold k; omega
  rwa [eq]

theorem wing (pc : 3≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (h : Path G p c) (hr : r∈safe G p c) (pj : 0< j) (jc : j< c)
    (l : bad G p r c j) (ga : gate G p c a)
    (bc : G.Adj b (p c)) (off : ∀ i, i< c → ¬near G b (p i))
    (ar : G.Adj a r) (br : G.Adj b r) (bl : block G p c a r) :
    ∃ x, G.Adj x r ∧ G.Adj x (p 0) ∧ ¬G.Adj x a ∧ (G.Adj x b ∨ G.Adj x (p c)) := by
  obtain ⟨x,xr,xp,xa,miss⟩ := LongHoleRoom.force pc h ga ar l jc.le bl 0 pj
  refine ⟨x,xr,xp,fun e => xa (.inr e),?_⟩
  by_cases xc : G.Adj x (p c)
  · exact .inr xc
  have gx : gate G p c x := by
    refine ⟨xp,?_⟩
    intro i lo hi hit
    by_cases eq : i=c
    · subst i
      exact xc (hit.resolve_left (fun z => hr c le_rfl (.inr (z ▸ xr.symm))))
    exact miss i (by omega) (by omega) hit
  have sub : ({r} : Set V) ⊆ safe G p c := Set.singleton_subset_iff.mpr hr
  have conn : (G.induce ({r} : Set V)).Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨r,rfl⟩,?_⟩
    intro v
    have eq : v=⟨r,rfl⟩ := Subtype.ext (show v.val=r from v.property)
    rw [eq]
  exact .inl (LongHoleRoom.cross pc hh h gx (Set.mem_singleton r) xr sub conn
    (Set.mem_singleton r) br.symm bc off)

theorem getDouble (pc : 3≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (v : charged G c r) :
    double G c r := by
  obtain ⟨hi,p,a,b,j,h,hr,pj,jc,l,ga,gb,ar,br,ab,_,_,bl,rr⟩ := v
  have bc : G.Adj b (p c) := by simpa only [LongHoleRoom.back,Nat.sub_zero] using gb.1
  have off (i) (li : i< c) : ¬near G b (p i) := by
    have t := gb.2 (c-i) (by omega) (by omega)
    rwa [LongHoleRoom.back,show c-(c-i)=i by omega] at t
  have path : Path G (front a p) (c+1) := by
    rcases h.push ga.1 (by omega : 0< c) ga.2 with u|⟨i,lt,le,_⟩
    · exact u
    omega
  have miss (i) (li : 1 ≤ i) (hi : i< c+1) : ¬near G b (front a p i) := by
    obtain _|i := i
    · omega
    exact off i (by omega)
  obtain ⟨f,hf⟩ := path.loop (x:=b) (show G.Adj b (front a p 0) from ab.symm)
    (by omega : 2 ≤ c+1) le_rfl bc miss
  refine ⟨hi,f,?_,?_,?_⟩
  · intro i
    rw [hf]
    obtain ⟨_|(_|i),lim⟩ := i
    · exact ⟨br.ne.symm,iff_of_true br.symm (.inl rfl)⟩
    · exact ⟨ar.ne.symm,iff_of_true ar.symm (.inr rfl)⟩
    have m := hr i (by omega)
    exact ⟨fun eq => m (.inl eq),iff_of_false (fun e => m (.inr e)) (by dsimp; omega)⟩
  · simp only [hf]
    exact wing pc hh h hr pj jc l ga bc off ar br bl
  have rm : Room G p (safe G p c) c := ⟨h,Set.Subset.rfl,fun _ _ _ hy _ => hy⟩
  have rev := reverseRoom rm
  have ac : G.Adj a (LongHoleRoom.back p c c) := by simpa [LongHoleRoom.back] using ga.1
  have af (i) (li : i< c) : ¬near G a (LongHoleRoom.back p c i) :=
    ga.2 (c-i) (by omega) (by omega)
  have z := wing pc hh rev.path (rev.outside hr) (j:=c-j) (by omega) (by omega)
    (reverseBad l jc.le) gb ac af br ar rr
  rw [LongHoleRoom.back,LongHoleRoom.back,Nat.sub_self,Nat.sub_zero] at z
  simp only [hf]
  exact z
end LongHoleShape

theorem long_hole_cop_failure_forces_fan_or_asteroidal_caps {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (c : ℕ) (pc : 3 ≤ c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (hl : ¬HasCopWinStrategy G c) :
    (∃ f : SimpleGraph.pathGraph (c+2) ↪g G,
      c+2 ≤ G.degree (f ⟨0,by omega⟩) ∧
      ∀ j : Fin (c+2), 2 ≤ j.val → ∃ x, (∀ i, x≠f i) ∧
        ∀ i : Fin (c+2), G.Adj x (f i) ↔ i.val=0 ∨ i=j) ∨
    (∃ x y z : V,
      (∀ v, v=x ∨ v=y ∨ v=z → c+2 ≤ G.degree v ∧
        ∃ f : SimpleGraph.cycleGraph (c+3) ↪g G,
          (∀ i, v ≠ f i ∧ (G.Adj v (f i) ↔ i.val=0 ∨ i.val=1)) ∧
          (∃ d, G.Adj d v ∧ G.Adj d (f ⟨2,by omega⟩) ∧ ¬G.Adj d (f ⟨1,by omega⟩) ∧
            (G.Adj d (f ⟨0,by omega⟩) ∨ G.Adj d (f ⟨c+2,by omega⟩))) ∧
          (∃ e, G.Adj e v ∧ G.Adj e (f ⟨c+2,by omega⟩) ∧ ¬G.Adj e (f ⟨0,by omega⟩) ∧
            (G.Adj e (f ⟨1,by omega⟩) ∨ G.Adj e (f ⟨2,by omega⟩)))) ∧
      (∃ S : Set V, y∈S ∧ z∈S ∧ (G.induce S).Connected ∧ ∀ u∈S, u≠x ∧ ¬G.Adj u x) ∧
      (∃ S : Set V, x∈S ∧ z∈S ∧ (G.induce S).Connected ∧ ∀ u∈S, u≠y ∧ ¬G.Adj u y) ∧
      (∃ S : Set V, x∈S ∧ y∈S ∧ (G.induce S).Connected ∧ ∀ u∈S, u≠z ∧ ¬G.Adj u z)) := by
  by_cases s : LongHoleFork.stopped G c
  · exact .inl (LongHoleShape.getFan pc s)
  obtain ⟨x,y,z,hx,hy,hz,t,u,w⟩ := long_hole_unblocked_failure_forces_asteroidal_caps G hc c pc hh hl s
  have cvt (a b d : V) (e : LongHoleSweep.avoids G a b d) :
      ∃ S : Set V, b∈S ∧ d∈S ∧ (G.induce S).Connected ∧ ∀ v∈S, v≠a ∧ ¬G.Adj v a := by
    obtain ⟨S,hb,hd,hc,ha⟩ := e
    exact ⟨S,hb,hd,hc,fun v hv => not_or.mp (ha v hv)⟩
  refine .inr ⟨x,y,z,?_,cvt _ _ _ t,cvt _ _ _ u,cvt _ _ _ w⟩
  intro v hv
  exact LongHoleShape.getDouble pc hh (by rcases hv with rfl|rfl|rfl <;> assumption)
