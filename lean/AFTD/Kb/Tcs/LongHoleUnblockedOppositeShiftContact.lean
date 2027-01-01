import AFTD.Prelude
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
# long_hole_unblocked_opposite_shift_contact

Topic: graphs   Node: eabd0228f7b5

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

For c at least three on a finite connected graph without holes longer than c+3, suppose no blocked full path exists. Every marked region D contains a minimum marked region S for a path p on sites 0 to c, with a losing cap x on an edge ab closing p, and losses at a and b against their respective opposite full lines. Extending the full lines across ab gives two connected components U and W, each containing a gapped loss next to the old robber and a charged vertex. Both components are disjoint from and anticomplete to S. If U and W meet or have an edge between them, either both lie in a single component outside the closed neighborhood of p, or adjacent vertices in W and U respectively see just sites 0 and c on p.
-/

namespace LongHoleSides
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond LongHoleCircuit
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {c : ℕ} {a b x y u v z : V}
    {U W S D H : Set V}
set_option maxHeartbeats 1300000

def meets (G : SimpleGraph V) (U W : Set V) :=
  ∃ u∈U, ∃ w∈W, near G u w

theorem turn (e : meets G U W) : meets G W U := by
  obtain ⟨s,hs,t,ht,h⟩ := e
  exact ⟨t,ht,s,hs,flip h⟩

theorem border [Fintype V] (cl : HolePacking.sealed G S D)
    (cu : (G.induce U).Connected) (m : meets G U D) :
    U ⊆ D ∨ ∃ u∈U, u∉S ∧ ∃ x∈D, G.Adj u x := by
  classical
  by_cases h : ∃ u∈U, u∉S ∧ ∃ x∈D, G.Adj u x
  · exact .inr h
  have stay (x) (hx : x∈D) (u) (hu : u∈U) (e : G.Adj x u) : u∈D :=
    cl x hx u (Classical.byContradiction fun no => h ⟨u,hu,no,x,hx,e.symm⟩) e
  obtain ⟨u,hu,x,hx,t⟩ := m
  have e : u∈D := t.elim (fun eq => eq.symm ▸ hx) (fun a => stay x hx u hu a.symm)
  exact .inl (LongHoleSquare.sealSubset stay Set.Subset.rfl cu hu e)

theorem rightSide (pc : 3≤c) (h : Path G p c)
    (sub : U ⊆ safe G (front a p) c) (hu : u∈U)
    (outside : u∉safe G p c) :
    G.Adj u (p c) ∧ ∀ i, i<c → ¬near G u (p i) := by
  have rest (i) (hi : i<c) : ¬near G u (p i) := sub hu (i+1) hi
  refine ⟨?_,rest⟩
  have e : near G u (p c) := by
    by_contra n
    apply outside
    intro i hi
    rcases lt_or_eq_of_le hi with lt|rfl
    · exact rest i lt
    exact n
  apply e.resolve_left
  intro eq
  apply rest (c-1) (by omega)
  rw [eq]
  exact .inr (by simpa [Nat.sub_add_cancel (by omega : 1≤c)] using
    (h.edge (c-1) (by omega)).symm)

theorem leftSide (pc : 3≤c) (h : Path G p c)
    (sub : W ⊆ safe G (front b (LongHoleRoom.back p c)) c)
    (hv : v∈W) (outside : v∉safe G p c) : gate G p c v := by
  have rest (i) (lo : 1≤ i) (hi : i≤c) : ¬near G v (p i) := by
    have t := sub hv ((c-i)+1) (by omega)
    change ¬near G v (p (c-(c-i))) at t
    rwa [Nat.sub_sub_self hi] at t
  refine ⟨?_,rest⟩
  have e : near G v (p 0) := by
    by_contra n
    apply outside
    rintro (_|i) hi
    · exact n
    exact rest _ (by omega) hi
  apply e.resolve_left
  intro eq
  exact rest 1 (by decide) (by omega) (.inr (eq.symm ▸ h.edge 0 (by omega)))

def joined (G : SimpleGraph V) (p : ℕ → V) (c : ℕ) (U W : Set V) :=
  (∃ D, U ⊆ D ∧ W ⊆ D ∧ Room G p D c ∧ (G.induce D).Connected) ∨
  (∃ u∈U, ∃ v∈W, G.Adj v u ∧ gate G p c v ∧ G.Adj u (p c) ∧
    ∀ i, i<c → ¬near G u (p i))

theorem across [Fintype V] (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (h : Rim G c H p a b)
    (cu : (G.induce U).Connected) (cw : (G.induce W).Connected)
    (su : U ⊆ safe G (front a p) c) (sw : W ⊆ safe G (front b (LongHoleRoom.back p c)) c)
    (ub : ∃ u∈U, G.Adj b u) (wa : ∃ v∈W, G.Adj a v)
    (room : Room G p D c) (cd : (G.induce D).Connected)
    (m : meets G U D) (n : meets G W D) : joined G p c U W := by
  rcases border room.closed cu m with hu | ⟨u,hu,ou,y,hy,uy⟩
  · rcases border room.closed cw n with hw | ⟨v,hv,ov,x,hx,vx⟩
    · exact .inl ⟨D,hu,hw,room,cd⟩
    obtain ⟨t,ht,bt⟩ := ub
    have gv := leftSide pc h.path sw hv ov
    exact (sw hv 0 (by omega) (.inr (LongHoleRoom.cross pc hh h.path gv hx vx
      room.outside cd (hu ht) bt.symm h.last h.miss))).elim
  obtain ⟨uc,off⟩ := rightSide pc h.path su hu ou
  rcases border room.closed cw n with hw | ⟨v,hv,ov,x,hx,vx⟩
  · obtain ⟨t,ht,at'⟩ := wa
    exact (su hu 0 (by omega) (.inr (LongHoleRoom.cross pc hh h.path h.first (hw ht) at'
      room.outside cd hy uy.symm uc off).symm)).elim
  have gv := leftSide pc h.path sw hv ov
  exact .inr ⟨u,hu,v,hv,LongHoleRoom.cross pc hh h.path gv hx vx room.outside cd hy
    uy.symm uc off,gv,uc,off⟩

variable [Fintype V]
theorem classify (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (h : Rim G c H p a b)
    (cu : (G.induce U).Connected) (cw : (G.induce W).Connected)
    (su : U ⊆ safe G (front a p) c) (sw : W ⊆ safe G (front b (LongHoleRoom.back p c)) c)
    (ub : ∃ u∈U, G.Adj b u) (wa : ∃ v∈W, G.Adj a v)
    (e : meets G U W) : joined G p c U W := by
  obtain ⟨u,hu,v,hv,t⟩ := e
  by_cases ou : u∈safe G p c
  · obtain ⟨D,ud,sub,cl,cd⟩ := HolePacking.region ou G
    exact across pc hh h cu cw su sw ub wa ⟨h.path,sub,cl⟩ cd
      ⟨u,hu,u,ud,.inl rfl⟩ ⟨v,hv,u,ud,flip t⟩
  by_cases ov : v∈safe G p c
  · obtain ⟨D,vd,sub,cl,cd⟩ := HolePacking.region ov G
    exact across pc hh h cu cw su sw ub wa ⟨h.path,sub,cl⟩ cd
      ⟨u,hu,v,vd,t⟩ ⟨v,hv,v,vd,.inl rfl⟩
  obtain ⟨uc,off⟩ := rightSide pc h.path su hu ou
  have gv := leftSide pc h.path sw hv ov
  refine .inr ⟨u,hu,v,hv,?_,gv,uc,off⟩
  exact (t.resolve_left (fun eq => off 0 (by omega) (.inr (eq.symm ▸ gv.1)))).symm

end LongHoleSides

namespace LongHoleSides
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond LongHoleCircuit
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {c m : ℕ} {a b x y u v z : V}
    {U W S D H : Set V}
set_option maxHeartbeats 1500000
variable [Fintype V] [DecidableRel G.Adj]

structure Side (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (p : ℕ → V) (c : ℕ)
    (a b : V) (S U : Set V) : Prop where
  room : Room G (front a p) U c
  conn : (G.induce U).Connected
  apart : ¬meets G S U
  reply : ∃ u∈U, G.Adj b u ∧ ∃ j≤c, bad G (front a p) u c j
  nextCap : ∃ y∈U, charged G c y

theorem escape (hc : G.Connected) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (sm : least G c c S) (r : Room G p S c)
    (conn : (G.induce S).Connected) (hx : x∈S) (ga : gate G p c a) (ax : G.Adj a x)
    (ab : G.Adj a b) (l : bad G p b c c) : ∃ U, Side G p c a b S U := by
  have short : Path G p (c-1) := ⟨r.path.walk,
    fun i hi => r.path.edge _ (by omega),fun i k ik hk => r.path.far i k ik (by omega)⟩
  have off (i) (hi : i≤c-1) : ¬near G b (p i) := by
    intro e
    apply l
    refine Op606Rotation.covered_win ⟨⟨i,by omega⟩,flip ?_⟩
    simpa only [LongHoleRoom.roster,pos,if_pos (by omega : i<c)] using e
  obtain ⟨u,j,d,so,jc,t⟩ := fromFull pc un short
    (show gate G p (c-1) a from ⟨ga.1,fun i lo hi => ga.2 i lo (by omega)⟩) off l
  have bu := (d.resolve_left (fun eq => so 0 (by omega) (.inr (eq.symm ▸ ab.symm)))).symm
  obtain ⟨U,hu,su,cl,cu⟩ := HolePacking.region so G
  have rm : Room G (front a p) U c := ⟨extendPath pc r.path ga,su,cl⟩
  obtain ⟨hold,sh⟩ := protect pc hh sm r conn hx ga ax
  refine ⟨U,rm,cu,?_,⟨u,hu,bu,j,jc,t⟩,?_⟩
  · rintro ⟨s,hs,v,hv,e⟩
    have vs : v∈S := e.elim (fun eq => eq ▸ hs) (fun g => hold _ hs _ (su hv) g)
    exact sh u (LongHoleSquare.sealSubset hold su cu hv vs hu) so j jc t
  · exact charge hc pc hh un (show mark G c c U from ⟨_,u,rm,hu,.inr ⟨rfl,j,jc,t⟩⟩)

structure Pair (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (c : ℕ)
    (p : ℕ → V) (a b x : V) (H S U W : Set V) : Prop where
  rim : Rim G c H p a b
  minimal : least G c c S
  room : Room G p S c
  conn : (G.induce S).Connected
  cap : x∈S ∧ G.Adj a x ∧ G.Adj b x ∧ c+2 ≤ G.degree x
  gap : ∃ j, 0<j ∧ j<c ∧ bad G p x c j
  forward : bad G p b c c
  backward : bad G (LongHoleRoom.back p c) a c c
  right : Side G p c a b S U
  left : Side G (LongHoleRoom.back p c) c b a S W
  overlap : meets G U W → joined G p c U W

theorem make (hc : G.Connected) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (e : mark G c m D) :
    ∃ p a b x H S U W, S ⊆ D ∧ Pair G c p a b x H S U W := by
  obtain ⟨S,n,sd,sm,conn,p,r,room,hr,l⟩ := reduce e
  rcases l with ⟨nc,t⟩|⟨eq,j,jc,k⟩
  · obtain ⟨R,T,U,q,a,b,v,x,z,rs,_,_,f⟩ :=
      LongHoleFork.split hc pc hh un (show full G c n S from ⟨nc,p,r,room,hr,t⟩)
    obtain ⟨w,wt,i,ic,lw⟩ := f.left.loss
    have tr := f.left.sub
    have ts := tr.trans rs
    have lt : mark G c c T := ⟨_,w,f.left.room,wt,.inr ⟨rfl,i,ic,lw⟩⟩
    have eq := Set.eq_of_subset_of_ncard_le ts (sm T c ts lt).1
    exact (f.left.proper (Set.Subset.antisymm tr (rs.trans eq.ge))).elim
  subst n
  obtain ⟨d,u,hu,du,de,off⟩ := terminal hc sm room hr (.inr ⟨rfl,j,jc,k⟩)
  have rev := reverseRoom room
  obtain ⟨nj,a,ar,ae,af,la⟩ := exitAt pc hh un sm rev conn hu (endGate de off) du
    hr (reverseBad k jc)
  have ga : gate G p c a := by
    refine ⟨by simpa only [LongHoleRoom.back,Nat.sub_self] using ae,?_⟩
    intro i lo hi
    have h := af (c-i) (by omega)
    rwa [LongHoleRoom.back,show c-(c-i)=i by omega] at h
  obtain ⟨lt,b,br,be,bf,lb⟩ := exitAt pc hh un sm room conn hr ga ar hr k
  have gb := endGate be bf
  have ab := cross pc hh room.path ga hr ar room.outside conn hr br.symm be bf
  obtain ⟨cl,sh⟩ := protect pc hh sm room conn hr ga ar
  obtain ⟨cr,sr⟩ := protect pc hh sm rev conn hr gb br
  have bl := insideBlock cl sh hr
  have rr := insideBlock cr sr hr
  have large := twoHigh pc room ga ar gb br hr ab k (by omega) bl rr (by omega)
  obtain ⟨U,hU⟩ := escape hc pc hh un sm room conn hr ga ar ab lb
  obtain ⟨W,hW⟩ := escape hc pc hh un sm rev conn hr gb br ab.symm la
  let H : Set V := {z | z=a ∨ z=b ∨ ∃ i≤c, z=p i}
  have rim : Rim G c H p a b := ⟨room.path,ga,be,bf,ab,fun _ => Iff.rfl⟩
  refine ⟨p,a,b,r,H,S,U,W,sd,rim,sm,room,conn,⟨hr,ar,br,large.1⟩,
    ⟨j,by omega,by omega,k⟩,lb,la,hU,hW,?_⟩
  obtain ⟨u,hu,bu,_⟩ := hU.reply
  obtain ⟨v,hv,av,_⟩ := hW.reply
  exact classify pc hh rim hU.conn hW.conn hU.room.outside hW.room.outside
    ⟨u,hu,bu⟩ ⟨v,hv,av⟩

end LongHoleSides

theorem long_hole_unblocked_opposite_shift_contact {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (c : ℕ) (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) {m : ℕ} (D : Set V)
    (e : LongHoleLocal.mark G c m D) :
    ∃ p a b x H S U W, S ⊆ D ∧ LongHoleSides.Pair G c p a b x H S U W := by
  exact LongHoleSides.make hc pc hh un e
