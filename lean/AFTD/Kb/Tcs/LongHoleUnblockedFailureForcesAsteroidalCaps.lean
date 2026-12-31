import AFTD.Prelude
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
# long_hole_unblocked_failure_forces_asteroidal_caps

Topic: graphs   Node: 02a59201de14

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 for cutoffs at least seven. Uses the induced path pursuit of OP-606 and the minimum region in long_hole_cop_loss_forces_high_degree_in_same_component.

For c at least three, suppose c cops lose on a finite connected graph of chordality at most c+3 and the blocked full path does not exist. There is an asteroidal triple of vertices r of degree at least c+2 each admitting the following configuration on its own. A path p on sites 0 through c has opposite entrances a and b seeing just its first and last sites respectively. They are adjacent to each other and to r, which is outside the closed neighborhood of p. At r the robber defeats a deployment with an interior gap, and each entrance defeats the full line that omits the path site next to that entrance. For each shift by one site toward an entrance, a neighbor of r outside the closed neighborhood of the shifted path can be caught by the cops deployed on it with any one omission. The three vertices form an asteroidal triple when any two can be linked by a connected vertex set avoiding the closed neighborhood of the third.
-/

namespace LongHoleBeyond
open LongHoleFork LongHoleRoom LongHoleLocal LongHoleTrace LongHolePair LongHoleSweep
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V}
    {S T D : Set V} {c m j : ℕ} {a b r u x : V}
set_option maxHeartbeats 1500000

def charged (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (c : ℕ) (r : V) : Prop :=
  c+2 ≤ G.degree r ∧ ∃ p a b j,
    Path G p c ∧ r ∈ safe G p c ∧ 0< j ∧ j< c ∧ bad G p r c j ∧
    gate G p c a ∧ gate G (LongHoleRoom.back p c) c b ∧ G.Adj a r ∧ G.Adj b r ∧ G.Adj a b ∧
    bad G p b c c ∧ bad G (LongHoleRoom.back p c) a c c ∧
    block G p c a r ∧ block G (LongHoleRoom.back p c) c b r

variable [Fintype V] [DecidableRel G.Adj]

theorem exitAt (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (un : ¬stopped G c)
    (sm : least G c c S) (room : Room G p S c) (conn : (G.induce S).Connected)
    (hu : u∈S) (ga : gate G p c a) (au : G.Adj a u)
    (hr : r∈S) (l : bad G p r c j) :
    j ≠ c ∧ ∃ b, G.Adj b r ∧ G.Adj b (p c) ∧
      (∀ i, i< c → ¬near G b (p i)) ∧ bad G p b c c := by
  have stop (v : V) (hv : v∈S) (lv : bad G p v c c) : False := by
    obtain ⟨cl,sh⟩ := protect pc hh sm room conn hu ga au
    have h : Path G p (c-1) := ⟨room.path.walk,
      fun i hi => room.path.edge _ (by omega),fun i k ik hk => room.path.far i k ik (by omega)⟩
    exact un ⟨p,v,a,h,⟨ga.1,fun i lo hi => ga.2 _ lo (by omega)⟩,
      LongHoleSquare.gateStep pc sm hh room conn ga hu au hv lv,
      fun i hi => room.outside hv i (by omega),lv,insideBlock cl sh hv⟩
  refine ⟨fun eq => stop r hr (eq ▸ l),?_⟩
  obtain ⟨y,e,t,free⟩ := align room.path.walk (le_refl c) l
  have short (i) (hi : i< c) : ¬near G y (p i) := free i hi.le (by omega)
  have out : y∉S := fun hy => stop y hy t
  have yr := e.resolve_left (fun eq => out (eq.symm ▸ hr))
  refine ⟨y,yr,?_,short,t⟩
  by_contra miss
  apply out
  apply room.closed _ hr _ _ yr.symm
  intro i hi hit
  by_cases eq : i=c
  · subst i
    exact miss (hit.resolve_left (fun d => room.outside hr c le_rfl (.inr (d ▸ yr.symm))))
  exact short _ (by omega) hit

theorem charge (hc : G.Connected) (pc : 3≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (e : mark G c m D) :
    ∃ x∈D, charged G c x := by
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
  exact ⟨r,sd hr,large.1,p,a,b,j,room.path,room.outside hr,by omega,by omega,k,ga,gb,
    ar,br,ab,lb,la,bl,rr⟩

end LongHoleBeyond

namespace LongHoleBeyond
open LongHoleFork LongHoleRoom LongHoleLocal LongHoleTrace LongHolePair LongHoleSweep
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V}
    {S T D : Set V} {c m j a : ℕ} {b r u x : V}
set_option maxHeartbeats 1600000

theorem gap [Fintype V] [DecidableRel G.Adj] (pc : 3 ≤ c)
    (un : ¬(stopped G c ∧ G.Adj (p c) r ∧ c+2 ≤ G.degree r ∧ Active G c r))
    (h : Path G p c)
    (hr : r∈safe G p (c-1)) (l : bad G p r c c) :
    ∃ y i, near G y r ∧ y∈safe G p c ∧ i≤ c ∧ bad G p y c i := by
  let q := LongHoleRoom.back p (c-1)
  have short : Path G p (c-1) := ⟨h.walk,fun i hi => h.edge _ (by omega),
    fun i k ik hk => h.far i k ik (by omega)⟩
  have room : Room G p (safe G p (c-1)) (c-1) := ⟨short,Set.Subset.rfl,fun _ _ _ hy _ => hy⟩
  have ga : gate G q (c-1) (p c) := by
    refine ⟨?_,?_⟩
    · change G.Adj (p c) (p (c-1-0))
      simpa only [Nat.sub_zero,Nat.sub_add_cancel (by omega : 1≤ c)] using
        (h.edge (c-1) (by omega)).symm
    intro i lo hi hit
    exact h.far (c-1-i) c (by omega) le_rfl (flip hit)
  by_cases e : near G r (p c)
  case neg =>
    refine ⟨r,c,.inl rfl,?_,le_rfl,l⟩
    intro j hj
    rcases lt_or_eq_of_le hj with lt|eq
    · exact hr _ (by omega)
    exact eq.symm ▸ e
  have ar := (e.resolve_left (fun eq => hr (c-1) le_rfl
    (.inr (show G.Adj r (p (c-1)) by rw [eq]; exact ga.1)))).symm
  have no : ¬block G q c (p c) r := by
    intro blk
    have hq := (reverseRoom room).path
    have sq := (reverseRoom room).outside hr
    have ll := LongHoleSquare.turn l
    exact un ⟨⟨q,r,p c,hq,ga,ar,sq,ll,blk⟩,ar,
      fullHigh pc hq.walk (pushPath pc hq ga) ar (fun i hi => sq i (by omega)) ll blk⟩
  unfold block at no
  push Not at no
  obtain ⟨i,ic,y,yr,sy,k⟩ := no
  have ident (i : ℕ) : front (p c) q i=p (c-i) := by
    cases i with
    | zero => rfl
    | succ i =>
      change p (c-1-i) = _
      congr 1
      omega
  refine ⟨y,c-i,.inr yr,?_,by omega,?_⟩
  · intro j hj
    have z := sy (c-j) (by omega)
    rwa [ident,show c-(c-j)=j by omega] at z
  have rev := reverseBad k ic
  have eq : LongHoleRoom.roster c (c-i) (LongHoleRoom.back (front (p c) q) c) =
      LongHoleRoom.roster c (c-i) p := by
    funext v
    simp only [LongHoleRoom.roster,LongHoleRoom.back,ident]
    apply congrArg p
    unfold pos
    split <;> omega
  unfold bad at rev
  rwa [eq] at rev

theorem holdShift (pc : 3≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (room : Room G p T c) (conn : (G.induce T).Connected)
    (hu : u∈T) (bu : G.Adj b u)
    (gb : gate G (LongHoleRoom.back p c) c b)
    (far : 2 < G.dist (p 0) b) :
    HolePacking.sealed G (safe G (strip p 1) (c-1)) T := by
  intro x hx y hy xy
  apply room.closed _ hx _ _ xy
  have rest (i) (lo : 1≤ i) (hi : i≤ c) : ¬near G y (p i) := by
    have z := hy (i-1) (by omega)
    rwa [strip,show 1+(i-1)=i by omega] at z
  intro i hi hit
  by_cases e : i=0
  · subst i
    have g : gate G p c y := ⟨hit.resolve_left (fun eq =>
      room.outside hx 0 (by omega) (.inr (eq ▸ xy))),rest⟩
    have bc : G.Adj b (p c) := by simpa only [LongHoleRoom.back,Nat.sub_zero] using gb.1
    have off (j) (hj : j< c) : ¬near G b (p j) := by
      have t := gb.2 (c-j) (by omega) (by omega)
      rwa [LongHoleRoom.back,show c-(c-j)=j by omega] at t
    have yb := cross pc hh room.path g hx xy.symm room.outside conn hu bu.symm bc off
    have one := (HolePacking.mild (G:=G) (.inr g.1.symm) (p 0)).1
    have two := (HolePacking.mild (G:=G) (.inr yb) (p 0)).1
    rw [SimpleGraph.dist_self] at one
    omega
  exact rest i (by omega) hi hit

theorem alignRight (pc : 3≤ c) (room : Room G p T c) (hx : x∈T)
    (l : bad G p x c j)
    (cl : HolePacking.sealed G (safe G (strip p 1) (c-1)) T) :
    ∃ y∈T, bad G (strip p 1) y c c := by
  obtain ⟨y,e,w,miss⟩ := align room.path.walk (Nat.zero_le c) l
  have sy : y∈safe G (strip p 1) (c-1) := fun i hi => miss (1+i) (by omega) (by omega)
  have eq : LongHoleRoom.roster c 0 p = LongHoleRoom.roster c c (strip p 1) := by
    funext i
    simp only [LongHoleRoom.roster,strip,pos,if_neg (by omega : ¬ i.val < 0),if_pos i.isLt,
      Nat.add_comm 1]
  refine ⟨y,e.elim (fun t => t.symm ▸ hx) (fun d => cl _ hx _ sy d.symm),?_⟩
  unfold bad at w
  rwa [eq] at w

end LongHoleBeyond

namespace LongHoleBeyond
open LongHoleFork LongHoleRoom LongHoleLocal LongHoleTrace LongHolePair LongHoleSweep
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V}
    {S T D : Set V} {c m j a : ℕ} {b r u x : V}
set_option maxHeartbeats 2000000

def markedCover (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (c m : ℕ) (p : ℕ → V) :=
  ∀ x, charged G c x → ∃ i≤ m, near G x (p i)
variable [Fintype V] [DecidableRel G.Adj]

theorem continueRight (pc : 3≤ c)
    (un : ¬(stopped G c ∧ G.Adj (p (a+c)) r ∧ c+2 ≤ G.degree r ∧ Active G c r))
    (h : Path G p m)
    (cv : ∀ T, mark G c c T → ∃ z∈T, ∃ i ≤ m, near G z (p i)) (am : a+c≤ m)
    (l : bad G (strip p a) r c c) (hr : r∈S) (room : Room G (strip p a) S (c-1))
    (before : 0 < a → ∀ x∈S, ¬near G x (p (a-1))) :
    ∃ T, T ⊆ S ∧ Room G (strip p a) T c ∧ (G.induce T).Connected ∧
      (∃ y∈T, ∃ j≤ c, bad G (strip p a) y c j) ∧ a+c+1≤ m ∧
      ∃ u∈T, G.Adj (p (a+c+1)) u := by
  obtain ⟨y,j,e,hy,jc,k⟩ := gap pc un (partPath h am) (room.outside hr) l
  obtain ⟨T,yt,sub,cl,conn⟩ := HolePacking.region hy G
  have small : T ⊆ safe G (strip p a) (c-1) :=
    fun v hv i hi => sub hv i (by omega)
  have ys : y∈S := e.elim (fun eq => eq.symm ▸ hr)
    (fun d => room.closed _ hr _ (small yt) d.symm)
  have ts := LongHoleSquare.sealSubset room.closed small conn yt ys
  have t : Room G (strip p a) T c := ⟨partPath h am,sub,cl⟩
  have mk : mark G c c T := ⟨_,y,t,yt,.inr ⟨rfl,j,jc,k⟩⟩
  obtain ⟨z,hz,i,im,hit⟩ := cv _ mk
  have cl' : HolePacking.sealed G (safe G (strip p a) (c+1-1)) T := by
    simpa using cl
  have zs : z∈safe G (strip p a) (c+1-1) := by simpa using sub hz
  rcases attach (c:=c+1) cl' hz h (by omega) (by omega) i im hit zs with
    ⟨pa,w,hw,edge⟩|⟨bound,w,hw,edge⟩
  · exact (before pa _ (ts hw) edge).elim
  rw [← Nat.add_assoc] at edge bound
  have ne : w ≠ p (a+c+1) := fun eq => sub hw c le_rfl
    (.inr (show G.Adj w (p (a+c)) by rw [eq]; exact (h.edge _ (by omega)).symm))
  exact ⟨T,ts,t,conn,⟨y,yt,j,jc,k⟩,bound,w,hw,(edge.resolve_left ne).symm⟩

theorem sweep (hc : G.Connected) (pc : 3≤ c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (un : ¬stopped G c)
    (hl : ¬HasCopWinStrategy G c) (h : Path G p m)
    (far : ∀ a, a+c+1 ≤ m → 2 < G.dist (p a) (p (a+c+1))) :
    ¬markedCover G c m p := by
  intro cv
  have loss (C : Fin c → V) : ∃ r, ¬CopsCanWinFrom G c C r := by
    by_contra! no
    exact hl ⟨C,no⟩
  by_cases short : m< c
  · obtain ⟨r,l⟩ := loss (hold c m p)
    have fr : r∈safe G p m := by
      intro i hi hit
      apply l
      apply Op606Rotation.covered_win
      refine ⟨⟨i,by omega⟩,flip ?_⟩
      change near G r (p (min i m))
      rwa [min_eq_left hi]
    have room : Room G p (safe G p m) m := ⟨h,Set.Subset.rfl,fun _ _ _ hv _ => hv⟩
    have mk : mark G c m (safe G p m) :=
      ⟨p,r,room,fr,.inl ⟨short,l⟩⟩
    obtain ⟨x,hx,ac⟩ := charge hc pc hh un mk
    obtain ⟨i,im,t⟩ := cv x ac
    exact hx _ im t
  have run (a : ℕ) : ∃ S r, Room G (strip p a) S (c-1) ∧ r∈S ∧
      bad G (strip p a) r c c ∧ a+c≤ m ∧ ∀ v∈S, ∀ i< a, ¬near G v (p i) := by
    induction a with
    | zero =>
      obtain ⟨r,l⟩ := loss (LongHoleRoom.roster c c (strip p 0))
      have fr : r∈safe G (strip p 0) (c-1) := by
        intro i hi hit
        apply l
        apply Op606Rotation.covered_win
        refine ⟨⟨i,by omega⟩,flip ?_⟩
        simpa only [LongHoleRoom.roster,pos,if_pos (by omega : i< c)] using hit
      exact ⟨_,r,⟨partPath h (by omega),Set.Subset.rfl,fun _ _ _ hv _ => hv⟩,fr,l,by omega,
        fun _ _ i hi => by omega⟩
    | succ a ih =>
      obtain ⟨S,r,room,hr,l,am,before⟩ := ih
      obtain ⟨T,ts,t,conn,⟨y,yt,j,jc,k⟩,bm,u,ut,bu⟩ :=
        continueRight pc (fun t => un t.1) h (fun T mk => by
          obtain ⟨v,hv,ac⟩ := charge hc pc hh un mk
          exact ⟨v,hv,cv v ac⟩) am l hr room
          (fun pa x hx => before x hx _ (by omega))
      have gb : gate G (LongHoleRoom.back (strip p a) c) c (p (a+c+1)) := by
        apply endGate
        · exact (h.edge _ (by omega : a+c< m)).symm
        exact fun i hi hit => h.far (a+i) _ (by omega) bm (flip hit)
      have cl := holdShift pc hh t conn ut bu gb (far a bm)
      obtain ⟨z,zt,kz⟩ := alignRight pc t yt k cl
      have eq : strip (strip p a) 1=strip p (a+1) := by
        funext i
        simp only [strip,Nat.add_assoc]
      rw [eq] at cl kz
      refine ⟨T,z,⟨partPath h (by omega),?_,cl⟩,zt,kz,by omega,?_⟩
      · intro v hv i hi hit
        apply t.outside hv (1+i) (by omega)
        rwa [strip,← Nat.add_assoc]
      intro v hv i hi
      by_cases lt : i< a
      · exact before v (ts hv) i lt
      rw [show i=a by omega]
      exact t.outside hv 0 (by omega)
  obtain ⟨_,_,_,_,_,size,_⟩ := run m
  omega

end LongHoleBeyond

namespace LongHoleBeyond
open LongHoleFork LongHoleRoom LongHoleLocal LongHoleTrace LongHolePair LongHoleSweep
variable {V : Type*} {G : SimpleGraph V} {c : ℕ}
variable [Fintype V] [DecidableRel G.Adj]
set_option maxHeartbeats 1200000

theorem byGeo (hc : G.Connected) (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (hl : ¬HasCopWinStrategy G c) (x y : V) :
    ∃ z, charged G c z ∧ avoids G z x y := by
  obtain ⟨q,hq⟩ := hc.exists_walk_length_eq_dist x y
  have sep (i j : ℕ) (hi : i ≤ q.length) (hj : j ≤ q.length) :
      j ≤ i+G.dist (q.getVert i) (q.getVert j) := by
    have b : G.dist x (q.getVert j) ≤ G.dist x (q.getVert i) +
        G.dist (q.getVert i) (q.getVert j) := hc.dist_triangle
    rwa [(HolePacking.geo hc q hq j hj).1,(HolePacking.geo hc q hq i hi).1] at b
  have path : Path G q.getVert q.length := by
    refine ⟨HolePacking.stride q,fun _ hi => q.adj_getVert_succ hi,?_⟩
    intro i j gap hi hit
    have d := HolePacking.mild hit x
    have := (HolePacking.geo hc q hq j hi).1
    have := (HolePacking.geo hc q hq i (by omega)).1
    omega
  have far (a) (b : a+c+1≤ q.length) : 2 < G.dist (q.getVert a) (q.getVert (a+c+1)) := by
    have := sep a (a+c+1) (by omega) b
    omega
  have no := LongHoleBeyond.sweep hc pc hh un hl path far
  by_contra none
  apply no
  intro v ac
  by_contra miss
  apply none
  refine ⟨v,ac,{u | u∈q.support},q.start_mem_support,q.end_mem_support,q.connected_induce_support,?_⟩
  intro u hu hit
  obtain ⟨i,eq,b⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu
  exact miss ⟨i,b,by rw [eq]; exact flip hit⟩

end LongHoleBeyond

theorem long_hole_unblocked_failure_forces_asteroidal_caps {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (c : ℕ) (pc : 3 ≤ c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (hl : ¬HasCopWinStrategy G c)
    (un : ¬LongHoleFork.stopped G c) :
    ∃ x y z : V, LongHoleBeyond.charged G c x ∧ LongHoleBeyond.charged G c y ∧
      LongHoleBeyond.charged G c z ∧ LongHoleSweep.avoids G x y z ∧
      LongHoleSweep.avoids G y x z ∧ LongHoleSweep.avoids G z x y := by
  let v := hc.nonempty.some
  obtain ⟨w,hw,_⟩ := LongHoleBeyond.byGeo hc pc hh un hl v v
  exact LongHoleSweep.ast G (LongHoleBeyond.charged G c) ⟨w,hw⟩
    (fun x y _ _ => LongHoleBeyond.byGeo hc pc hh un hl x y)
