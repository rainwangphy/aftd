import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleCopFailureForcesPrivateSquarePairs
import AFTD.Kb.Tcs.LongHoleCopLossForcesHighDegreeInSameComponent
import AFTD.Kb.Tcs.LongHoleCopFailureForcesHighDegreeOnHoleOrCap
import AFTD.Kb.Tcs.CopFailureOffShortestPath
import AFTD.Kb.Tcs.LongHoleCopBoundOfDegreeAndCommonNeighbors
import AFTD.Kb.Tcs.LongHoleCopFailureForcesOverlappingCycles
import AFTD.Kb.Tcs.LongHoleTwoConsecutiveLosses
import AFTD.Kb.Tcs.HasHoleOfLengthAtLeast
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeCopBoundOfHighDegreeTriangleVerticesComplementAcyclic

/-!
# long_hole_cop_failure_forces_three_losing_components

Topic: graphs   Node: ef370a9c72a8

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477. Theorem 0.1 gives t−3 cops. Theorem 1 of https://hexagonmath.org/pdf/2612.03129v1 bounds the cop number by the number of hole lengths plus one. Uses the pursuit method of AFTD OP-606.

Fix a natural number c at least three. Suppose G is finite and connected with decidable adjacency and has no induced cycle of length at least c+4. Assume each edge belongs to at most one induced four-cycle. If c cops have no winning strategy, then there is a single induced path on c vertices such that deleting it and all its neighbors leaves at least three distinct components with both of the following properties. The component contains a robber position where capture cannot be forced with a cop on each path site and the cops to move. The component also contains a vertex of degree at least 2c, possibly different from that robber.
-/

namespace LongHoleSquare
open LongHoleTrace LongHolePair LongHoleRoom LongHoleLocal
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {c : ℕ} {a b r d : V}
set_option maxHeartbeats 1800000

theorem separated [Fintype V] (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (simpG : simple G) (h : Path G p (c-1)) (ga : gate G p (c-1) a)
    (be : G.Adj b (p (c-1))) (off : ∀ i, i< c-1 → ¬near G b (p i))
    (ab : ¬near G a b) (ar : G.Adj a r) (br : G.Adj b r)
    (sq : square G r a (p 0) d) (D : Set V) (sub : D ⊆ safe G p (c-1))
    (conn : (G.induce D).Connected) (farR : ∀ y∈D, ¬near G r y)
    (u v : V) (hu : u∈D) (hv : v∈D) (au : G.Adj a u) (bv : G.Adj b v) : False := by
  classical
  let T := insert a (insert b D)
  let H := G.induce T
  let A : T := ⟨a,Set.mem_insert _ _⟩
  let B : T := ⟨b,Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
  have hc : H.Connected :=
    addNeighbor (addNeighbor conn hv bv) (Set.mem_insert_of_mem b hu) au
  obtain ⟨q,hq⟩ := hc.exists_walk_length_eq_dist B A
  have len : 3 ≤ q.length := by
    by_contra short
    by_cases z : q.length = 0
    · have eq := q.getVert_of_length_le (show q.length ≤ 0 by omega)
      rw [q.getVert_zero] at eq
      have ba : b = a := congrArg Subtype.val eq
      exact ab (.inl ba.symm)
    have step := q.adj_getVert_succ (show 0 < q.length by omega)
    rw [q.getVert_zero] at step
    by_cases one : q.length = 1
    · rw [q.getVert_of_length_le (by omega)] at step
      have ba : G.Adj b a := step
      exact ab (.inr ba.symm)
    have last := q.adj_getVert_succ (show 1 < q.length by omega)
    rw [q.getVert_of_length_le (show q.length ≤ 1+1 by omega)] at last
    have by' : G.Adj b (q.getVert 1).val := step
    have ay : G.Adj a (q.getVert 1).val := last.symm
    have mem : (q.getVert 1).val ∈ insert a (insert b D) := (q.getVert 1).property
    rcases Set.mem_insert_iff.mp mem with eq|rest
    · exact ay.ne eq.symm
    rcases Set.mem_insert_iff.mp rest with eq|inside
    · exact by'.ne eq.symm
    have other : square G r a (q.getVert 1).val b :=
      ⟨ar.symm,ay,by'.symm,br,farR _ inside,ab⟩
    have eq := (simpG _ _ _ _ _ _ sq other).1
    exact sub inside 0 (by omega) (.inl eq.symm)
  have apart (i j : ℕ) (ij : i+2 ≤ j) (bj : j ≤ q.length) :
      ¬near G (q.getVert i).val (q.getVert j).val := by
    intro hit
    have edge : near H (q.getVert i) (q.getVert j) :=
      hit.elim (fun eq => .inl (Subtype.ext eq)) (fun a => .inr a)
    have m := HolePacking.mild edge B
    have di := (HolePacking.geo hc q hq i (by omega)).1
    have dj := (HolePacking.geo hc q hq j bj).1
    omega
  have between (i j : ℕ) (ic : i ≤ (c-1)) (bj : j ≤ q.length)
      (lo : i = (c-1) → 0 < j) (hi : i = 0 → j < q.length) :
      ¬near G (p i) (q.getVert j).val := by
    intro hit
    have pos := (HolePacking.geo hc q hq j bj).1
    have mem : (q.getVert j).val ∈ insert a (insert b D) := (q.getVert j).property
    rcases Set.mem_insert_iff.mp mem with eq|rest
    · have endAt : q.getVert j = A := Subtype.ext eq
      rw [endAt,← hq] at pos
      have nz : i ≠ 0 := fun t => (ne_of_lt (hi t)) pos.symm
      rw [eq] at hit
      exact ga.2 i (by omega) ic (flip hit)
    rcases Set.mem_insert_iff.mp rest with eq|inside
    · have startAt : q.getVert j = B := Subtype.ext eq
      rw [startAt,SimpleGraph.dist_self] at pos
      have ne : i ≠ (c-1) := fun t => (ne_of_lt (lo t)) pos
      rw [eq] at hit
      exact off i (by omega) (flip hit)
    exact sub inside i ic (flip hit)
  let w (i : ℕ) := if i ≤ (c-1) then p i else (q.getVert (i-((c-1)+1))).val
  have left (i : ℕ) (ic : i ≤ (c-1)) : w i = p i := if_pos ic
  have right (i : ℕ) (ci : (c-1) < i) : w i = (q.getVert (i-((c-1)+1))).val :=
    if_neg (not_le.mpr ci)
  have walk : line G w := by
    intro i
    rcases lt_trichotomy i (c-1) with lt|eq|gt
    · rw [left _ lt.le,left _ (by omega)]
      exact h.walk _
    · subst i
      rw [left _ le_rfl,right _ (by omega),Nat.sub_self,q.getVert_zero]
      exact .inr be.symm
    rw [right _ gt,right _ (by omega),show i+1-((c-1)+1) = i-((c-1)+1)+1 by omega]
    exact (HolePacking.stride q (i-((c-1)+1))).elim
      (fun eq => .inl (congrArg Subtype.val eq)) (fun a => .inr a)
  have wrap : near G (w 0) (w (0+((c-1)+1+q.length))) := by
    rw [Nat.zero_add,left _ (by omega),right _ (by omega),
      show (c-1)+1+q.length-((c-1)+1) = q.length by omega,q.getVert_of_length_le le_rfl]
    exact .inr ga.1.symm
  have clean (i j : ℕ) (ij : i+2 ≤ j) (bj : j ≤ (c-1)+1+q.length)
      (gap : j < i+((c-1)+1+q.length)) : ¬near G (w (0+i)) (w (0+j)) := by
    rw [Nat.zero_add,Nat.zero_add]
    by_cases small : j ≤ (c-1)
    · rw [left _ (by omega),left _ small]
      exact h.far _ _ ij small
    rw [right j (by omega)]
    by_cases front : i ≤ (c-1)
    · rw [left _ front]
      exact between _ _ front (by omega) (by intro; omega) (by intro; omega)
    rw [right _ (by omega)]
    exact apart _ _ (by omega) (by omega)
  obtain ⟨f,_⟩ := LongHoleTrace.close (a:=0) (g:=(c-1)+1+q.length) walk (by omega) wrap clean
  exact hh ⟨(c-1)+1+q.length+1,by omega,by omega,⟨f⟩⟩

end LongHoleSquare

namespace LongHoleSquare
open LongHoleTrace LongHolePair LongHoleRoom LongHoleLocal
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {c : ℕ} {a d r : V}
set_option maxHeartbeats 1200000

theorem exitLeft (pc : 3 ≤ c) (simpG : simple G) (h : Path G p (c-1))
    (ga : gate G p (c-1) a) (sq : square G r a (p 0) d)
    (l : bad G (front d p) a c 1) :
    ∃ z w, G.Adj a z ∧ z ∈ safe G p (c-1) ∧ G.Adj z w ∧
      w ∈ safe G (front a p) c ∧ bad G (front a p) w c 1 := by
  let B (i : Fin c) := if i.val=0 then r else if i.val=1 then p 0 else p i.val
  let C (u : V) := LongHoleRoom.roster c 1 (front u p)
  have site (u : V) (i : Fin c) (nz : i.val ≠ 0) : C u i = p i.val := by
    simp only [C,LongHoleRoom.roster,pos,if_neg (by omega : ¬i.val < 1)] <;> rfl
  have e : G.Adj (p 0) (p 1) := h.edge 0 (by omega)
  have step (u : V) (ur : G.Adj u r) (i : Fin c) : near G (C u i) (B i) := by
    by_cases z : i.val=0
    · rw [show i=⟨0,by omega⟩ from Fin.ext z]
      exact .inr ur
    rw [site u i z]
    unfold B
    rw [if_neg z]
    split
    · rename_i one
      rw [one]
      exact .inr e.symm
    exact .inl rfl
  obtain ⟨z,za,lz,sz⟩ := LongHoleHistory.reply l (step d sq.2.2.2.1)
    ⟨⟨0,by omega⟩,sq.1⟩
  have zr : ¬near G z r := sz ⟨0,by omega⟩
  have z0 : ¬near G z (p 0) := sz ⟨1,by omega⟩
  have unique (v : V) (pv : G.Adj (p 0) v) (vz : G.Adj v z) (off : ¬near G a v) :
      False := by
    have alt : square G a (p 0) v z :=
      ⟨ga.1,pv,vz,za,off,fun t => z0 (flip t)⟩
    exact zr (.inl (simpG _ _ _ _ _ _ sq.shift alt).2.symm)
  have clean : z ∈ safe G p (c-1) := by
    intro i hi
    by_cases zero : i=0
    · rwa [zero]
    by_cases one : i=1
    · subst i
      rintro (eq|f)
      · exact z0 (.inr (eq.symm ▸ e.symm))
      exact unique _ e f.symm (ga.2 1 le_rfl (by omega))
    simpa only [B,if_neg zero,if_neg one] using sz ⟨i,by omega⟩
  obtain ⟨w,wz,lw,sw⟩ := LongHoleHistory.reply lz
    (fun i => flip (step a sq.1.symm i)) ⟨⟨0,by omega⟩,za.symm⟩
  have wa : ¬near G w a := sw ⟨0,by omega⟩
  refine ⟨z,w,za.symm,clean,wz.symm,?_,lw⟩
  rintro (_|i) hi
  · exact wa
  change ¬near G w (p i)
  by_cases zero : i=0
  · subst i
    rintro (eq|f)
    · exact wa (.inr (eq.symm ▸ ga.1.symm))
    exact unique _ f.symm wz (fun t => wa (flip t))
  have bound := sw ⟨i,by omega⟩
  rwa [site a ⟨i,by omega⟩ zero] at bound

end LongHoleSquare

namespace LongHoleSquare
open LongHoleRoom LongHoleTrace LongHolePair LongHoleLocal
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {S : Set V}
  {c m j : ℕ} {a b d e r u v x y : V}
set_option maxHeartbeats 1800000

variable [Fintype V] [DecidableRel G.Adj]

def chamber (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (c : ℕ) (p : ℕ → V)
    (D : Set V) : Prop :=
  Room G p D (c-1) ∧ (G.induce D).Connected ∧
    (∃ w∈D, bad G p w c c) ∧ ∃ v∈D, 2*c ≤ G.degree v

theorem anyEnd (pc : 3 ≤ c) (sp : simple G) (room : Room G p S (c-1))
    (sm : least G c (c-1) S) (hr : r∈S) (l : bad G p r c c)
    (ga : gate G p (c-1) a) (gd : gate G p (c-1) d) (sq : square G r a (p 0) d) :
    bad G (front d p) a c 1 ∧ shield G c S a p := by
  have plan (b : V) (gb : gate G p (c-1) b) (br : G.Adj b r) :
      Path G (front b p) c ∧ shield G c S b p ∧ block G p c b r := by
    have h : Path G (front b p) c := by
      rcases room.path.push gb.1 (by omega : 0<c-1) gb.2 with ok|⟨i,lt,le,_⟩
      · rwa [Nat.sub_add_cancel (by omega : 1≤c)] at ok
      omega
    have cl : HolePacking.sealed G (safe G (front b p) c) S :=
      fun x hx y hy xy => room.closed _ hx _ (fun i hi => hy (i+1) (by omega)) xy
    have sh := forbid sm h hr br cl
    exact ⟨h,sh,insideBlock cl sh hr⟩
  obtain ⟨h,_,b⟩ := plan d gd sq.2.2.2.1
  obtain ⟨y,yr,yp,yd,t,_⟩ := postReply pc room.path.walk h sq.2.2.2.1
    (fun i hi => room.outside hr i (by omega)) l b 0 (by omega)
  have other : square G r d (p 0) y :=
    ⟨sq.2.2.2.1.symm,gd.1,yp.symm,yr,room.outside hr _ (by omega),fun e => yd (flip e)⟩
  have eq := (sp _ _ _ _ _ _ other sq.reverse).2
  exact ⟨eq ▸ t,(plan a ga sq.1.symm).2.1⟩

theorem sealSubset {D T U : Set V} (cl : HolePacking.sealed G D T)
    (sub : U ⊆ D) (conn : (G.induce U).Connected) (hu : u∈U) (ht : u∈T) : U ⊆ T := by
  intro v hv
  obtain ⟨q⟩ := conn ⟨u,hu⟩ ⟨v,hv⟩
  have walk (i : ℕ) : (q.getVert i).val∈T := by
    induction i with
    | zero => rw [q.getVert_zero]; exact ht
    | succ i ih =>
      rcases HolePacking.stride q i with eq|a
      · rwa [← eq]
      exact cl _ ih _ (sub (q.getVert (i+1)).property) a
  have w := walk q.length
  rw [q.getVert_of_length_le le_rfl] at w
  exact w

theorem branch (hc : G.Connected) (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (sp : simple G) (room : Room G p S (c-1)) (sm : least G c (c-1) S)
    (hr : r∈S) (l : bad G p r c c) (ga : gate G p (c-1) a)
    (gd : gate G p (c-1) d) (sq : square G r a (p 0) d) :
    ∃ T, chamber G c p T ∧ r∉T ∧ ∃ z∈T, G.Adj a z := by
  obtain ⟨t,sh⟩ := anyEnd pc sp room sm hr l ga gd sq
  obtain ⟨z,w,az,hz,zw,hw,lw⟩ := exitLeft pc sp room.path ga sq t
  obtain ⟨T,hzt,sub,cl,conn⟩ := HolePacking.region hz G
  have wt := cl _ hzt w (fun i hi => hw (i+1) (by omega)) zw
  have mv (i : Fin c) : near G (LongHoleRoom.roster c 1 (front a p) i)
      (LongHoleRoom.roster c c p i) := by
    by_cases e : i.val=0
    · simp only [LongHoleRoom.roster,pos,e,if_pos (by omega : 0<1),if_pos (by omega : 0<c)]
      exact .inr ga.1
    simp only [LongHoleRoom.roster,pos,if_neg (by omega : ¬i.val<1),if_pos i.isLt]
    exact .inl rfl
  obtain ⟨y,e,t'⟩ : ∃ y, near G w y ∧ bad G p y c c := by
    by_contra! win
    exact lw (.step _ _ _ (fun i => (mv i).imp_left Eq.symm)
      (fun y e => Classical.byContradiction (win _ (e.imp_left Eq.symm))))
  have yt : y∈T := by
    rcases e with eq|adj
    · exact eq ▸ wt
    apply cl _ wt _ _ adj
    intro i hi hit
    apply t'
    apply Op606Rotation.covered_win
    refine ⟨⟨i,by omega⟩,flip ?_⟩
    simpa only [LongHoleRoom.roster,pos,if_pos (by omega : i<c)] using hit
  have room' : Room G p T (c-1) := ⟨room.path,sub,cl⟩
  have q : quiet G c (c-1) p y := by
    have eq : hold c (c-1) p = LongHoleRoom.roster c c p := by
      funext i
      simp only [hold,LongHoleRoom.roster,pos,if_pos i.isLt,min_eq_left (by omega : i.val≤c-1)]
    unfold quiet
    rw [eq]
    exact t'
  have e : mark G c (c-1) T := ⟨p,y,room',yt,.inl ⟨by omega,q⟩⟩
  obtain ⟨U,_,v,ut,_,_,_,hv,b⟩ := tight hc pc hh sp e
  refine ⟨T,⟨room',conn,⟨y,yt,t'⟩,v,ut hv,many b⟩,?_,z,hzt,az⟩
  intro rt
  exact sh w (sealSubset room.closed sub conn rt hr wt) hw 1 (by omega) lw

theorem turn (l : bad G p r c c) : bad G (back p (c-1)) r c c := by
  intro win
  have t := Op606Triangle.reindex (Fin.revPerm (n:=c)) win
  have eq : (fun i : Fin c => LongHoleRoom.roster c c (back p (c-1)) (Fin.revPerm i)) =
      LongHoleRoom.roster c c p := by
    funext i
    unfold LongHoleRoom.roster pos
    rw [if_pos (Fin.revPerm i).isLt,if_pos i.isLt]
    simp only [back,Fin.revPerm_apply,Fin.val_rev]
    apply congrArg p
    omega
  rw [eq] at t
  exact l t

theorem returnSide (h : Path G p (c-1)) (u : chamber G c (back p (c-1)) S) :
    chamber G c p S := by
  obtain ⟨room,conn,⟨y,ys,l⟩,hi⟩ := u
  have eq : safe G (back p (c-1)) (c-1) = safe G p (c-1) := by
    ext z
    constructor
    · intro v i le
      have t := v (c-1-i) (by omega)
      rwa [back,show c-1-(c-1-i)=i by omega] at t
    exact fun v i _ => v (c-1-i) (by omega)
  refine ⟨⟨h,by rw [← eq]; exact room.outside,by rw [← eq]; exact room.closed⟩,
    conn,⟨y,ys,?_⟩,hi⟩
  have b := turn l
  have t : LongHoleRoom.roster c c (back (back p (c-1)) (c-1)) = LongHoleRoom.roster c c p := by
    funext i
    simp only [LongHoleRoom.roster,pos,if_pos i.isLt,back]
    apply congrArg p
    omega
  unfold bad at b
  rwa [t] at b

theorem noJoin {T : Set V} (cs : chamber G c p S) (ct : chamber G c p T)
    (hr : r∈S) (out : r∉T) (x) (hx : x∈S) (y) (hy : y∈T) : ¬near G x y := by
  intro hit
  have g : x∈T := hit.elim (fun eq => eq.symm ▸ hy)
    (fun xy => ct.1.closed _ hy _ (cs.1.outside hx) xy.symm)
  exact out (sealSubset ct.1.closed cs.1.outside cs.2.1 hx g hr)

theorem three (hc : G.Connected) (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (sp : simple G) (room : Room G p S (c-1)) (sm : least G c (c-1) S)
    (conn : (G.induce S).Connected) (hr : r∈S) (bq : bouquet G c p r) :
    ∃ T U, chamber G c p T ∧ chamber G c p U ∧ r∉T ∧ r∉U ∧ ∃ v∈U, v∉T := by
  have cs : chamber G c p S := ⟨room,conn,⟨_,hr,bq.2.1⟩,_,hr,many bq⟩
  obtain ⟨a,d,sq,af⟩ := bq.2.2.2 ⟨0,by omega⟩
  have ga : gate G p (c-1) a :=
    ⟨sq.2.1,fun i lo hi => (af i (by omega) (by dsimp; omega)).1⟩
  have gd : gate G p (c-1) d :=
    ⟨sq.2.2.1.symm,fun i lo hi => (af i (by omega) (by dsimp; omega)).2⟩
  obtain ⟨T,ct,rt,u,hu,au⟩ := branch hc pc hh sp room sm hr bq.2.1 ga gd sq
  obtain ⟨b,e,s,ofr⟩ := bq.2.2.2 ⟨c-1,by omega⟩
  have gb : gate G (back p (c-1)) (c-1) b := endGate s.2.1
    (fun i lo => (ofr i (by omega) (by dsimp; omega)).1)
  have ge : gate G (back p (c-1)) (c-1) e := endGate s.2.2.1.symm
    (fun i lo => (ofr i (by omega) (by dsimp; omega)).2)
  have make (w v : V) (gw : gate G (back p (c-1)) (c-1) w)
      (gv : gate G (back p (c-1)) (c-1) v) (ws : square G r w (p (c-1)) v)
      (aw : ¬near G a w) :
      ∃ T U, chamber G c p T ∧ chamber G c p U ∧ r∉T ∧ r∉U ∧ ∃ z∈U, z∉T := by
    have q : square G r w (back p (c-1) 0) v := by simpa only [back,Nat.sub_zero] using ws
    obtain ⟨U,cu,ru,z,hz,wz⟩ :=
      branch hc pc hh sp (reverseRoom room) sm hr (turn bq.2.1) gw gv q
    refine ⟨T,U,ct,returnSide room.path cu,rt,ru,z,hz,?_⟩
    intro zt
    apply separated pc hh sp room.path ga ws.2.1 _ aw sq.1.symm ws.1.symm sq T
      ct.1.outside ct.2.1 (noJoin cs ct hr rt _ hr) u z hu zt au wz
    intro i hi
    have t := gw.2 (c-1-i) (by omega) (by omega)
    rwa [back,show c-1-(c-1-i)=i by omega] at t
  by_cases adj : near G a b
  · have bc := adj.resolve_left (fun eq => ga.2 (c-1) (by omega) le_rfl
      (.inr (eq.symm ▸ s.2.1)))
    apply make e b ge gb s.reverse
    intro ae
    have ec := ae.resolve_left (fun eq => ga.2 (c-1) (by omega) le_rfl
      (.inr (eq.symm ▸ s.2.2.1.symm)))
    exact sq.1.ne (s.unique sp bc ec (ga.2 (c-1) (by omega) le_rfl)).symm
  exact make b e gb ge s adj

end LongHoleSquare

theorem long_hole_cop_failure_forces_three_losing_components {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (c : ℕ) (pc : 3 ≤ c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (uniq : ∀ r a b d x y : V,
      (G.Adj r a ∧ G.Adj a b ∧ G.Adj b d ∧ G.Adj d r ∧
        ¬(r=b ∨ G.Adj r b) ∧ ¬(a=d ∨ G.Adj a d)) →
      (G.Adj r a ∧ G.Adj a x ∧ G.Adj x y ∧ G.Adj y r ∧
        ¬(r=x ∨ G.Adj r x) ∧ ¬(a=y ∨ G.Adj a y)) → b=x ∧ d=y)
    (hl : ¬HasCopWinStrategy G c) :
    ∃ f : SimpleGraph.pathGraph c ↪g G,
      let liveRegion := fun S : Set V =>
        (G.induce S).Connected ∧ (∀ v∈S, ∀ i, v≠f i ∧ ¬G.Adj v (f i)) ∧
        (∀ v∈S, ∀ u, (∀ i, u≠f i ∧ ¬G.Adj u (f i)) → G.Adj v u → u∈S) ∧
        (∃ r∈S, ¬CopsCanWinFrom G c (fun i => f i) r) ∧ (∃ x∈S, 2*c ≤ G.degree x)
      ∃ S T U, liveRegion S ∧ liveRegion T ∧ liveRegion U ∧ S≠T ∧ S≠U ∧ T≠U := by
  classical
  let x := hc.nonempty.some
  let q := fun (_ : ℕ) => x
  obtain ⟨z,t⟩ : ∃ z, ¬CopsCanWinFrom G c (LongHoleLocal.hold c 0 q) z := by
    by_contra! win
    exact hl ⟨_,win⟩
  have free : z ∈ LongHoleRoom.safe G q 0 := by
    intro i hi hit
    exact t (Op606Rotation.covered_win ⟨⟨0,by omega⟩,LongHoleTrace.flip hit⟩)
  have h : LongHolePair.Path G q 0 :=
    ⟨fun _ => .inl rfl,fun i hi => by omega,fun i j ij hj => by omega⟩
  have start : LongHoleLocal.mark G c 0 (LongHoleRoom.safe G q 0) :=
    ⟨q,z,⟨h,Set.Subset.rfl,fun _ _ _ e _ => e⟩,free,.inl ⟨by omega,t⟩⟩
  obtain ⟨S,p,r,_,conn,sm,room,hr,h⟩ := LongHoleSquare.tight hc pc hh uniq start
  obtain ⟨T,U,ct,cu,rt,ru,v,vu,vt⟩ := LongHoleSquare.three hc pc hh uniq room sm conn hr h
  have cs : LongHoleSquare.chamber G c p S := ⟨room,conn,⟨_,hr,h.2.1⟩,_,hr,LongHoleSquare.many h⟩
  obtain ⟨f,hf⟩ := LongHoleSquare.pathEmbed pc h.1
  have eq : (fun i => f i) = LongHoleRoom.roster c c p := by
    funext i
    simp only [hf,LongHoleRoom.roster,LongHoleRoom.pos,if_pos i.isLt]
  have transfer (D : Set V) (t : LongHoleSquare.chamber G c p D) :
      (G.induce D).Connected ∧ (∀ v∈D, ∀ i, v≠f i ∧ ¬G.Adj v (f i)) ∧
        (∀ v∈D, ∀ u, (∀ i, u≠f i ∧ ¬G.Adj u (f i)) → G.Adj v u → u∈D) ∧
        (∃ r∈D, ¬CopsCanWinFrom G c (fun i => f i) r) ∧ (∃ x∈D, 2*c ≤ G.degree x) := by
    refine ⟨t.2.1,?_,?_,?_,t.2.2.2⟩
    · intro w wh i
      rw [hf]
      exact not_or.mp (t.1.outside wh _ (by omega))
    · intro w wh u hu wu
      apply t.1.closed _ wh _ _ wu
      intro i hi
      have y := not_or.mpr (hu ⟨i,by omega⟩)
      rw [hf] at y
      exact y
    rw [eq]
    exact t.2.2.1
  exact ⟨f,S,T,U,transfer _ cs,transfer _ ct,transfer _ cu,fun e => rt (e ▸ hr),
    fun e => ru (e ▸ hr),fun e => vt (e.symm ▸ vu)⟩
