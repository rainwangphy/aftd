import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedConsecutiveSubstitutions
import AFTD.Kb.Tcs.LongHoleUnblockedEveryGapCharged
import AFTD.Kb.Tcs.LongHoleUnblockedReplacementOutsideFour
import AFTD.Kb.Tcs.LongHoleUnblockedCrossingCapsTouch
import AFTD.Kb.Tcs.LongHoleUnblockedOppositeShiftContact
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
import AFTD.Kb.Tcs.LongHoleUnblockedMinimumGate

/-!
# long_hole_unblocked_forces_sparse_charge

Topic: graphs   Node: fae3fab26eb7

Provenance: helper lemma. OP-4150. Proposed intermediate step toward long_hole_cop_failure_forces_blocked_full_path. Uses the charged cap and path pursuit reductions.

In a finite connected graph with no hole of length at least c+4, suppose c cops lose, c is at least three and there is no blocked full path. Then some hole of length c+3 has a charged vertex adjacent to at most one of its vertices.
-/

namespace LongHoleAnti
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond
  LongHoleCircuit LongHoleRigid

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {H K : Set V} {q p : ℕ → V} {x y z a b u v : V}

set_option maxHeartbeats 1200000

theorem pick (hc : G.Connected) (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (hl : ¬HasCopWinStrategy G c) (un : ¬stopped G c) (dt : dense G c)
    (h : Rim G c H q x z) (sy : y∈safe G q c) (xy : G.Adj x y) (zy : G.Adj z y) :
    ∃ t, charged G c t ∧ G.Adj t (q 0) ∧ G.Adj t (q 1) ∧
      (∀ i, 2 ≤ i → i ≤ c → ¬near G t (q i)) ∧ ¬near G t x ∧ ¬near G t y := by
  let d := front z (LongHoleRoom.back q c)
  have left := h.reverse.shift pc
  have edge := left.shift pc
  obtain ⟨t,ct,st⟩ := LongHoleCross.outside hc pc hh hl un edge.path
  obtain ⟨e0,e1⟩ := both edge (dt edge) ct st
  have last : d c = q 1 := by
    change front z (LongHoleRoom.back q c) c = _
    rw [show c=c-1+1 by omega]
    change q (c-1+1-(c-1)) = _
    rw [show c-1+1-(c-1)=1 by omega]
  have t0 : G.Adj t (q 0) := by simpa only [LongHoleRoom.back,Nat.sub_self] using e0.symm
  have td : G.Adj t (d c) := e1.symm
  have tx : ¬near G t x := st 0 (by omega)
  have prior (i) (hi : i < c) : ¬near G t (d i) := st (i+1) hi
  refine ⟨t,ct,t0,by rwa [last] at td,?_,tx,?_⟩
  · intro i lo hi
    have w := prior (c-i+1) (by omega)
    change ¬near G t (q (c-(c-i))) at w
    rwa [Nat.sub_sub_self hi] at w
  rintro (eq|ty)
  · exact tx (.inr (eq.symm ▸ xy.symm))
  have gy : gate G d c y := by
    refine ⟨zy.symm,?_⟩
    rintro (_|i) lo hi
    · omega
    exact sy (c-i) (by omega)
  have k : Rim G c (sites d y t c) d y t :=
    ⟨left.path,gy,td,prior,ty.symm,fun _ => Iff.rfl⟩
  exact tx (.inr (LongHoleCross.exchange hc pc hh hl un dt left k).2.symm)

end LongHoleAnti

namespace LongHolePin
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleCircuit
set_option maxHeartbeats 1400000

theorem apex {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {c : ℕ} {p : ℕ → V} {S : Set V} {u y x : V}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (bs : LongHoleFork.base G c S)
    (rm : Room G p S (c-1)) (hu : u∈S) (hy : y∈S)
    (covers : ∀ g, gate G p (c-1) g → (∃ w∈S, G.Adj g w) → G.Adj g u)
    (q : ℕ → V) (hq : LongHolePair.Path G q c)
    (hs : ∀ i, 1 ≤ i → i<c → q (i+1)=p i) (h0 : q 0=u)
    (sy : y ∈ safe G q c) (l : bad G q y c 1) (g : gate G q c x) (xy : G.Adj x y) :
    ∃ z, Rim G c (LongHoleRigid.sites q x z c) q x z := by
  obtain ⟨T,yt,sub,cl,conn⟩ := HolePacking.region sy G
  have keep : HolePacking.sealed G (safe G q c) S := by
    intro v hv w hw vw
    have rest (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ c-1) : ¬near G w (p i) := by
      rw [← hs i lo (by omega)]
      exact hw (i+1) (by omega)
    apply rm.closed _ hv _ _ vw
    intro i hi
    by_cases e : i=0
    · subst i
      intro hit
      have edge := hit.resolve_left (fun eq =>
        rm.outside hv 0 (by omega) (.inr (eq ▸ vw)))
      have wu := covers w ⟨edge,rest⟩ ⟨v,hv,vw.symm⟩
      apply hw 0 (by omega)
      rw [h0]
      exact .inr wu
    exact rest i (by omega) hi
  have ts : T ⊆ S := LongHoleSquare.sealSubset keep sub conn yt hy
  have out : u∉T := fun ut => sub ut 0 (by omega) (.inl h0.symm)
  by_contra no
  have short : HolePacking.sealed G (safe G q (c-1)) T := by
    intro v hv z hz vz
    apply cl _ hv _ _ vz
    intro i hi hit
    by_cases lt : i<c
    · exact hz i (by omega) hit
    rw [show i=c by omega] at hit
    have edge := hit.resolve_left (fun eq => sub hv c le_rfl (.inr (eq ▸ vz)))
    have off (k : ℕ) (lk : k<c) := hz k (by omega)
    exact no ⟨z,hq,g,edge,off,LongHoleRoom.cross pc hh hq g yt xy sub conn hv vz edge off,
      fun _ => Iff.rfl⟩
  have room : Room G q T (c-1) := ⟨⟨hq.walk,fun i hi => hq.edge i (by omega),
    fun i k ik kc => hq.far i k ik (by omega)⟩,
    fun _ hv i hi => sub hv i (by omega),short⟩
  obtain ⟨r,e,k,miss⟩ := align hq.walk (le_refl c) l
  have sr : r∈safe G q (c-1) := fun i hi => miss i (by omega) (by omega)
  have rt := e.elim (fun eq => show r∈T from eq.symm ▸ yt)
    (fun d => short _ yt _ sr d.symm)
  have loss : quiet G c (c-1) q r := by
    have eq : hold c (c-1) q = LongHoleRoom.roster c c q := by
      funext i
      simp only [hold,LongHoleRoom.roster,pos,if_pos i.isLt,min_eq_left (by omega : i.val≤c-1)]
    unfold quiet
    rw [eq]
    exact k
  have eq := Set.eq_of_subset_of_ncard_le ts
    (bs T (c-1) ts ⟨by omega,q,r,room,rt,loss⟩).1
  exact out (eq.symm ▸ hu)

end LongHolePin

namespace LongHoleGrow
open LongHoleTrace LongHoleRoom LongHolePair LongHoleFork LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} {c : ℕ} [Fintype V] [DecidableRel G.Adj]
set_option maxHeartbeats 1500000

theorem gain (hc : G.Connected) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (dt : dense G c)
    {p : ℕ → V} {H : Set V} {u a b y : V}
    (h : Rim G c H (front a p) u b)
    (l : bad G (front u (fun i => p (i+1))) y c c) (sy : y ∈ safe G p (c-1)) :
    ∃ v, G.Adj y v ∧ ¬near G v u ∧ G.Adj v a ∧ G.Adj v (p 1) ∧
      ¬near G v b ∧ ∀ i, 2 ≤ i → i ≤ c-1 → ¬near G v (p i) := by
  let q := front u (front b (LongHoleRoom.back (front a p) c))
  have hq := (h.reverse.shift pc).shift pc
  have site (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ c-1) : q (c-i+1) = p i := by
    rw [show c-i+1 = (c-i-1)+1+1 by omega]
    change front a p (c-(c-i-1)) = p i
    rw [show c-(c-i-1)=i+1 by omega]; rfl
  let f (i : Fin c) : Fin c := ⟨if i.val=0 then 0 else c-i.val,by split <;> omega⟩
  have inj : Function.Injective f := by
    intro i k e
    have w := congrArg Fin.val e
    dsimp only [f] at w
    apply Fin.ext
    split_ifs at w <;> omega
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have start : bad G q y c 1 := by
    have eq : (fun i => LongHoleRoom.roster c 1 q (σ i)) =
        LongHoleRoom.roster c c (front u (fun i => p (i+1))) := by
      funext i
      change q (pos 1 (f i).val) = front u (fun j => p (j+1)) (pos c i.val)
      simp only [pos, if_pos i.isLt]
      by_cases z : i.val=0
      · simp [f,z,q,front]
      have fi : (f i).val = c-i.val := if_neg z
      rw [fi,if_neg (by omega),site i.val (by omega) (by omega)]
      rw [show i.val=i.val-1+1 by omega]; rfl
    intro win
    have w := Op606Triangle.reindex σ win
    rw [eq] at w
    exact l w
  obtain ⟨v,e,k,_⟩ := align hq.path.walk (le_refl c) start
  have rim := fill hc pc hh un hq (dt hq) k
  have va : G.Adj v a := by
    have t := rim.link.symm
    change G.Adj v (front a p (c-c)) at t
    rw [Nat.sub_self] at t
    exact t
  have vp : G.Adj v (p 1) := by
    have endq : q c = p 1 := by
      simpa only [Nat.sub_add_cancel (show 1 ≤ c by omega)] using site 1 (by omega) (by omega)
    rw [← endq]
    exact rim.last
  have yv := (e.resolve_left (fun t => sy 1 (by omega) (.inr (t ▸ vp)))).symm
  refine ⟨v,yv,rim.miss 0 (by omega),va,vp,rim.miss 1 (by omega),?_⟩
  intro i lo hi
  rw [← site i (by omega) hi]
  exact rim.miss (c-i+1) (by omega)

end LongHoleGrow

namespace LongHoleUp
open LongHoleTrace LongHoleRoom LongHolePair LongHoleFork LongHoleBeyond LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} {c : ℕ} [Fintype V] [DecidableRel G.Adj]
set_option maxHeartbeats 1500000

theorem start (hc : G.Connected) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (dt : dense G c)
    {p : ℕ → V} {H S : Set V} {a r b : V}
    (h : Rim G c H (front a p) r b) (rm : Room G p S (c-1))
    (hr : r∈S) (k : bad G p r c c) :
    ∃ x j, x∈S ∧ charged G c x ∧ G.Adj x a ∧ ¬near G x b ∧ 0<j ∧ j<c ∧
      bad G (front b (LongHoleRoom.back (front a p) c)) x c j := by
  let q := LongHoleRoom.back (front a p) c
  have site (i : ℕ) (hi : i ≤ c-1) : q i = LongHoleRoom.back p (c-1) i := by
    change front a p (c-i) = p (c-1-i)
    rw [show c-i=c-1-i+1 by omega]; rfl
  have path : Path G q (c-1) :=
    ⟨h.reverse.path.walk,fun i hi => h.reverse.path.edge i (by omega),
      fun i j ij hj => h.reverse.path.far i j ij (by omega)⟩
  have gb : gate G q (c-1) b :=
    ⟨h.reverse.first.1,fun i lo hi => h.reverse.first.2 i lo (by omega)⟩
  have sr : r ∈ safe G q (c-1) := by
    intro i hi
    rw [site i hi]
    exact (reverseRoom rm).outside hr i hi
  have l : bad G q r c c := by
    have eq : LongHoleRoom.roster c c q =
        LongHoleRoom.roster c c (LongHoleRoom.back p (c-1)) := by
      funext i
      simp only [LongHoleRoom.roster,pos,if_pos i.isLt]
      exact site i.val (by omega)
    rw [bad,eq]
    exact LongHoleSquare.turn k
  obtain ⟨x,j,e,s,jc,w⟩ := fromFull pc un path gb sr l
  have sx : x ∈ safe G (LongHoleRoom.back p (c-1)) (c-1) := by
    intro i hi
    rw [← site i hi]
    exact dropSafe pc s i hi
  have xs : x ∈ S := e.elim (fun eq => eq.symm ▸ hr)
    (fun d => (reverseRoom rm).closed _ hr _ sx d.symm)
  have hq := h.reverse.shift pc
  obtain ⟨pj,lj,cx,_,ax,_⟩ :=
    long_hole_unblocked_every_gap_charged G hc c pc hh un dt hq s jc w
  change G.Adj (front a p (c-c)) x at ax
  rw [Nat.sub_self] at ax
  exact ⟨x,j,xs,cx,ax.symm,s 0 (by omega),pj,lj,w⟩

end LongHoleUp

namespace LongHoleUp
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond
  LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {H : Set V} {p : ℕ → V} {a b u y : V}
set_option maxHeartbeats 1600000

theorem hit (hc : G.Connected) (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (hl : ¬HasCopWinStrategy G c) (un : ¬stopped G c) (dt : dense G c)
    (h : Rim G c H (front a p) u b) (l : bad G (front u (fun i => p (i+1))) y c c)
    (sy : y∈safe G p (c-1)) : G.Adj y a ∧ G.Adj y b := by
  let d := front b (LongHoleRoom.back (front a p) c)
  let q := front u d
  have left : Rim G c H d u a := by
    have k := h.reverse.shift pc
    change Rim G c H d u (front a p (c-c)) at k
    rw [Nat.sub_self] at k
    exact k
  have di (i : ℕ) (lo : 0 < i) (hi : i ≤ c) : d i = p (c-i) := by
    cases i with
    | zero => omega
    | succ j =>
      change front a p (c-j) = p (c-(j+1))
      rw [show c-j=c-(j+1)+1 by omega]
      rfl
  have last : d c = p 0 := by rw [di c (by omega) le_rfl, Nat.sub_self]
  have right : Rim G c H q a (p 0) := by
    have k := left.shift pc
    rw [last] at k
    exact k
  have lq : bad G q y c 1 := by
    let f (i : Fin c) : Fin c := ⟨if i.val=0 then 0 else c-i.val,by split <;> omega⟩
    have inj : Function.Injective f := by
      intro i k eq
      have v := congrArg Fin.val eq
      dsimp only [f] at v
      apply Fin.ext
      split_ifs at v <;> omega
    let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
    intro win
    have w := Op606Triangle.reindex σ win
    have eq : (fun i => LongHoleRoom.roster c 1 q (σ i)) =
        LongHoleRoom.roster c c (front u (fun i => p (i+1))) := by
      funext i
      change q (pos 1 (f i).val) = front u (fun j => p (j+1)) (pos c i.val)
      rw [show pos c i.val=i.val from if_pos i.isLt]
      by_cases e : i.val=0
      · have v : (f i).val=0 := if_pos e
        rw [v,e]
        rfl
      have v : (f i).val=c-i.val := if_neg e
      rw [v,show pos 1 (c-i.val)=(c-i.val)+1 from if_neg (by omega)]
      change d (c-i.val) = _
      rw [di _ (by omega) (by omega),Nat.sub_sub_self i.isLt.le]
      have tail (j : ℕ) (hj : 0 < j) : front u (fun k => p (k+1)) j = p j := by
        cases j with
        | zero => omega
        | succ k => rfl
      exact (tail _ (by omega)).symm
    rw [eq] at w
    exact l w
  have yu : ¬near G y u := by
    intro hit
    apply lq
    refine Op606Rotation.covered_win ⟨⟨0,by omega⟩,flip ?_⟩
    exact hit
  have yb : G.Adj y b := by
    by_contra no
    have nb : ¬near G y b := by
      rintro (e|t)
      · exact yu (.inr (e.symm ▸ h.link.symm))
      exact no t
    have sq : y∈safe G q c := by
      rintro (_|i) hi
      · exact yu
      change ¬near G y (d i)
      by_cases e : i=0
      · subst i; exact nb
      rw [di i (by omega) (by omega)]
      exact sy _ (by omega)
    have cy := allCharged hc pc hh un right dt sq (by omega : 1≤c) lq
    exact sy 0 (by omega) (.inr (both right (dt right) cy sq).2.symm)
  have gy : gate G d c y := by
    refine ⟨yb,?_⟩
    intro i lo hi
    rw [di i lo hi]
    exact sy _ (by omega)
  obtain ⟨z,e,lz,_⟩ := align right.path.walk (Nat.zero_le c) lq
  have eq : LongHoleRoom.roster c 0 q = LongHoleRoom.roster c c d := by
    funext i
    unfold LongHoleRoom.roster pos
    rw [if_neg (by omega),if_pos i.isLt]
    rfl
  unfold bad at lz
  rw [eq] at lz
  have kz := fill hc pc hh un left (dt left) lz
  have zp : G.Adj z (p 0) := by rw [← last]; exact kz.last
  have zy := e.resolve_left (fun t => sy 0 (by omega) (.inr (t ▸ zp)))
  have k : Rim G c (sites d y z c) d y z :=
    ⟨left.path,gy,kz.last,kz.miss,zy.symm,fun _ => Iff.rfl⟩
  exact ⟨(LongHoleCross.exchange hc pc hh hl un dt left k).1,yb⟩

end LongHoleUp

namespace LongHoleUp
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {c : ℕ} {a b x u v : V} {H : Set V}
set_option maxHeartbeats 1700000

theorem push (pc : 3≤c) (h : Rim G c H (front a p) u b)
    (j : ℕ) (pj : 0<j) (jc : j<c)
    (l : bad G (front b (LongHoleRoom.back (front a p) c)) x c j) (xu : G.Adj x u) :
    ∃ y, G.Adj y x ∧ ¬near G y u ∧ (∀ i, 1 ≤ i → i ≤ c-1 → ¬near G y (p i)) ∧
      bad G (front u (fun i => p (i+1))) y c c := by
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
  have mv (i : Fin c) : near G (LongHoleRoom.roster c j q i) (D i) := by
    unfold LongHoleRoom.roster
    by_cases zero : i.val=0
    · rw [first i zero,zero,pos,if_pos pj]
      exact .inr h.link.symm
    rw [same i (by omega)]
    exact LongHoleRoom.move (h.reverse.shift pc).path.walk (pos j i.val) i.val
      (by unfold pos; split <;> omega) (by unfold pos; split <;> omega)
  obtain ⟨y,yx,k,m⟩ := LongHolePair.answer (by omega) l mv (by rw [first _ rfl]; exact xu.symm)
  refine ⟨y,yx,?_,?_,fun w => k (Op606Triangle.reindex σ w)⟩
  · have z := m ⟨0,by omega⟩
    rwa [first _ rfl] at z
  intro i lo hi
  have z := m ⟨c-i,by omega⟩
  rw [rest _ (by dsimp; omega)] at z
  simpa only [Nat.sub_sub_self (show i≤c by omega)] using z

variable [Fintype V] [DecidableRel G.Adj]

theorem fresh (hc : G.Connected) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (hl : ¬HasCopWinStrategy G c) (un : ¬stopped G c) (dt : dense G c)
    (h : Rim G c H (front a p) u b) (sx : x∈safe G p (c-1))
    (xu : G.Adj x u) (xb : ¬near G x b) (_va : G.Adj v a) (v1 : G.Adj v (p 1))
    (vu : ¬near G v u) (vb : ¬near G v b)
    (tail : ∀ i, 2 ≤ i → i ≤ c-1 → ¬near G v (p i)) : ¬near G x v := by
  intro hit
  have xv := hit.resolve_left (fun eq => vu (.inr (eq ▸ xu)))
  let t := front b (LongHoleRoom.back (front a p) c)
  let q := front u t
  have idx (i : ℕ) (hi : i+2≤c) : q (i+2)=p (c-i-1) := by
    change front a p (c-i) = _
    rw [show c-i=c-i-1+1 by omega]; rfl
  have endq : q c=p 1 := by
    have w := idx (c-2) (by omega)
    rw [show c-2+2=c by omega,show c-(c-2)-1=1 by omega] at w
    exact w
  have endt : t c=p 0 := by
    have step (i : ℕ) : t (i+1)=front a p (c-i) := rfl
    have w := step (c-1)
    rw [show c-1+1=c by omega,show c-(c-1)=1 by omega] at w
    exact w
  have gx : gate G q c x := by
    refine ⟨xu,?_⟩
    rintro (_|(_|i)) lo hi
    · omega
    · exact xb
    rw [idx i hi]
    exact sx _ (by omega)
  have off (i : ℕ) (hi : i<c) : ¬near G v (q i) := by
    obtain _|(_|i) := i
    · exact vu
    · exact vb
    rw [idx i (by omega)]
    exact tail _ (by omega) (by omega)
  have old := (h.reverse.shift pc).shift pc
  have k : Rim G c (sites q x v c) q x v :=
    ⟨old.path,gx,by rw [endq]; exact v1,off,xv,fun _ => Iff.rfl⟩
  have xt : G.Adj x (t c) := (LongHoleCross.exchange hc pc hh hl un dt old k).1
  rw [endt] at xt
  exact sx 0 (by omega) (.inr xt)

end LongHoleUp

namespace LongHoleUp
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {c : ℕ} {p : ℕ → V} {S H : Set V} {a b r x y u v : V}
set_option maxHeartbeats 1800000

def covers (G : SimpleGraph V) (c : ℕ) (p : ℕ → V) (S : Set V) (u : V) : Prop :=
  ∀ g, gate G p (c-1) g → (∃ w∈S, G.Adj g w) → G.Adj g u

def stock (G : SimpleGraph V) (c : ℕ) (p : ℕ → V) (a b x : V) : Set V :=
  {v | G.Adj v a ∧ G.Adj v (p 1) ∧ ¬near G v b ∧ ¬near G x v ∧
    ∀ i, 2 ≤ i → i ≤ c-1 → ¬near G v (p i)}

omit [Fintype V] [DecidableRel G.Adj] in
theorem center (h : Rim G c H (front a p) u b) (sy : y∈safe G p (c-1))
    (ya : G.Adj y a) (yb : G.Adj y b) :
    Rim G c (sites (front a p) y b c) (front a p) y b := by
  refine ⟨h.path,⟨ya,?_⟩,h.last,h.miss,yb,fun _ => Iff.rfl⟩
  rintro (_|i) lo hi
  · omega
  exact sy i (by omega)

theorem cap (pc : 3≤c) (dt : dense G c) (h : Rim G c H (front a p) u b)
    (cx : charged G c x) (sx : x∈safe G p (c-1)) (xb : ¬near G x b) :
    G.Adj x u := by
  have s : x∈safe G (front b (LongHoleRoom.back (front a p) c)) c := by
    rintro (_|i) hi
    · exact xb
    change ¬near G x (front a p (c-i))
    rw [show c-i=c-1-i+1 by omega]
    exact sx _ (by omega)
  have k := h.reverse.shift pc
  exact (both k (dt k) cx s).1.symm

theorem persist (hc : G.Connected) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (hl : ¬HasCopWinStrategy G c) (un : ¬stopped G c) (dt : dense G c)
    (bs : base G c S) (rm : Room G p S (c-1)) (hu : u∈S) (hy : y∈S)
    (cu : covers G c p S u) (cy : covers G c p S y)
    (h : Rim G c H (front a p) y b) (cx : charged G c x)
    (sx : x∈safe G p (c-1)) (xb : ¬near G x b) (xu : G.Adj x u)
    (l : bad G (front u (fun i => p (i+1))) y c c)
    (w : v∈stock G c p a b x) (uv : G.Adj u v) : G.Adj y v := by
  by_contra no
  obtain ⟨va,v1,vb,xv,tail⟩ := w
  let q := front u (front v (fun i => p (i+1)))
  have hq : Path G q c := by
    refine ⟨frontLine uv (frontLine v1 (fun i => rm.path.walk (i+1))),?_,?_⟩
    · rintro (_|(_|i)) hi
      · exact uv
      · exact v1
      exact rm.path.edge (i+1) (by omega)
    rintro (_|(_|i)) (_|(_|j)) lo hi <;> try omega
    · exact rm.outside hu (j+1) (by omega)
    · exact tail (j+1) (by omega) (by omega)
    exact rm.path.far (i+1) (j+1) (by omega) (by omega)
  have yv : ¬near G y v :=
    fun t => no (t.resolve_left (fun e => rm.outside hy 1 (by omega) (.inr (e.symm ▸ v1))))
  have yu : ¬near G y u := by
    intro e
    apply l
    refine Op606Rotation.covered_win ⟨⟨0,by omega⟩,flip ?_⟩
    change near G y (front u (fun i => p (i+1)) (pos c 0))
    rw [pos,if_pos (by omega)]
    exact e
  have sy : y∈safe G q c := by
    rintro (_|(_|i)) hi
    · exact yu
    · exact yv
    exact rm.outside hy (i+1) (by omega)
  have ly : bad G q y c 1 := by
    have eq : LongHoleRoom.roster c 1 q =
        LongHoleRoom.roster c c (front u (fun i => p (i+1))) := by
      funext i
      rw [LongHoleRoom.roster,LongHoleRoom.roster,pos,pos,if_pos i.isLt]
      rcases i with ⟨_|i,hi⟩
      · rfl
      rw [if_neg (by dsimp;omega)]
      rfl
    rwa [bad,eq]
  have gx : gate G q c x := by
    refine ⟨xu,?_⟩
    rintro (_|(_|i)) lo hi
    · omega
    · exact xv
    exact sx (i+1) (by omega)
  have step (i) (lo : 1 ≤ i) (_hi : i<c) : q (i+1)=p i := by
    cases i with
    | zero => omega
    | succ i => rfl
  have xy := cap pc dt h cx sx xb
  obtain ⟨z,hz⟩ := LongHolePin.apex pc hh bs rm hu hy cu q hq step rfl sy ly gx xy
  have zy := (long_hole_unblocked_every_gap_charged G hc c pc hh un dt hz sy (by omega) ly).2.2.2.2.1
  obtain ⟨t,ct,tu,_,off,tx,ty⟩ := LongHoleAnti.pick hc pc hh hl un dt hz sy xy zy
  have rest (i) (lo : 1 ≤ i) (hi : i≤c-1) : ¬near G t (p i) := by
    rw [← step i lo (by omega)]
    exact off _ (by omega) (by omega)
  have st : t∈safe G p (c-1) := by
    intro i hi e
    by_cases zero : i=0
    · subst i
      have gateT : gate G p (c-1) t :=
        ⟨e.resolve_left (fun eq => rm.outside hu 0 (by omega) (.inr (eq ▸ tu.symm))),rest⟩
      exact ty (.inr (cy t gateT ⟨u,hu,tu⟩))
    exact rest _ (by omega) hi e
  have tb : G.Adj t b := by
    by_contra miss
    exact ty (.inr (cap pc dt h ct st (fun e =>
      miss (e.resolve_left (fun eq => ty (.inr (eq.symm ▸ h.link.symm)))))))
  have ta : G.Adj t a := by
    by_contra miss
    have ft : t∈safe G (front a p) c := by
      rintro (_|i) hi
      · exact fun e => miss (e.resolve_left (fun eq => ty (.inr (eq.symm ▸ h.first.1.symm))))
      exact st i (by omega)
    exact ty (.inr (both h (dt h) ct ft).1.symm)
  exact tx (.inr (cap pc dt (center h st ta tb) cx sx xb).symm)

end LongHoleUp

namespace LongHoleUp
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {c : ℕ} {p : ℕ → V} {S H : Set V} {a b r x y u v : V}
set_option maxHeartbeats 2200000

def core (G : SimpleGraph V) (c : ℕ) (p : ℕ → V) (S : Set V) (r u : V) : Prop :=
  u∈S ∧ ∀ ⦃H a b⦄, Rim G c H (front a p) r b → G.Adj u a ∧ G.Adj u b

theorem guards (hc : G.Connected) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (dt : dense G c) (bs : base G c S)
    (cs : (G.induce S).Connected) (rm : Room G p S (c-1))
    (hr : r∈S) (k : bad G p r c c) (w : core G c p S r u) : covers G c p S u := by
  rintro g ga ⟨z,hz,gz⟩
  obtain ⟨_,b,x,j,_,_,_,_,_,_,_,_,h⟩ :=
    LongHoleGate.enter G hc c pc hh un dt bs cs rm hr k ga hz gz
  exact (w.2 h).1.symm

theorem impossible (hc : G.Connected) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (hl : ¬HasCopWinStrategy G c) (un : ¬stopped G c) (dt : dense G c)
    (bs : base G c S) (cs : (G.induce S).Connected) (rm : Room G p S (c-1))
    (hr : r∈S) (k : bad G p r c c) (h : Rim G c H (front a p) r b) : False := by
  classical
  obtain ⟨x,j,hx,cx,_,xb,pj,jc,l⟩ := start hc pc hh un dt h rm hr k
  have sx := rm.outside hx
  let M (u : V) := {v | v∈stock G c p a b x ∧ G.Adj u v}
  let D := Finset.univ.filter (core G c p S r)
  have ne : D.Nonempty := by
    refine ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr,?_⟩⟩
    intro K a' b' f
    exact ⟨f.first.1,f.link⟩
  obtain ⟨u,mem,top⟩ := Finset.exists_max_image D (fun z => (M z).ncard) ne
  have wu : core G c p S r u := (Finset.mem_filter.mp mem).2
  have cu := guards hc pc hh un dt bs cs rm hr k wu
  have keep {K : Set V} {a' b' : V} (f : Rim G c K (front a' p) r b') :=
    center f (rm.outside wu.1) (wu.2 f).1 (wu.2 f).2
  have f := keep h
  have xu := cap pc dt f cx sx xb
  obtain ⟨y,yx,yu,miss,ly⟩ := push pc f j pj jc l xu
  have sy : y∈safe G p (c-1) := by
    intro i hi e
    by_cases zero : i=0
    · subst i
      have gy : gate G p (c-1) y :=
        ⟨e.resolve_left (fun eq => sx 0 (by omega) (.inr (eq ▸ yx.symm))),miss⟩
      exact yu (.inr (cu y gy ⟨x,hx,yx⟩))
    exact miss _ (by omega) hi e
  have wy : core G c p S r y := by
    refine ⟨rm.closed _ hx _ sy yx.symm,?_⟩
    intro K a' b' h'
    exact hit hc pc hh hl un dt (keep h') ly sy
  have cy := guards hc pc hh un dt bs cs rm hr k wy
  have fy := center h sy (wy.2 h).1 (wy.2 h).2
  have sub : M u ⊆ M y := by
    rintro v ⟨w,e⟩
    exact ⟨w,persist hc pc hh hl un dt bs rm wu.1 wy.1 cu cy fy cx sx xb xu ly w e⟩
  have eq := Set.eq_of_subset_of_ncard_le sub (top y
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,wy⟩))
  obtain ⟨v,yv,vu,va,v1,vb,tail⟩ := LongHoleGrow.gain hc pc hh un dt f ly sy
  have xv := fresh hc pc hh hl un dt f sx xu xb va v1 vu vb tail
  have vm : v∈M y := ⟨⟨va,v1,vb,xv,tail⟩,yv⟩
  rw [← eq] at vm
  exact vu (.inr vm.2.symm)

theorem sparse (hc : G.Connected) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (hl : ¬HasCopWinStrategy G c) (un : ¬stopped G c) : ¬dense G c := by
  intro dt
  let x := hc.nonempty.some
  let q := fun (_ : ℕ) => x
  obtain ⟨z,t⟩ : ∃ z, ¬CopsCanWinFrom G c (LongHoleLocal.hold c 0 q) z := by
    by_contra! win
    exact hl ⟨_,win⟩
  have free : z ∈ safe G q 0 := by
    intro i hi hit
    exact t (Op606Rotation.covered_win ⟨⟨0,by omega⟩,flip hit⟩)
  have h : Path G q 0 :=
    ⟨fun _ => .inl rfl,fun i hi => by omega,fun i j ij hj => by omega⟩
  have e : full G c 0 (safe G q 0) :=
    ⟨by omega,q,z,⟨h,Set.Subset.rfl,fun _ _ _ e _ => e⟩,free,t⟩
  obtain ⟨S,p,r,a,v,_,bs,cs,rm,hr,k,ga,hv,av⟩ := shrink hc e
  obtain ⟨_,b,w,j,_,_,_,_,_,_,_,_,f⟩ := LongHoleGate.enter G hc c pc hh un dt bs cs rm hr k ga hv av
  exact impossible hc pc hh hl un dt bs cs rm hr k f

end LongHoleUp

theorem long_hole_unblocked_forces_sparse_charge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (c : ℕ) (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (hl : ¬HasCopWinStrategy G c) (un : ¬LongHoleFork.stopped G c) :
    ∃ (H : Set V) (p : ℕ → V) (a b : V), LongHoleCircuit.Rim G c H p a b ∧
      ∃ x, LongHoleBeyond.charged G c x ∧
        ∀ u∈H, ∀ v∈H, G.Adj x u → G.Adj x v → u=v := by
  apply Classical.byContradiction
  intro no
  apply LongHoleUp.sparse hc pc hh hl un
  intro H p a b h x cx
  by_contra miss
  refine no ⟨H,p,a,b,h,x,cx,?_⟩
  intro u hu v hv xu xv
  exact Classical.byContradiction (fun ne => miss ⟨u,hu,v,hv,ne,xu,xv⟩)
