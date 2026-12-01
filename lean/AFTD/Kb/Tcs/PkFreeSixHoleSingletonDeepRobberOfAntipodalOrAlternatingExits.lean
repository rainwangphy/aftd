import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfSiteMeetingNonantipodalExits
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberAntipodalExits
import AFTD.Kb.Tcs.PkFreeCopBoundOfHighDegreeTriangleVerticesComplementAcyclic
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberDegreeBelowTwiceLength
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.C
import AFTD.Kb.GameTheoryEconomics.Arena
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Bit

/-!
# pk_free_six_hole_singleton_deep_robber_of_antipodal_or_alternating_exits

Topic: graphs   Node: 4fb1347b6ce4

Provenance: helper lemma. OP-606, arXiv:2610.36290. Experiments 45869, 45878, 45884–45888.

Three cops on consecutive sites of an induced six-cycle in a connected graph without an induced six-vertex path capture a far robber if each exit touches precisely one antipodal pair or precisely one of the two alternating triples. Both alternating triples may occur together.
-/

namespace Op606Tableau

structure Three where
  a : Nat
  b : Nat
  c : Nat
deriving Repr, DecidableEq

def Three.atSite (t : Three) : Fin 3 → Nat
  | 0 => t.a
  | 1 => t.b
  | _ => t.c

def row (s : Nat) : Three := ⟨(s+3)%6,(s+4)%6,(s+5)%6⟩

def contact (k : Fin 5) (i : Fin 6) : Bool :=
  if k.val < 3 then decide (i.val%3=k.val) else decide (i.val%2=k.val-3)

abbrev Mem := Nat → Nat → Option Bool

def put (m : Mem) (i j : Nat) (b : Bool) : Mem := fun u v =>
  if (u=i ∧ v=j) ∨ (u=j ∧ v=i) then some b else m u v

def see (m : Mem) (i j : Nat) (b : Bool) : Bool := m i j == some b

def Real {V : Type*} (G : SimpleGraph V) (x : Nat → V) (n : Nat) (m : Mem) : Prop :=
  ∀ i j b, m i j=some b → i<n ∧ j<n ∧ (G.Adj (x i) (x j) ↔ b=true)

theorem Real.set {V : Type*} {G : SimpleGraph V} {x : Nat → V} {n m i j b}
    (h : Real G x n m) (hi : i<n) (hj : j<n) (adj : G.Adj (x i) (x j) ↔ b=true) :
    Real G x n (put m i j b) := by
  intro u v e get
  unfold put at get
  split at get
  next alt =>
    have eq := Option.some.inj get
    subst e
    rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hi,hj,adj⟩
    · exact ⟨hj,hi,(G.adj_comm _ _).trans adj⟩
  next => exact h _ _ _ get

theorem Real.edge {V : Type*} {G : SimpleGraph V} {x : Nat → V} {n m}
    (h : Real G x n m) {i j} (e : see m i j true=true) : G.Adj (x i) (x j) :=
  (h i j true (by simpa [see] using e)).2.2.mpr rfl

theorem Real.nonedge {V : Type*} {G : SimpleGraph V} {x : Nat → V} {n m}
    (h : Real G x n m) {i j} (e : see m i j false=true) : ¬G.Adj (x i) (x j) :=
  fun a => Bool.noConfusion ((h i j false (by simpa [see] using e)).2.2.mp a)

theorem Real.extend {V : Type*} {G : SimpleGraph V} {x : Nat → V} {n m}
    (h : Real G x n m) (y : V) : Real G (Function.update x n y) (n+1) m := by
  intro i j b e
  obtain ⟨hi,hj,adj⟩ := h i j b e
  rw [Function.update_of_ne (ne_of_lt hi),Function.update_of_ne (ne_of_lt hj)]
  exact ⟨by omega,by omega,adj⟩

structure Arena {V : Type*} (G : SimpleGraph V) (x : Nat → V) : Prop where
  free : IsPkFree G 6
  types : ∀ z, G.Adj (x 6) z → ∃ k : Fin 5, ∀ j : Fin 6, G.Adj z (x j.val) ↔ contact k j=true
  start : ∀ s : Fin 6, ¬ CopsCanWinFrom G 3 (fun i => x ((row s.val).atSite i)) (x 6)

theorem row_small (s : Fin 6) (i : Fin 3) : (row s.val).atSite i<6 := by
  fin_cases i <;> exact Nat.mod_lt _ (by decide)

theorem Arena.extend {V : Type*} {G : SimpleGraph V} {x : Nat → V} {n : Nat}
    (h : Arena G x) (hn : 6<n) (y : V) : Arena G (Function.update x n y) := by
  have small (i : Nat) (le : i≤6) : Function.update x n y i=x i :=
    Function.update_of_ne (by omega) ..
  refine ⟨h.free,?_,?_⟩
  · intro z e
    rw [small 6 (by omega)] at e
    obtain ⟨k,hk⟩ := h.types z e
    exact ⟨k,fun j => (by rw [small j.val (by have:=j.isLt; omega)]; exact hk j)⟩
  · intro s
    have eq : (fun i => Function.update x n y ((row s.val).atSite i)) =
        (fun i => x ((row s.val).atSite i)) := funext fun i => small _ (Nat.le_of_lt (row_small s i))
    simpa only [eq,small 6 (by omega)] using h.start s

def badType (m : Mem) (u : Nat) : Bool :=
  see m 6 u true && decide (∀ k : Fin 5, ∃ j : Fin 6, m u j.val=some (!(contact k j)))

theorem badType_false {V : Type*} {G : SimpleGraph V} {x : Nat → V} {n m u}
    (a : Arena G x) (h : Real G x n m) (hit : badType m u=true) : False := by
  simp only [badType, Bool.and_eq_true, decide_eq_true_eq] at hit
  obtain ⟨k,sig⟩:=a.types _ (h.edge hit.1)
  obtain ⟨j,fail⟩:=hit.2 k
  have eq := (sig j).symm.trans ((h _ _ _ fail).2.2)
  cases e : contact k j <;> simp [e] at eq

def pathOK (m : Mem) (a b c d e f : Nat) : Bool :=
  see m a b true && see m b c true && see m c d true && see m d e true && see m e f true &&
  see m a c false && see m a d false && see m a e false && see m a f false &&
  see m b d false && see m b e false && see m b f false &&
  see m c e false && see m c f false && see m d f false

theorem path_false {V : Type*} {G : SimpleGraph V} {x : Nat → V} {n m a b c d e f}
    (hp : IsPkFree G 6) (h : Real G x n m) (hit : pathOK m a b c d e f=true) : False := by
  simp only [pathOK, Bool.and_eq_true] at hit
  rcases hit with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ab,bc⟩,cd⟩,de⟩,ef⟩,ac⟩,ad⟩,ae⟩,af⟩,bd⟩,be⟩,bf⟩,ce⟩,cf⟩,df⟩
  exact Op606Pure.path6 G hp _ _ _ _ _ _ (h.edge ab) (h.edge bc) (h.edge cd) (h.edge de)
    (h.edge ef) (h.nonedge ac) (h.nonedge ad) (h.nonedge ae) (h.nonedge af)
    (h.nonedge bd) (h.nonedge be) (h.nonedge bf) (h.nonedge ce) (h.nonedge cf) (h.nonedge df)

def legal (m : Mem) (c d : Three) : Bool :=
  decide (∀ i : Fin 3, c.atSite i=d.atSite i ∨ m (c.atSite i) (d.atSite i)=some true)

def touches (m : Mem) (c : Three) (r : Nat) : Bool :=
  decide (∃ i : Fin 3, m (c.atSite i) r=some true)

def small (n : Nat) (d : Three) : Bool := decide (d.a<n ∧ d.b<n ∧ d.c<n)

def after (m : Mem) (n r : Nat) (d : Three) : Mem :=
  put (put (put (put m n r true) n d.a false) n d.b false) n d.c false

def Lost {V : Type*} (G : SimpleGraph V) (x : Nat → V) (c : Three) (r : Nat) :=
  ¬CopsCanWinFrom G 3 (fun i => x (c.atSite i)) (x r)

theorem advance {V : Type*} {G : SimpleGraph V} {x : Nat → V} {n m r c d}
    (h : Real G x n m) (hr : r<n) (hd : small n d=true)
    (lose : Lost G x c r) (go : legal m c d=true) (cover : touches m d r=true) :
    ∃ y : V, let x' := Function.update x n y
             Real G x' (n+1) (after m n r d) ∧ Lost G x' d n := by
  classical
  simp only [small,decide_eq_true_eq] at hd
  have bd (i : Fin 3) : d.atSite i<n := by
    fin_cases i <;> first | exact hd.1 | exact hd.2.1 | exact hd.2.2
  have valid (i : Fin 3) : x (d.atSite i)=x (c.atSite i) ∨ G.Adj (x (c.atSite i)) (x (d.atSite i)) := by
    rcases (of_decide_eq_true go) i with eq|edge
    · exact Or.inl (congrArg x eq.symm)
    · exact Or.inr (h.edge (by simpa [see] using edge))
  have ex : ∃ y, (y=x r ∨ G.Adj (x r) y) ∧ ¬CopsCanWinFrom G 3 (fun i => x (d.atSite i)) y := by
    by_contra! none
    exact lose (.step _ _ _ valid none)
  obtain ⟨y,mv,lost⟩:=ex
  have safe (i : Fin 3) : ¬G.Adj (x (d.atSite i)) y :=
    fun e => lost (Op606Rotation.covered_win ⟨i,Or.inr e⟩)
  obtain ⟨j,cover⟩:=of_decide_eq_true cover
  have xy := mv.resolve_left (fun eq => safe j (eq ▸ h.edge (by simpa [see] using cover)))
  let x' := Function.update x n y
  have same (i : Nat) (hi : i<n) : x' i=x i := Function.update_of_ne (ne_of_lt hi) ..
  have fresh : x' n=y := Function.update_self ..
  have rel : G.Adj (x' n) (x' r) ↔ true=true := by simp [fresh,same r hr,xy.symm]
  have miss (i : Fin 3) : G.Adj (x' n) (x' (d.atSite i)) ↔ false=true := by
    rw [fresh,same _ (bd i)]
    exact iff_of_false (fun e => safe i e.symm) (by decide)
  have h1 := (h.extend y).set (i:=n) (j:=r) (by omega) (by omega) rel
  have h2 := h1.set (i:=n) (j:=d.a) (by omega) (by omega) (miss 0)
  have h3 := h2.set (i:=n) (j:=d.b) (by omega) (by omega) (miss 1)
  have h4 := h3.set (i:=n) (j:=d.c) (by omega) (by omega) (miss 2)
  refine ⟨y,h4,?_⟩
  change ¬CopsCanWinFrom G 3 (fun i => x' (d.atSite i)) (x' n)
  simpa only [fresh,same _ (bd _)] using lost

inductive Cert where
  | branch (i j : Nat) (yes no : Cert)
  | path (a b c d e f : Nat)
  | type (i : Nat)
  | first (s : Nat) (dest : Three) (child : Cert)
  | next (dest : Three) (child : Cert)

def check (t : Cert) (m : Mem) (n : Nat) (c : Three) (r : Nat) : Bool :=
  match t with
  | .path a b c d e f => pathOK m a b c d e f
  | .type i => badType m i
  | .branch i j yes no => decide (i<n ∧ j<n) && check yes (put m i j true) n c r &&
      check no (put m i j false) n c r
  | .first s d k => decide (s<6) && small n d && legal m (row s) d && touches m d 6 &&
      check k (after m n 6 d) (n+1) d n
  | .next d k => decide (r<n) && small n d && legal m c d && touches m d r &&
      check k (after m n r d) (n+1) d n

theorem sound (t : Cert) {V : Type*} {G : SimpleGraph V} {x : Nat → V} {m n c r}
    (hn : 6<n) (a : Arena G x) (h : Real G x n m) (l : Lost G x c r)
    (ok : check t m n c r=true) : False := by
  induction t generalizing x m n c r with
  | path => exact path_false a.free h ok
  | type => exact badType_false a h ok
  | branch i j yes no ihY ihN =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases e : G.Adj (x i) (x j)
    · exact ihY hn a (h.set ok.1.1.1 ok.1.1.2 (by simp [e])) l ok.1.2
    · exact ihN hn a (h.set ok.1.1.1 ok.1.1.2 (by simp [e])) l ok.2
  | first s d k ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨y,h',l'⟩:=advance h hn ok.1.1.1.2 (a.start ⟨s,ok.1.1.1.1⟩) ok.1.1.2 ok.1.2
    exact ih (by omega) (a.extend hn y) h' l' ok.2
  | next d k ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨y,h',l'⟩:=advance h ok.1.1.1.1 ok.1.1.1.2 l ok.1.1.2 ok.1.2
    exact ih (by omega) (a.extend hn y) h' l' ok.2

end Op606Tableau

namespace Op606Tableau

abbrev Typed {V : Type*} {G : SimpleGraph V} (f : SimpleGraph.cycleGraph 6 ↪g G)
    (k : Fin 5) (z : V) := ∀ j : Fin 6, G.Adj z (f j) ↔ contact k j=true

theorem in_types {V : Type*} {G : SimpleGraph V} {f : SimpleGraph.cycleGraph 6 ↪g G} {z : V}
    (ht : (∃ a : Fin 3, Op606Pure.signature f a z) ∨
        ∃ e : Fin 2, ∀ i : Fin 6, G.Adj z (f i) ↔ i.val%2=e.val) :
    ∃ k : Fin 5, Typed f k z := by
  rcases ht with ⟨a,ha⟩|⟨e,he⟩
  · refine ⟨⟨a.val,by have:=a.isLt; omega⟩,fun j => (ha j).trans ?_⟩
    simp [contact, Op606Pure.grp,Fin.ext_iff,a.isLt]
  · refine ⟨⟨e.val+3,by have:=e.isLt; omega⟩,fun j => (he j).trans ?_⟩
    simp [contact]

theorem reps {V : Type*} {G : SimpleGraph V} (hc : G.Connected) (hp : IsPkFree G 6)
    (f : SimpleGraph.cycleGraph 6 ↪g G) (r : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (types : ∀ z, G.Adj r z → ∃ k : Fin 5, Typed f k z)
    (lose : ¬CopsCanWinFrom G 3 (Op606Rotation.block f) r) :
    (∀ z, G.Adj r z → ∃ j, G.Adj z (f j)) ∧
      ∀ k : Fin 5, ∃ z, G.Adj r z ∧ Typed f k z := by
  classical
  have hit : ∀ k : Fin 5, ∃ i : Fin 6, contact k i=true := by decide
  have single z (rz : G.Adj r z) : ∃ i, G.Adj z (f i) := by
    obtain ⟨k,h⟩:=types z rz
    obtain ⟨i,e⟩:=hit k
    exact ⟨i,(h i).mpr e⟩
  refine ⟨single,?_⟩
  intro k
  by_cases pure : k.val<3
  · let b : Fin 6 := ⟨k.val,by omega⟩
    obtain ⟨p,_,ht,_,_,_⟩:=Op606GateCount.two G hc (by decide) hp f r far single lose b
    obtain ⟨t,pt⟩:=types p ht.1
    have pin : ∀ (t k : Fin 5) (b : Fin 6), k.val<3 → b.val=k.val →
        contact t b=true → contact t (3+b)=true → t=k := by decide
    have eq := pin t k b pure rfl ((pt b).mp ht.2.1) ((pt (3+b)).mp ht.2.2.1)
    exact ⟨p,ht.1,eq ▸ pt⟩
  · by_contra! none
    let s : Fin 6 := if k.val=3 then 1 else 0
    let g := Op606Rotation.turn f s
    have lost := Op606GateCount.turn_loses G (by decide) hp f r far single lose s
    apply lost
    apply pk_free_six_hole_singleton_deep_robber_of_site_meeting_nonantipodal_exits G hc hp g r
    · intro i
      exact far (i+s)
    · intro z rz miss
      obtain ⟨t,pt⟩:=types z rz
      have ne : t≠k := by rintro rfl; exact none _ rz pt
      have n0 : contact t (0+s)=false := by
        apply Bool.eq_false_iff.mpr
        exact fun eq => miss ((pt _).mpr eq)
      have keep : ∀ (k t : Fin 5) (s : Fin 6), ¬k.val<3 → s=(if k.val=3 then 1 else 0) →
          t≠k → contact t (0+s)=false →
          (∀ i : Fin 6, contact t (i+s)=true ↔ Op606Pure.grp i=1) ∨
          (∀ i : Fin 6, contact t (i+s)=true ↔ Op606Pure.grp i=2) := by decide
      rcases keep k t s pure rfl ne n0 with h|h
      · left; exact fun i => (pt (i+s)).trans (h i)
      · right; exact fun i => (pt (i+s)).trans (h i)

def pairIndex (i j : Nat) : Nat :=
  if i=0 then j-1 else if i=1 then j+2 else if i=2 then j+4 else 9

def baseEdge (code i j : Nat) : Bool :=
  let a := min i j
  let b := max i j
  if a=b then false
  else if b<6 then decide (b=a+1 ∨ (a=0 ∧ b=5))
  else if a<6 then
    if b=6 then false else contact ⟨(b-7)%5,Nat.mod_lt _ (by decide)⟩ ⟨a%6,Nat.mod_lt _ (by decide)⟩
  else if a=6 then true else code.testBit (pairIndex (a-7) (b-7))

def initial (code : Nat) : Mem := fun i j =>
  if i<12 ∧ j<12 then some (baseEdge code i j) else none

def Prohibits.{u} (code : Nat) : Prop := ∀ {V : Type u} {G : SimpleGraph V} {x : Nat → V},
  Arena G x → Real G x 12 (initial code) → False

theorem certified (code : Nat) (tree : Cert)
    (ok : check tree (initial code) 12 (row 0) 6=true) : Prohibits code := by
  intro V G x a h
  exact sound tree (by decide) a h (a.start 0) ok

def end1 : Fin 10 → Fin 5 := ![0,0,0,0,1,1,1,2,2,3]
def end2 : Fin 10 → Fin 5 := ![1,2,3,4,2,3,4,3,4,4]

def marks {V : Type*} {G : SimpleGraph V} (f : SimpleGraph.cycleGraph 6 ↪g G) (r : V)
    (p : Fin 5 → V) (i : Nat) : V :=
  if h : i<6 then f ⟨i,h⟩ else if i=6 then r else p ⟨(i-7)%5,Nat.mod_lt _ (by decide)⟩

theorem site {V : Type*} {G : SimpleGraph V} (f : SimpleGraph.cycleGraph 6 ↪g G) (r : V)
    (p : Fin 5 → V) (i : Fin 6) : marks f r p i.val=f i := by simp [marks,i.isLt]

theorem middle {V : Type*} {G : SimpleGraph V} (f : SimpleGraph.cycleGraph 6 ↪g G) (r : V)
    (p : Fin 5 → V) : marks f r p 6=r := by simp [marks]

theorem gate {V : Type*} {G : SimpleGraph V} (f : SimpleGraph.cycleGraph 6 ↪g G) (r : V)
    (p : Fin 5 → V) (i : Fin 5) : marks f r p (7+i.val)=p i := by
  simp [marks,i.isLt,Nat.mod_eq_of_lt,show ¬7+i.val<6 by omega,show ¬7+i.val=6 by omega]

theorem represent {V : Type*} {G : SimpleGraph V} (f : SimpleGraph.cycleGraph 6 ↪g G) (r : V)
    (p : Fin 5 → V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i)) (rp : ∀ k, G.Adj r (p k))
    (sig : ∀ k, Typed f k (p k)) : ∃ code : Fin 1024, Real G (marks f r p) 12 (initial code.val) := by
  classical
  let digits (a : Fin 10) := decide (G.Adj (p (end1 a)) (p (end2 a)))
  let code := Nat.ofBits digits
  have saved (a : Fin 10) : code.testBit a.val=digits a := Nat.testBit_ofBits_lt _ _ a.isLt
  refine ⟨⟨code,Nat.ofBits_lt_two_pow digits⟩,?_⟩
  have pairs (i j : Fin 5) (lt : i<j) : ∃ a : Fin 10, end1 a=i ∧ end2 a=j ∧
      pairIndex i.val j.val=a.val := by
    have all : ∀ i j : Fin 5, i<j → ∃ a : Fin 10, end1 a=i ∧ end2 a=j ∧ pairIndex i.val j.val=a.val := by decide
    exact all i j lt
  have cycle : ∀ i j : Fin 6, (SimpleGraph.cycleGraph 6).Adj i j ↔
      baseEdge 0 i.val j.val=true := by decide
  have low (i j : Fin 6) : baseEdge code i.val j.val=baseEdge 0 i.val j.val := by
    simp only [baseEdge,if_pos (max_lt i.isLt j.isLt)]
  have cross (i : Fin 6) (k : Fin 5) : baseEdge code i.val (7+k.val)=contact k i := by
    have il:=i.isLt; have kl:=k.isLt
    simp [baseEdge,min_eq_left (show i.val≤7+k.val by omega),max_eq_right (show i.val≤7+k.val by omega),
      show i.val≠7+k.val by omega,show ¬7+k.val<6 by omega,show 7+k.val≠6 by omega,il,Nat.mod_eq_of_lt kl,Nat.mod_eq_of_lt il]
  have across (i j : Nat) (hi : i<12) (hj : j<12) (le : i≤j) :
      G.Adj (marks f r p i) (marks f r p j) ↔ baseEdge code i j=true := by
    by_cases eq : i=j
    · subst j; simp [baseEdge]
    by_cases a : i<6
    · let v : Fin 6 := ⟨i,a⟩
      change G.Adj (marks f r p v.val) _ ↔ _
      rw [site]
      by_cases b : j<6
      · let w : Fin 6 := ⟨j,b⟩
        change G.Adj (f v) (marks f r p w.val) ↔ baseEdge code v.val w.val=true
        rw [site, f.map_rel_iff, low]
        exact cycle v w
      by_cases b6 : j=6
      · subst j
        rw [middle]
        exact iff_of_false (fun e => (far v).2 e.symm) (by simp [baseEdge,min_eq_left le,max_eq_right le,eq,a])
      · let k : Fin 5 := ⟨j-7,by omega⟩
        have ej : j=7+k.val := by change j=7+(j-7); omega
        rw [ej,gate,cross v k]
        exact (G.adj_comm _ _).trans (sig k v)
    · by_cases ir : i=6
      · subst i
        let k : Fin 5 := ⟨j-7,by omega⟩
        have ej : j=7+k.val := by change j=7+(j-7); omega
        rw [ej,middle,gate]
        simp [baseEdge,rp,show 6≤7+k.val by omega,show 6≠7+k.val by omega,
          show ¬7+k.val<6 by omega]
      · let k : Fin 5 := ⟨i-7,by omega⟩
        let l : Fin 5 := ⟨j-7,by omega⟩
        obtain ⟨a,ka,la,idx⟩:=pairs k l (by change i-7<j-7; omega)
        have ei : i=7+k.val := by change i=7+(i-7); omega
        have ej : j=7+l.val := by change j=7+(j-7); omega
        have bit : code.testBit (pairIndex k.val l.val)=decide (G.Adj (p k) (p l)) := by
          rw [idx,saved]; simp only [digits,ka,la]
        have be : baseEdge code i j=code.testBit (pairIndex k.val l.val) := by
          simp [baseEdge,min_eq_left le,max_eq_right le,eq,show ¬j<6 by omega,show ¬i<6 by omega,ir,k,l]
        rw [be,bit,ei,ej,gate,gate,decide_eq_true_eq]
  intro i j b e
  unfold initial at e
  split at e
  next both =>
    obtain ⟨hi,hj⟩:=both
    cases Option.some.inj e
    refine ⟨hi,hj,?_⟩
    by_cases le : i≤j
    · exact across i j hi hj le
    have swap : baseEdge code i j=baseEdge code j i := by simp only [baseEdge,min_comm i j,max_comm i j]
    rw [swap,G.adj_comm]
    exact across j i hj hi (by omega)
  next => contradiction

theorem of_diagrams.{u} {V : Type u} (G : SimpleGraph V) (hc : G.Connected) (hp : IsPkFree G 6)
    (f : SimpleGraph.cycleGraph 6 ↪g G) (r : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (types : ∀ z, G.Adj r z → (∃ a : Fin 3, Op606Pure.signature f a z) ∨
      ∃ e : Fin 2, ∀ i : Fin 6, G.Adj z (f i) ↔ i.val%2=e.val)
    (all : ∀ code : Fin 1024, Prohibits.{u} code.val) : CopsCanWinFrom G 3 (Op606Rotation.block f) r := by
  classical
  by_contra lose
  have ht z (e : G.Adj r z) := in_types (types z e)
  obtain ⟨single,hs⟩:=reps hc hp f r far ht lose
  choose p rp sig using hs
  obtain ⟨code,real⟩:=represent f r p far rp sig
  apply all code (x:=marks f r p) _ real
  refine ⟨hp,?_,?_⟩
  · simpa only [middle,site] using ht
  · intro s
    have eq : (fun i : Fin 3 => marks f r p ((row s.val).atSite i)) =
        Op606Rotation.block (Op606Rotation.turn f s) := by
      funext i
      have loc : ∀ (s : Fin 6) (i : Fin 3), (row s.val).atSite i=
          ((⟨i.val+3,by have:=i.isLt; omega⟩ : Fin 6)+s).val := by decide
      rw [loc,site]; rfl
    rw [eq,middle]
    exact Op606GateCount.turn_loses G (by decide) hp f r far single lose s

end Op606Tableau

namespace Op606Tableau

universe u

def changeSite (s i : Nat) : Nat :=
  if i<6 then (s%6 + (if s<6 then i else 6-i))%6
  else if i=6 then 6
  else if i<10 then 7+(s%6+(if s<6 then i-7 else 6-(i-7)))%3
  else 10+(s%6+(i-10))%2

def turnSite (s : Fin 12) (i : Fin 6) : Fin 6 :=
  ⟨(s.val%6+(if s.val<6 then i.val else 6-i.val))%6,Nat.mod_lt _ (by decide)⟩

theorem site_symmetries :
    (∀ (s : Fin 12) (i : Fin 12), changeSite s.val i.val<12) ∧
    (∀ s : Fin 12, changeSite s.val 6=6) ∧
    (∀ (s : Fin 12) (i : Fin 6), changeSite s.val i.val=(turnSite s i).val) ∧
    (∀ (s : Fin 12) (k : Fin 5), ∃ l : Fin 5, ∀ i : Fin 6, contact k (turnSite s i)=contact l i) ∧
    (∀ (s : Fin 12) (t : Fin 6), ∃ v : Fin 6,
      (∀ i : Fin 3, changeSite s.val ((row t.val).atSite i)=(row v.val).atSite i) ∨
      (∀ i : Fin 3, changeSite s.val ((row t.val).atSite i.rev)=(row v.val).atSite i)) := by decide

theorem via (code rep : Nat) (s : Fin 12)
    (agree : ∀ i j : Fin 12,
      baseEdge rep i.val j.val=baseEdge code (changeSite s.val i.val) (changeSite s.val j.val))
    (won : Prohibits.{u} rep) : Prohibits.{u} code := by
  intro V G x a h
  obtain ⟨hb,mid,site',types,rows⟩:=site_symmetries
  let x' := fun i => x (changeSite s.val i)
  have arena : Arena G x' := by
    refine ⟨a.free,?_,?_⟩
    · intro z e
      change G.Adj (x (changeSite s.val 6)) z at e
      rw [mid] at e
      obtain ⟨k,hs⟩:=a.types z e
      obtain ⟨l,eq⟩:=types s k
      refine ⟨l,fun j => ?_⟩
      change G.Adj z (x (changeSite s.val j.val)) ↔ contact l j=true
      rw [site',← eq]
      exact hs _
    · intro t w
      obtain ⟨v,hv|hv⟩:=rows s t
      · apply a.start v
        simpa only [x',hv,mid] using w
      · apply a.start v
        have rev := Op606Triangle.reindex Fin.revPerm w
        change CopsCanWinFrom G 3 (fun i => x (changeSite s.val ((row t.val).atSite i.rev)))
          (x (changeSite s.val 6)) at rev
        simpa only [hv,mid] using rev
  apply won arena
  intro i j b get
  unfold initial at get
  split at get
  next yes =>
    obtain ⟨hi,hj⟩:=yes
    cases Option.some.inj get
    let u : Fin 12 := ⟨i,hi⟩
    let v : Fin 12 := ⟨j,hj⟩
    have prev : initial code (changeSite s.val i) (changeSite s.val j)=
        some (baseEdge code (changeSite s.val i) (changeSite s.val j)) := by
      exact if_pos ⟨hb s u,hb s v⟩
    refine ⟨hi,hj,?_⟩
    change G.Adj (x (changeSite s.val i)) (x (changeSite s.val j)) ↔ baseEdge rep u.val v.val=true
    rw [agree u v]
    exact (h _ _ _ prev).2.2
  next => contradiction

end Op606Tableau

namespace Op606Tableau

def tree0 : Cert := (.first 2 ⟨9,0,1⟩ (.branch 12 2 (.branch 12 5 (.branch 12 3 (.type 12) (.branch 12 4 (.type 12) (.branch 12 7 (.branch 12 8 (.branch 12 10 (.branch 12 11 (.first 0 ⟨2,10,12⟩ (.branch 13 0 (.branch 13 4 (.type 13) (.branch 13 3 (.branch 13 9 (.path 12 10 4 3 13 9) (.branch 13 5 (.type 13) (.branch 13 1 (.path 4 5 9 2 1 13) (.branch 13 8 (.path 2 9 5 0 13 8) (.path 12 8 1 0 13 3))))) (.path 0 13 6 12 2 3))) (.branch 13 1 (.branch 13 4 (.branch 13 9 (.path 12 10 0 1 13 9) (.branch 13 5 (.type 13) (.branch 13 3 (.path 9 5 0 1 13 3) (.branch 13 7 (.path 2 9 5 0 7 13) (.path 12 7 0 1 13 4))))) (.branch 13 3 (.path 12 10 0 1 13 3) (.path 3 4 10 0 1 13))) (.path 0 1 2 12 6 13)))) (.path 3 11 1 0 10 12)) (.branch 12 11 (.path 4 10 0 1 11 12) (.first 0 ⟨11,10,12⟩ (.branch 13 0 (.branch 13 3 (.branch 13 1 (.type 13) (.branch 13 2 (.type 13) (.branch 13 8 (.branch 13 4 (.path 12 2 1 0 13 4) (.branch 13 5 (.path 1 2 10 4 5 13) (.branch 13 9 (.branch 13 7 (.path 7 13 8 1 2 10) (.next ⟨6,10,7⟩ (.branch 14 4 (.branch 14 0 (.branch 14 2 (.branch 14 11 (.branch 14 8 (.branch 14 5 (.path 7 6 10 2 14 5) (.path 5 4 14 13 6 7)) (.path 8 6 7 0 14 2)) (.path 11 6 7 0 14 2)) (.branch 14 1 (.path 7 6 10 2 1 14) (.path 1 2 10 4 14 13))) (.branch 14 1 (.path 6 7 0 1 14 4) (.branch 14 2 (.path 7 0 1 2 14 4) (.path 2 1 0 13 14 4)))) (.branch 14 3 (.branch 14 0 (.branch 14 5 (.path 10 6 7 3 14 5) (.path 5 4 10 6 13 14)) (.branch 14 5 (.path 3 14 5 0 10 6) (.path 5 4 10 6 13 14))) (.branch 14 2 (.branch 14 5 (.path 6 7 3 2 14 5) (.path 5 4 10 2 14 13)) (.branch 14 1 (.path 6 7 3 2 1 14) (.path 1 2 10 6 13 14))))))) (.path 2 9 5 0 13 8)))) (.path 12 8 1 0 13 3)))) (.branch 13 2 (.branch 13 4 (.branch 13 1 (.type 13) (.branch 13 7 (.branch 13 5 (.type 13) (.path 5 11 1 2 13 7)) (.branch 13 8 (.path 11 3 7 0 13 8) (.branch 13 9 (.path 3 11 1 0 13 9) (.branch 13 5 (.type 13) (.next ⟨1,10,2⟩ (.branch 14 0 (.branch 14 3 (.branch 14 8 (.branch 14 5 (.path 5 14 8 1 2 10) (.branch 14 9 (.branch 14 11 (.path 5 11 14 13 2 10) (.path 5 11 1 2 13 14)) (.path 2 9 5 0 14 8))) (.branch 14 4 (.branch 14 6 (.type 14) (.path 6 8 1 0 14 3)) (.branch 14 12 (.branch 14 6 (.branch 14 11 (.path 8 4 10 0 14 11) (.path 8 1 11 3 14 13)) (.path 6 8 1 0 14 3)) (.path 12 8 1 0 14 3)))) (.branch 14 11 (.branch 14 4 (.branch 14 9 (.branch 14 12 (.branch 14 6 (.path 3 2 1 0 14 6) (.branch 14 7 (.path 1 2 10 4 14 7) (.branch 14 8 (.path 2 3 7 0 14 8) (.branch 14 5 (.path 5 14 13 2 1 8) (.path 5 11 14 13 2 10))))) (.path 12 2 1 0 14 4)) (.path 9 2 1 0 14 4)) (.path 4 3 2 1 0 14)) (.path 11 3 2 10 0 14))) (.branch 14 8 (.branch 14 3 (.path 3 14 8 1 0 10) (.branch 14 7 (.path 2 10 0 7 14 8) (.path 3 7 0 1 8 14))) (.branch 14 4 (.branch 14 11 (.branch 14 7 (.path 2 1 0 7 14 4) (.path 7 0 1 8 4 14)) (.path 11 1 0 10 4 14)) (.branch 14 3 (.path 0 1 8 4 3 14) (.branch 14 7 (.path 4 8 1 0 7 14) (.branch 14 11 (.path 4 10 0 1 11 14) (.path 3 11 1 0 13 14))))))))))))) (.path 0 13 6 11 3 4)) (.path 0 13 6 11 3 2))) (.branch 13 1 (.branch 13 5 (.branch 13 3 (.branch 13 4 (.type 13) (.branch 13 7 (.branch 13 2 (.type 13) (.path 4 10 2 1 13 7)) (.branch 13 8 (.path 10 0 7 3 13 8) (.branch 13 9 (.path 4 10 0 1 13 9) (.branch 13 2 (.type 13) (.next ⟨11,0,5⟩ (.branch 14 1 (.branch 14 4 (.branch 14 7 (.branch 14 2 (.path 2 14 7 0 5 11) (.branch 14 9 (.branch 14 10 (.path 2 10 14 13 5 11) (.path 2 10 0 5 13 14)) (.path 2 9 5 0 7 14))) (.branch 14 3 (.branch 14 6 (.type 14) (.path 6 7 0 1 14 4)) (.branch 14 12 (.branch 14 6 (.branch 14 10 (.path 3 11 5 0 10 14) (.path 10 0 7 3 13 14)) (.path 6 7 0 1 14 4)) (.path 12 7 0 1 14 4)))) (.branch 14 10 (.branch 14 3 (.branch 14 9 (.branch 14 12 (.branch 14 6 (.path 4 5 0 1 14 6) (.branch 14 7 (.path 4 5 11 1 14 7) (.branch 14 8 (.path 5 0 7 3 14 8) (.branch 14 2 (.path 2 14 13 5 0 7) (.path 2 10 14 13 5 11))))) (.path 12 5 0 1 14 3)) (.path 9 5 0 1 14 3)) (.path 3 4 5 0 1 14)) (.path 10 4 5 11 1 14))) (.branch 14 7 (.branch 14 4 (.path 4 14 7 0 1 11) (.branch 14 8 (.path 11 5 0 7 14 8) (.path 4 8 1 0 7 14))) (.branch 14 3 (.branch 14 10 (.branch 14 8 (.path 3 14 8 1 0 5) (.path 8 1 0 7 3 14)) (.path 10 0 1 11 3 14)) (.branch 14 4 (.path 1 0 7 3 4 14) (.branch 14 8 (.path 3 7 0 1 8 14) (.branch 14 10 (.path 3 11 1 0 10 14) (.path 4 10 0 1 13 14))))))))))))) (.type 13)) (.branch 13 4 (.branch 13 7 (.branch 13 3 (.path 12 5 0 1 13 3) (.branch 13 2 (.path 0 5 11 3 2 13) (.branch 13 9 (.branch 13 8 (.path 2 10 0 7 13 8) (.next ⟨6,10,8⟩ (.branch 14 0 (.branch 14 4 (.branch 14 2 (.branch 14 11 (.branch 14 7 (.branch 14 5 (.path 8 6 10 2 14 5) (.path 5 0 14 13 6 8)) (.path 8 6 7 0 14 2)) (.path 0 14 4 8 6 11)) (.branch 14 3 (.path 8 6 10 0 14 3) (.path 3 2 10 0 14 13))) (.branch 14 3 (.path 0 14 3 4 8 6) (.branch 14 2 (.path 0 14 2 3 4 8) (.path 0 14 13 4 3 2)))) (.branch 14 1 (.branch 14 5 (.path 8 6 10 0 5 14) (.path 5 0 10 6 13 14)) (.branch 14 2 (.branch 14 5 (.path 6 8 1 0 5 14) (.path 5 0 10 2 14 13)) (.branch 14 3 (.path 3 14 13 1 0 10) (.path 3 2 10 6 13 14))))))) (.path 2 9 5 0 7 13)))) (.path 12 7 0 1 13 4)) (.path 4 5 0 1 13 6))) (.branch 13 2 (.branch 13 5 (.branch 13 3 (.path 1 0 10 6 13 3) (.branch 13 4 (.path 0 1 11 3 4 13) (.branch 13 7 (.branch 13 8 (.branch 13 9 (.path 11 1 0 7 13 9) (.next ⟨6,10,12⟩ (.branch 14 0 (.branch 14 4 (.branch 14 2 (.branch 14 11 (.branch 14 1 (.path 1 14 4 10 6 12) (.path 1 0 14 13 6 12)) (.path 0 14 2 12 6 11)) (.branch 14 1 (.path 6 12 2 1 14 4) (.path 12 2 1 0 14 4))) (.branch 14 3 (.path 12 6 10 0 14 3) (.path 3 4 10 0 14 13))) (.branch 14 1 (.path 12 6 10 0 1 14) (.path 1 0 10 6 13 14))))) (.path 4 8 1 0 7 13)) (.branch 13 8 (.path 3 7 0 1 8 13) (.branch 13 9 (.next ⟨6,10,12⟩ (.branch 14 0 (.branch 14 4 (.branch 14 2 (.branch 14 11 (.branch 14 7 (.branch 14 1 (.path 1 14 4 10 6 12) (.path 1 0 14 13 6 12)) (.branch 14 8 (.branch 14 3 (.path 12 6 10 0 14 3) (.path 3 4 14 13 6 12)) (.path 8 6 7 0 14 2))) (.path 0 14 2 12 6 11)) (.branch 14 1 (.path 6 12 2 1 14 4) (.path 12 2 1 0 14 4))) (.branch 14 8 (.branch 14 3 (.path 12 6 10 0 14 3) (.path 3 4 10 0 14 13)) (.path 0 14 13 6 8 4))) (.branch 14 7 (.branch 14 4 (.branch 14 1 (.path 12 6 10 0 1 14) (.path 1 0 10 4 14 13)) (.path 4 10 0 7 14 13)) (.branch 14 1 (.path 12 6 10 0 1 14) (.path 1 0 7 6 13 14))))) (.next ⟨6,10,12⟩ (.branch 14 0 (.branch 14 4 (.branch 14 2 (.branch 14 11 (.branch 14 7 (.branch 14 1 (.path 1 14 4 10 6 12) (.path 1 0 14 13 6 12)) (.branch 14 3 (.path 12 6 10 0 14 3) (.path 3 4 14 13 6 12))) (.path 0 14 2 12 6 11)) (.branch 14 1 (.path 6 12 2 1 14 4) (.path 12 2 1 0 14 4))) (.branch 14 8 (.branch 14 3 (.path 12 6 10 0 14 3) (.path 3 4 10 0 14 13)) (.path 0 14 13 6 8 4))) (.branch 14 7 (.branch 14 4 (.branch 14 1 (.path 12 6 10 0 1 14) (.path 1 0 10 4 14 13)) (.path 4 10 0 7 14 13)) (.branch 14 1 (.path 12 6 10 0 1 14) (.path 1 0 7 6 13 14)))))))))) (.path 5 0 1 2 13 6)) (.path 0 1 2 12 6 13))))))) (.path 4 8 1 0 7 12)) (.branch 12 8 (.path 3 7 0 1 8 12) (.branch 12 10 (.branch 12 11 (.next ⟨9,1,2⟩ (.branch 13 0 (.branch 13 3 (.branch 13 6 (.branch 13 5 (.type 13) (.branch 13 4 (.path 9 2 1 0 13 4) (.branch 13 8 (.path 2 9 5 0 13 8) (.path 4 8 1 0 13 12)))) (.path 6 9 2 1 0 13)) (.branch 13 4 (.path 9 2 1 0 13 4) (.path 4 3 2 1 0 13))) (.branch 13 7 (.path 9 2 1 0 7 13) (.path 7 0 1 2 12 13)))) (.path 3 11 1 0 10 12)) (.branch 12 11 (.path 4 10 0 1 11 12) (.next ⟨9,1,2⟩ (.branch 13 0 (.branch 13 3 (.branch 13 6 (.branch 13 4 (.path 9 2 1 0 13 4) (.branch 13 8 (.path 4 8 13 12 2 9) (.path 4 8 1 0 13 12))) (.path 6 9 2 1 0 13)) (.branch 13 4 (.path 9 2 1 0 13 4) (.path 4 3 2 1 0 13))) (.branch 13 7 (.path 9 2 1 0 7 13) (.path 7 0 1 2 12 13)))))))))) (.path 5 0 1 2 12 6)) (.path 0 1 2 9 6 12)))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert0 : Prohibits 0 :=
  certified 0 tree0 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree1 : Cert := (.path 2 9 5 0 7 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert1 : Prohibits 1 :=
  certified 1 tree1 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree3 : Cert := (.first 0 ⟨7,10,11⟩ (.branch 12 1 (.branch 12 4 (.branch 12 2 (.type 12) (.branch 12 3 (.type 12) (.branch 12 5 (.path 7 3 2 1 12 5) (.branch 12 9 (.branch 12 0 (.path 2 3 11 5 0 12) (.branch 12 8 (.path 2 10 0 7 8 12) (.next ⟨8,6,11⟩ (.branch 13 3 (.branch 13 5 (.branch 13 1 (.branch 13 10 (.branch 13 9 (.branch 13 0 (.path 0 13 3 11 6 8) (.path 0 5 13 12 6 8)) (.path 9 6 8 1 13 3)) (.path 10 6 8 1 13 3)) (.branch 13 2 (.path 6 8 1 2 13 5) (.path 8 1 2 3 13 5))) (.branch 13 0 (.path 0 13 3 11 6 8) (.path 0 5 11 3 13 12))) (.branch 13 2 (.path 8 6 11 3 2 13) (.path 2 3 11 6 12 13)))))) (.path 7 9 2 1 12 4))))) (.branch 12 3 (.branch 12 5 (.branch 12 2 (.type 12) (.branch 12 0 (.type 12) (.branch 12 8 (.path 0 10 2 3 12 8) (.branch 12 9 (.path 4 10 0 1 12 9) (.next ⟨3,2,11⟩ (.branch 13 1 (.branch 13 4 (.branch 13 10 (.branch 13 7 (.branch 13 5 (.branch 13 6 (.type 13) (.branch 13 9 (.branch 13 0 (.path 0 13 9 2 3 11) (.path 0 10 13 12 3 11)) (.path 6 9 2 1 13 4))) (.path 5 11 3 2 10 13)) (.path 7 3 11 1 13 10)) (.branch 13 0 (.path 11 3 2 10 0 13) (.path 0 10 2 3 12 13))) (.branch 13 10 (.branch 13 5 (.branch 13 7 (.branch 13 6 (.path 4 3 2 1 13 6) (.branch 13 8 (.path 2 3 11 5 13 8) (.branch 13 9 (.path 3 4 8 1 13 9) (.branch 13 0 (.path 0 13 12 3 2 9) (.path 0 10 13 12 3 11))))) (.path 7 3 2 1 13 5)) (.path 5 4 3 2 1 13)) (.path 10 4 3 11 1 13))) (.branch 13 4 (.branch 13 0 (.branch 13 9 (.path 3 11 1 0 13 9) (.path 9 2 1 0 13 4)) (.path 0 1 2 3 4 13)) (.branch 13 10 (.path 1 11 3 4 10 13) (.path 4 10 2 1 12 13))))))))) (.path 1 12 6 10 4 5)) (.path 1 12 6 7 3 4))) (.branch 12 0 (.branch 12 2 (.branch 12 4 (.branch 12 5 (.type 12) (.branch 12 3 (.type 12) (.branch 12 8 (.path 3 11 5 0 12 8) (.branch 12 9 (.path 3 11 1 0 12 9) (.next ⟨0,10,1⟩ (.branch 13 2 (.branch 13 5 (.branch 13 11 (.branch 13 7 (.branch 13 4 (.branch 13 6 (.type 13) (.branch 13 8 (.branch 13 3 (.path 3 13 8 1 0 10) (.path 3 11 13 12 0 10)) (.path 6 8 1 0 5 13))) (.path 4 10 0 1 11 13)) (.path 7 0 10 2 13 11)) (.branch 13 3 (.path 10 0 1 11 3 13) (.path 3 11 1 0 12 13))) (.branch 13 11 (.branch 13 4 (.branch 13 7 (.branch 13 6 (.path 5 0 1 2 13 6) (.branch 13 8 (.path 5 0 10 2 13 8) (.branch 13 9 (.path 0 1 8 4 13 9) (.branch 13 3 (.path 3 13 12 0 1 8) (.path 3 11 13 12 0 10))))) (.path 7 0 1 2 13 4)) (.path 4 5 0 1 2 13)) (.path 11 5 0 10 2 13))) (.branch 13 5 (.branch 13 3 (.branch 13 8 (.path 3 13 8 1 0 10) (.path 3 13 5 0 1 8)) (.path 3 2 1 0 5 13)) (.branch 13 11 (.path 2 10 0 5 11 13) (.path 5 11 1 2 12 13))))))))) (.type 12)) (.branch 12 3 (.branch 12 4 (.path 2 1 11 6 12 4) (.branch 12 5 (.path 1 2 10 4 5 12) (.branch 12 8 (.branch 12 9 (.next ⟨7,6,11⟩ (.branch 13 1 (.branch 13 5 (.branch 13 3 (.branch 13 10 (.branch 13 8 (.branch 13 4 (.path 7 6 11 1 13 4) (.path 4 5 13 12 6 7)) (.path 11 5 13 12 8 7)) (.path 1 13 3 7 6 10)) (.branch 13 10 (.path 1 13 10 6 7 3) (.branch 13 2 (.path 6 7 3 2 13 5) (.path 7 3 2 1 13 5)))) (.branch 13 4 (.path 7 6 11 1 13 4) (.path 4 5 11 1 13 12))) (.branch 13 5 (.branch 13 2 (.path 7 6 11 1 2 13) (.path 2 1 11 5 13 12)) (.branch 13 2 (.path 5 11 1 2 13 12) (.path 2 1 11 6 12 13))))) (.path 2 9 5 0 12 8)) (.branch 12 9 (.path 4 8 1 0 12 9) (.next ⟨7,6,11⟩ (.branch 13 1 (.branch 13 5 (.branch 13 3 (.branch 13 10 (.branch 13 8 (.branch 13 2 (.path 2 13 5 11 6 7) (.path 2 1 13 12 6 7)) (.branch 13 9 (.branch 13 4 (.path 7 6 11 1 13 4) (.path 4 5 13 12 6 7)) (.path 9 6 8 1 13 3))) (.path 1 13 3 7 6 10)) (.branch 13 10 (.path 1 13 10 6 7 3) (.branch 13 2 (.path 6 7 3 2 13 5) (.path 7 3 2 1 13 5)))) (.branch 13 9 (.branch 13 4 (.path 7 6 11 1 13 4) (.path 4 5 11 1 13 12)) (.path 1 13 12 6 9 5))) (.branch 13 8 (.branch 13 5 (.branch 13 2 (.path 7 6 11 1 2 13) (.path 2 1 11 5 13 12)) (.path 5 11 1 8 13 12)) (.branch 13 2 (.path 7 6 11 1 2 13) (.path 2 1 8 6 12 13))))))))) (.path 3 2 1 0 12 6))) (.branch 12 2 (.branch 12 5 (.branch 12 4 (.path 7 0 1 2 12 4) (.branch 12 8 (.branch 12 3 (.path 1 0 10 4 3 12) (.branch 12 9 (.path 11 1 0 7 9 12) (.next ⟨9,6,11⟩ (.branch 13 1 (.branch 13 3 (.branch 13 5 (.branch 13 10 (.branch 13 8 (.branch 13 0 (.path 0 13 3 11 6 9) (.path 0 1 13 12 6 9)) (.path 9 6 8 1 13 3)) (.path 1 13 5 9 6 10)) (.branch 13 4 (.path 1 13 4 5 9 6) (.path 1 13 3 4 5 9))) (.branch 13 4 (.path 9 6 11 1 13 4) (.path 4 3 11 1 13 12))) (.branch 13 0 (.path 9 6 11 1 0 13) (.path 0 1 11 6 12 13)))))) (.path 2 12 5 0 7 8))) (.path 5 0 1 2 12 6)) (.path 2 1 0 7 6 12)))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert3 : Prohibits 3 :=
  certified 3 tree3 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree4 : Cert := (.path 1 11 5 4 10 7)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert4 : Prohibits 4 :=
  certified 4 tree4 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree5 : Cert := (.path 1 11 5 4 10 7)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert5 : Prohibits 5 :=
  certified 5 tree5 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree7 : Cert := (.path 1 11 5 4 10 7)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert7 : Prohibits 7 :=
  certified 7 tree7 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree12 : Cert := (.first 3 ⟨1,2,10⟩ (.branch 12 0 (.branch 12 3 (.branch 12 4 (.type 12) (.branch 12 8 (.branch 12 5 (.path 1 2 10 4 5 12) (.branch 12 9 (.branch 12 7 (.branch 12 11 (.path 4 10 2 1 11 12) (.first 0 ⟨12,8,0⟩ (.branch 13 1 (.branch 13 4 (.branch 13 5 (.type 13) (.branch 13 9 (.branch 13 2 (.path 2 13 4 5 0 12) (.branch 13 10 (.branch 13 3 (.type 13) (.path 3 12 8 1 13 10)) (.branch 13 11 (.path 2 10 0 5 11 13) (.branch 13 7 (.branch 13 3 (.path 5 0 10 2 3 13) (.next ⟨6,8,10⟩ (.branch 14 2 (.branch 14 4 (.branch 14 0 (.branch 14 11 (.branch 14 9 (.branch 14 7 (.branch 14 3 (.path 8 6 10 0 14 3) (.path 3 2 14 13 6 8)) (.path 8 6 7 0 14 2)) (.path 0 14 2 9 6 8)) (.path 0 14 4 8 6 11)) (.branch 14 12 (.branch 14 5 (.path 8 6 10 0 5 14) (.path 5 0 10 2 14 13)) (.path 0 12 8 4 14 2))) (.branch 14 5 (.path 2 14 5 4 8 6) (.branch 14 0 (.path 8 4 5 0 14 2) (.path 0 5 4 13 14 2)))) (.branch 14 1 (.branch 14 4 (.branch 14 9 (.branch 14 3 (.path 10 6 8 1 14 3) (.path 3 2 10 6 13 14)) (.path 6 9 2 1 14 4)) (.branch 14 5 (.path 6 10 2 1 14 5) (.path 5 4 10 2 1 14))) (.branch 14 0 (.branch 14 4 (.branch 14 9 (.branch 14 11 (.branch 14 3 (.path 6 8 1 0 14 3) (.path 3 2 10 0 14 13)) (.path 6 11 1 0 14 4)) (.path 9 2 1 0 14 4)) (.branch 14 3 (.path 6 8 1 0 14 3) (.path 4 3 2 1 0 14))) (.branch 14 5 (.path 6 8 1 0 5 14) (.path 5 0 10 6 13 14))))))) (.path 12 7 10 2 1 13))))) (.path 9 12 0 1 13 4))) (.branch 13 5 (.branch 13 3 (.branch 13 10 (.branch 13 9 (.branch 13 2 (.path 2 13 5 0 12 8) (.branch 13 7 (.branch 13 11 (.path 8 12 0 10 13 11) (.next ⟨0,12,7⟩ (.branch 14 4 (.branch 14 1 (.branch 14 9 (.branch 14 8 (.branch 14 5 (.branch 14 2 (.branch 14 6 (.type 14) (.path 6 7 0 1 14 4)) (.branch 14 10 (.branch 14 3 (.branch 14 6 (.type 14) (.path 6 7 0 1 14 4)) (.path 3 7 0 1 14 9)) (.path 2 10 0 5 14 8))) (.path 7 0 5 9 14 8)) (.path 0 7 13 14 4 8)) (.path 9 12 0 1 14 4)) (.path 4 14 13 1 0 12)) (.branch 14 8 (.path 0 7 13 14 8 4) (.path 4 8 12 7 13 14))))) (.path 7 12 8 1 13 5))) (.path 9 12 8 1 13 10)) (.branch 13 7 (.branch 13 2 (.path 2 13 5 0 12 8) (.branch 13 9 (.path 4 10 0 1 13 9) (.branch 13 11 (.next ⟨0,12,7⟩ (.branch 14 8 (.branch 14 2 (.branch 14 5 (.branch 14 10 (.branch 14 9 (.branch 14 1 (.branch 14 3 (.branch 14 6 (.type 14) (.path 2 14 5 0 7 6)) (.path 3 7 0 1 14 9)) (.path 7 0 1 8 14 9)) (.path 0 7 13 14 2 9)) (.path 12 0 10 2 14 13)) (.path 2 14 8 12 0 5)) (.branch 14 10 (.branch 14 9 (.path 0 7 13 14 9 2) (.path 9 12 0 10 14 13)) (.path 2 10 0 12 8 14))) (.branch 14 4 (.path 0 7 13 14 4 8) (.path 4 8 12 7 13 14)))) (.next ⟨0,12,7⟩ (.branch 14 2 (.branch 14 4 (.branch 14 8 (.branch 14 5 (.branch 14 1 (.branch 14 6 (.type 14) (.path 6 7 0 1 14 4)) (.path 7 0 1 2 14 4)) (.path 2 14 4 5 0 7)) (.path 0 12 8 4 14 2)) (.branch 14 8 (.path 0 7 13 14 8 4) (.path 2 14 13 7 12 8))) (.branch 14 9 (.path 0 7 13 14 9 2) (.path 2 9 12 7 13 14))))))) (.path 8 1 13 3 7 10))) (.path 4 3 12 0 1 13)) (.path 4 5 0 1 13 6))) (.branch 13 2 (.branch 13 4 (.path 12 0 1 2 13 4) (.branch 13 5 (.path 2 13 5 0 12 8) (.path 4 5 0 1 2 13))) (.path 2 1 0 12 6 13))))) (.path 7 10 2 1 8 12)) (.path 2 9 5 0 12 8))) (.branch 12 5 (.path 8 1 2 3 12 5) (.branch 12 9 (.path 4 8 1 0 12 9) (.branch 12 11 (.path 9 2 10 0 12 11) (.branch 12 7 (.path 8 1 2 10 7 12) (.next ⟨0,1,7⟩ (.branch 13 2 (.branch 13 5 (.branch 13 8 (.branch 13 11 (.branch 13 3 (.branch 13 6 (.type 13) (.path 6 7 0 1 2 13)) (.path 3 7 0 1 8 13)) (.path 2 13 12 0 7 11)) (.branch 13 4 (.path 7 0 1 2 13 4) (.path 4 8 1 0 12 13))) (.branch 13 4 (.path 7 0 1 2 13 4) (.path 4 5 0 1 2 13))) (.branch 13 8 (.branch 13 9 (.path 7 0 1 2 9 13) (.path 9 2 1 0 12 13)) (.branch 13 4 (.path 2 1 0 12 13 4) (.path 4 8 1 0 12 13))))))))))) (.path 3 2 1 0 12 6)) (.type 12)))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert12 : Prohibits 12 :=
  certified 12 tree12 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree13 : Cert := (.path 2 9 5 0 7 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert13 : Prohibits 13 :=
  certified 13 tree13 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree15 : Cert := (.first 0 ⟨7,10,0⟩ (.branch 12 1 (.branch 12 5 (.branch 12 2 (.type 12) (.path 7 10 2 1 12 5)) (.branch 12 4 (.branch 12 2 (.path 2 12 4 5 0 7) (.branch 12 9 (.branch 12 3 (.path 5 0 10 2 3 12) (.branch 12 11 (.path 0 10 2 3 11 12) (.branch 12 8 (.path 0 10 2 9 12 8) (.next ⟨8,6,10⟩ (.branch 13 2 (.branch 13 5 (.path 8 6 10 2 13 5) (.branch 13 0 (.path 5 0 13 12 6 8) (.path 5 0 10 2 13 12))) (.branch 13 3 (.path 8 6 10 2 3 13) (.path 3 2 10 6 12 13))))))) (.path 9 7 0 1 12 4))) (.path 4 5 0 1 12 6))) (.branch 12 2 (.branch 12 5 (.branch 12 4 (.path 7 0 1 2 12 4) (.branch 12 8 (.branch 12 3 (.path 1 0 10 4 3 12) (.branch 12 11 (.path 4 10 0 1 11 12) (.branch 12 9 (.path 10 0 1 8 12 9) (.next ⟨9,6,10⟩ (.branch 13 4 (.branch 13 1 (.path 1 13 4 10 6 9) (.branch 13 0 (.path 1 0 13 12 6 9) (.path 1 0 10 4 13 12))) (.branch 13 3 (.path 9 6 10 4 3 13) (.path 3 4 10 6 12 13))))))) (.path 2 12 5 0 7 8))) (.path 5 0 1 2 12 6)) (.path 2 1 0 7 6 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert15 : Prohibits 15 :=
  certified 15 tree15 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree19 : Cert := (.first 0 ⟨7,10,11⟩ (.branch 12 0 (.branch 12 3 (.branch 12 1 (.type 12) (.branch 12 2 (.type 12) (.branch 12 4 (.path 2 1 11 6 12 4) (.branch 12 5 (.path 1 2 10 4 5 12) (.branch 12 8 (.branch 12 9 (.next ⟨7,6,11⟩ (.branch 13 1 (.branch 13 5 (.branch 13 3 (.branch 13 10 (.branch 13 2 (.path 2 13 5 11 6 7) (.path 2 1 13 12 6 7)) (.path 1 13 3 7 6 10)) (.branch 13 10 (.path 1 13 10 6 7 3) (.branch 13 2 (.path 6 7 3 2 13 5) (.path 7 3 2 1 13 5)))) (.branch 13 4 (.path 7 6 11 1 13 4) (.path 4 5 11 1 13 12))) (.branch 13 2 (.path 7 6 11 1 2 13) (.path 2 1 11 6 12 13)))) (.next ⟨7,6,11⟩ (.branch 13 5 (.branch 13 1 (.branch 13 3 (.branch 13 10 (.branch 13 2 (.path 2 13 5 11 6 7) (.path 2 1 13 12 6 7)) (.path 1 13 3 7 6 10)) (.branch 13 10 (.path 1 13 10 6 7 3) (.branch 13 2 (.path 6 7 3 2 13 5) (.path 7 3 2 1 13 5)))) (.branch 13 2 (.path 7 6 11 1 2 13) (.path 2 1 11 5 13 12))) (.branch 13 4 (.path 7 6 11 5 4 13) (.path 4 5 11 6 12 13))))) (.branch 12 9 (.next ⟨7,6,11⟩ (.branch 13 1 (.branch 13 5 (.branch 13 3 (.branch 13 10 (.branch 13 4 (.path 7 6 11 1 13 4) (.path 4 5 13 12 6 7)) (.path 1 13 3 7 6 10)) (.branch 13 10 (.path 1 13 10 6 7 3) (.branch 13 4 (.path 1 13 4 3 7 6) (.path 1 13 5 4 3 7)))) (.branch 13 4 (.path 7 6 11 1 13 4) (.path 4 5 11 1 13 12))) (.branch 13 2 (.path 7 6 11 1 2 13) (.path 2 1 11 6 12 13)))) (.path 9 8 1 0 12 3))))))) (.branch 12 2 (.branch 12 4 (.branch 12 1 (.type 12) (.branch 12 5 (.type 12) (.branch 12 8 (.path 3 11 5 0 12 8) (.branch 12 9 (.path 3 11 1 0 12 9) (.next ⟨0,10,1⟩ (.branch 13 11 (.branch 13 2 (.branch 13 4 (.branch 13 7 (.branch 13 6 (.type 13) (.branch 13 8 (.branch 13 9 (.path 1 0 10 4 13 9) (.path 9 8 13 12 0 10)) (.branch 13 9 (.path 1 0 10 4 13 9) (.path 9 8 1 0 12 13)))) (.path 7 0 1 2 13 4)) (.path 4 10 0 1 11 13)) (.branch 13 4 (.branch 13 7 (.path 2 1 0 7 13 4) (.path 4 13 11 1 0 7)) (.path 4 10 0 1 11 13))) (.branch 13 5 (.branch 13 2 (.branch 13 3 (.path 10 0 1 11 3 13) (.path 3 11 1 0 12 13)) (.path 10 2 1 11 5 13)) (.branch 13 3 (.path 10 0 1 11 3 13) (.path 3 11 1 0 12 13))))))))) (.path 0 12 6 11 3 4)) (.path 0 12 6 11 3 2))) (.branch 12 1 (.branch 12 5 (.branch 12 3 (.branch 12 2 (.type 12) (.branch 12 4 (.type 12) (.branch 12 8 (.path 0 10 2 3 12 8) (.branch 12 9 (.path 4 10 0 1 12 9) (.next ⟨3,2,11⟩ (.branch 13 10 (.branch 13 1 (.branch 13 5 (.branch 13 7 (.branch 13 6 (.type 13) (.branch 13 9 (.branch 13 8 (.path 2 3 11 5 13 8) (.path 8 9 13 12 3 11)) (.branch 13 8 (.path 2 3 11 5 13 8) (.path 8 9 2 3 12 13)))) (.path 7 3 2 1 13 5)) (.path 5 11 3 2 10 13)) (.branch 13 5 (.branch 13 7 (.path 1 2 3 7 13 5) (.path 5 13 10 2 3 7)) (.path 5 11 1 2 10 13))) (.branch 13 4 (.branch 13 1 (.branch 13 0 (.path 11 3 2 10 0 13) (.path 0 10 2 3 12 13)) (.path 11 1 2 10 4 13)) (.branch 13 0 (.path 11 3 2 10 0 13) (.path 0 10 2 3 12 13))))))))) (.type 12)) (.branch 12 4 (.branch 12 2 (.path 2 12 4 5 0 7) (.branch 12 3 (.path 5 0 10 2 3 12) (.branch 12 9 (.branch 12 8 (.path 2 10 0 7 8 12) (.next ⟨8,6,11⟩ (.branch 13 3 (.branch 13 5 (.branch 13 1 (.branch 13 10 (.branch 13 0 (.path 0 13 3 11 6 8) (.path 0 5 13 12 6 8)) (.path 10 6 8 1 13 3)) (.branch 13 10 (.path 1 8 6 10 13 3) (.branch 13 0 (.path 6 8 1 0 13 3) (.path 3 13 5 0 1 8)))) (.branch 13 0 (.path 0 13 3 11 6 8) (.path 0 5 11 3 13 12))) (.branch 13 2 (.path 8 6 11 3 2 13) (.path 2 3 11 6 12 13))))) (.path 9 7 0 1 12 4)))) (.path 4 5 0 1 12 6))) (.branch 12 2 (.branch 12 5 (.branch 12 4 (.path 7 0 1 2 12 4) (.branch 12 3 (.path 1 0 10 4 3 12) (.branch 12 8 (.branch 12 9 (.path 11 1 0 7 9 12) (.next ⟨9,6,11⟩ (.branch 13 3 (.branch 13 1 (.branch 13 5 (.branch 13 10 (.branch 13 0 (.path 0 13 3 11 6 9) (.path 0 1 13 12 6 9)) (.path 1 13 5 9 6 10)) (.branch 13 10 (.path 1 13 10 6 9 5) (.branch 13 0 (.path 6 9 5 0 13 3) (.path 9 5 0 1 13 3)))) (.branch 13 0 (.path 9 6 11 1 0 13) (.path 0 1 11 3 13 12))) (.branch 13 4 (.path 9 6 11 3 4 13) (.path 4 3 11 6 12 13))))) (.path 2 12 5 0 7 8)))) (.path 5 0 1 2 12 6)) (.path 2 1 0 7 6 12)))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert19 : Prohibits 19 :=
  certified 19 tree19 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree20 : Cert := (.path 0 7 3 2 9 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert20 : Prohibits 20 :=
  certified 20 tree20 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree21 : Cert := (.path 1 11 5 4 10 7)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert21 : Prohibits 21 :=
  certified 21 tree21 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree23 : Cert := (.path 1 11 5 4 10 7)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert23 : Prohibits 23 :=
  certified 23 tree23 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree28 : Cert := (.path 0 7 3 2 9 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert28 : Prohibits 28 :=
  certified 28 tree28 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree29 : Cert := (.first 3 ⟨7,2,10⟩ (.branch 12 3 (.branch 12 1 (.branch 12 5 (.path 7 10 2 1 12 5) (.type 12)) (.branch 12 0 (.branch 12 5 (.path 1 2 10 6 12 5) (.branch 12 9 (.path 10 7 3 12 9 5) (.branch 12 4 (.path 9 2 1 0 12 4) (.branch 12 8 (.branch 12 11 (.path 9 2 10 0 12 11) (.next ⟨0,10,7⟩ (.branch 13 2 (.branch 13 5 (.branch 13 4 (.branch 13 1 (.branch 13 6 (.type 13) (.path 6 7 0 1 13 4)) (.path 7 0 1 2 13 4)) (.path 7 10 4 5 13 12)) (.branch 13 4 (.path 2 13 4 5 0 7) (.path 2 13 12 0 5 4))) (.branch 13 1 (.path 7 10 2 1 13 12) (.branch 13 9 (.path 7 0 1 2 9 13) (.path 9 2 1 0 12 13)))))) (.path 9 8 1 0 12 3))))) (.path 0 1 2 3 12 6))) (.branch 12 4 (.branch 12 0 (.type 12) (.branch 12 1 (.branch 12 5 (.path 2 3 7 0 5 12) (.branch 12 9 (.path 3 7 0 1 12 9) (.branch 12 11 (.path 0 10 2 3 11 12) (.branch 12 8 (.path 0 10 2 9 8 12) (.next ⟨8,10,6⟩ (.branch 13 2 (.branch 13 5 (.path 8 6 10 2 13 5) (.branch 13 0 (.path 5 0 13 12 6 8) (.path 5 0 10 2 13 12))) (.branch 13 9 (.branch 13 0 (.branch 13 3 (.path 8 6 10 0 13 3) (.path 3 2 10 0 13 12)) (.path 0 10 2 9 13 12)) (.branch 13 5 (.path 2 10 6 12 13 5) (.branch 13 0 (.path 2 9 5 0 13 12) (.path 0 5 9 6 12 13)))))))))) (.path 0 1 2 3 4 12))) (.type 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert29 : Prohibits 29 :=
  certified 29 tree29 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree31 : Cert := (.first 0 ⟨7,10,0⟩ (.branch 12 1 (.branch 12 5 (.branch 12 2 (.type 12) (.path 7 10 2 1 12 5)) (.branch 12 4 (.branch 12 2 (.path 2 12 4 5 0 7) (.branch 12 9 (.branch 12 3 (.path 5 0 10 2 3 12) (.branch 12 11 (.path 0 10 2 3 11 12) (.branch 12 8 (.next ⟨8,4,10⟩ (.branch 13 0 (.branch 13 3 (.branch 13 2 (.branch 13 5 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.path 8 4 5 0 13 2)) (.path 2 10 0 13 12 8)) (.branch 13 2 (.path 0 13 2 3 4 8) (.path 0 13 12 4 3 2))) (.branch 13 5 (.path 10 0 5 13 12 8) (.branch 13 3 (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)) (.branch 13 2 (.path 0 5 4 3 2 13) (.branch 13 11 (.path 0 10 2 3 11 13) (.branch 13 1 (.path 3 4 5 0 1 13) (.branch 13 6 (.path 5 0 1 8 6 13) (.path 5 0 10 6 12 13))))))))) (.next ⟨8,6,10⟩ (.branch 13 0 (.branch 13 2 (.branch 13 4 (.branch 13 11 (.branch 13 3 (.path 8 6 10 0 13 3) (.path 3 2 13 12 6 8)) (.path 0 13 4 8 6 11)) (.branch 13 11 (.path 0 13 11 6 8 4) (.branch 13 3 (.path 0 13 3 4 8 6) (.path 0 13 2 3 4 8)))) (.branch 13 3 (.path 8 6 10 0 13 3) (.path 3 2 10 0 13 12))) (.branch 13 5 (.path 8 6 10 0 5 13) (.path 5 0 10 6 12 13))))))) (.path 9 7 0 1 12 4))) (.path 4 5 0 1 12 6))) (.branch 12 2 (.branch 12 5 (.branch 12 4 (.path 7 0 1 2 12 4) (.branch 12 8 (.branch 12 3 (.path 1 0 10 4 3 12) (.branch 12 11 (.path 4 10 0 1 11 12) (.branch 12 9 (.next ⟨9,2,10⟩ (.branch 13 0 (.branch 13 3 (.branch 13 4 (.branch 13 1 (.branch 13 6 (.type 13) (.path 0 13 3 2 9 6)) (.path 9 2 1 0 13 4)) (.path 4 10 0 13 12 9)) (.branch 13 4 (.path 0 13 4 3 2 9) (.path 0 13 12 2 3 4))) (.branch 13 1 (.path 10 0 1 13 12 9) (.branch 13 3 (.branch 13 5 (.branch 13 6 (.path 0 1 2 3 13 6) (.path 1 0 10 6 12 13)) (.path 5 0 1 2 3 13)) (.branch 13 4 (.path 0 1 2 3 4 13) (.branch 13 11 (.path 4 10 0 1 11 13) (.branch 13 5 (.path 3 2 1 0 5 13) (.branch 13 6 (.path 0 1 2 9 6 13) (.path 1 0 10 6 12 13))))))))) (.next ⟨9,6,10⟩ (.branch 13 0 (.branch 13 4 (.branch 13 2 (.branch 13 11 (.branch 13 3 (.path 9 6 10 0 13 3) (.path 3 4 13 12 6 9)) (.path 0 13 2 9 6 11)) (.branch 13 11 (.path 0 13 11 6 9 2) (.branch 13 3 (.path 0 13 3 2 9 6) (.path 0 13 4 3 2 9)))) (.branch 13 3 (.path 9 6 10 0 13 3) (.path 3 4 10 0 13 12))) (.branch 13 1 (.path 9 6 10 0 1 13) (.path 1 0 10 6 12 13))))))) (.path 2 12 5 0 7 8))) (.path 5 0 1 2 12 6)) (.path 2 1 0 7 6 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert31 : Prohibits 31 :=
  certified 31 tree31 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree36 : Cert := (.path 1 11 5 4 10 7)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert36 : Prohibits 36 :=
  certified 36 tree36 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree37 : Cert := (.path 1 11 5 4 10 7)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert37 : Prohibits 37 :=
  certified 37 tree37 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree38 : Cert := (.path 1 8 4 3 7 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert38 : Prohibits 38 :=
  certified 38 tree38 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree39 : Cert := (.path 1 11 5 4 10 7)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert39 : Prohibits 39 :=
  certified 39 tree39 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree40 : Cert := (.path 2 10 4 5 11 7)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert40 : Prohibits 40 :=
  certified 40 tree40 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree41 : Cert := (.path 2 9 5 0 7 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert41 : Prohibits 41 :=
  certified 41 tree41 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree42 : Cert := (.path 1 8 4 3 7 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert42 : Prohibits 42 :=
  certified 42 tree42 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree43 : Cert := (.path 2 10 4 5 11 7)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert43 : Prohibits 43 :=
  certified 43 tree43 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree44 : Cert := (.path 3 11 5 0 10 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert44 : Prohibits 44 :=
  certified 44 tree44 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree45 : Cert := (.path 2 9 5 0 7 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert45 : Prohibits 45 :=
  certified 45 tree45 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree46 : Cert := (.path 1 8 4 3 7 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert46 : Prohibits 46 :=
  certified 46 tree46 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree47 : Cert := (.path 3 11 5 0 10 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert47 : Prohibits 47 :=
  certified 47 tree47 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree54 : Cert := (.path 1 11 5 4 10 7)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert54 : Prohibits 54 :=
  certified 54 tree54 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree55 : Cert := (.path 1 11 5 4 10 7)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert55 : Prohibits 55 :=
  certified 55 tree55 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree58 : Cert := (.path 2 10 4 5 11 7)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert58 : Prohibits 58 :=
  certified 58 tree58 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree59 : Cert := (.path 2 10 4 5 11 7)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert59 : Prohibits 59 :=
  certified 59 tree59 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree60 : Cert := (.path 0 7 3 2 9 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert60 : Prohibits 60 :=
  certified 60 tree60 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree61 : Cert := (.path 3 11 5 0 10 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert61 : Prohibits 61 :=
  certified 61 tree61 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree62 : Cert := (.path 3 11 5 0 10 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert62 : Prohibits 62 :=
  certified 62 tree62 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree63 : Cert := (.path 3 11 5 0 10 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert63 : Prohibits 63 :=
  certified 63 tree63 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree108 : Cert := (.first 3 ⟨7,2,10⟩ (.branch 12 3 (.branch 12 5 (.branch 12 1 (.path 7 10 2 1 12 5) (.path 1 2 10 6 12 5)) (.branch 12 0 (.branch 12 9 (.path 10 7 3 12 9 5) (.branch 12 4 (.type 12) (.branch 12 1 (.path 4 5 9 2 1 12) (.branch 12 8 (.path 2 9 5 0 12 8) (.path 1 8 10 7 3 12))))) (.path 5 0 10 2 3 12))) (.branch 12 4 (.branch 12 1 (.branch 12 5 (.path 7 3 2 1 12 5) (.branch 12 9 (.branch 12 0 (.type 12) (.path 3 7 0 1 12 9)) (.branch 12 0 (.path 0 12 4 3 2 9) (.branch 12 11 (.path 0 10 2 3 11 12) (.branch 12 8 (.path 9 5 0 10 8 12) (.path 0 7 11 8 4 12)))))) (.path 1 2 3 4 12 6)) (.type 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert108 : Prohibits 108 :=
  certified 108 tree108 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree109 : Cert := (.path 2 9 5 0 7 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert109 : Prohibits 109 :=
  certified 109 tree109 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree110 : Cert := (.path 1 8 4 3 7 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert110 : Prohibits 110 :=
  certified 110 tree110 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree111 : Cert := (.first 2 ⟨11,7,1⟩ (.branch 12 2 (.branch 12 0 (.branch 12 4 (.path 7 11 1 2 12 4) (.type 12)) (.branch 12 5 (.branch 12 4 (.path 7 0 1 2 12 4) (.branch 12 3 (.type 12) (.branch 12 8 (.branch 12 10 (.path 3 11 1 0 10 12) (.branch 12 9 (.next ⟨5,9,11⟩ (.branch 13 4 (.branch 13 1 (.branch 13 0 (.branch 13 6 (.type 13) (.path 1 13 4 5 9 6)) (.branch 13 7 (.branch 13 6 (.branch 13 3 (.path 9 5 0 1 13 3) (.path 3 11 1 13 12 9)) (.path 6 9 5 0 1 13)) (.path 9 7 0 1 13 4))) (.branch 13 0 (.path 11 1 0 13 12 9) (.branch 13 2 (.branch 13 6 (.path 5 0 1 2 13 6) (.path 0 1 11 6 12 13)) (.path 2 1 0 5 4 13)))) (.branch 13 3 (.branch 13 1 (.path 1 13 3 4 5 9) (.path 1 11 3 13 12 9)) (.branch 13 0 (.branch 13 2 (.branch 13 6 (.path 3 4 5 0 13 6) (.path 0 13 2 3 11 6)) (.path 2 3 4 5 0 13)) (.branch 13 1 (.path 3 4 5 0 1 13) (.branch 13 2 (.path 4 5 0 1 2 13) (.branch 13 6 (.path 0 1 2 9 6 13) (.path 0 1 11 6 12 13)))))))) (.next ⟨6,9,11⟩ (.branch 13 1 (.branch 13 4 (.path 9 6 11 1 13 4) (.branch 13 3 (.path 4 3 13 12 6 9) (.path 4 3 11 1 13 12))) (.branch 13 0 (.path 9 6 11 1 0 13) (.path 0 1 11 6 12 13)))))) (.path 2 12 5 0 7 8)))) (.path 5 0 1 2 12 6))) (.branch 12 3 (.branch 12 0 (.branch 12 5 (.type 12) (.branch 12 4 (.path 2 1 11 5 4 12) (.branch 12 9 (.branch 12 8 (.branch 12 10 (.path 5 11 1 2 10 12) (.next ⟨3,7,11⟩ (.branch 13 4 (.branch 13 1 (.branch 13 2 (.branch 13 5 (.branch 13 6 (.type 13) (.path 1 13 4 3 7 6)) (.path 2 13 4 5 11 7)) (.branch 13 5 (.path 7 3 2 1 13 5) (.path 7 11 5 4 13 12))) (.branch 13 2 (.path 7 11 1 2 13 4) (.branch 13 0 (.branch 13 9 (.path 3 11 1 0 13 9) (.path 9 2 1 0 13 4)) (.path 0 1 2 3 4 13)))) (.branch 13 5 (.branch 13 2 (.branch 13 1 (.path 1 13 5 4 3 7) (.path 7 11 1 2 13 12)) (.branch 13 1 (.path 7 3 2 1 13 5) (.path 1 2 3 4 5 13))) (.branch 13 2 (.branch 13 1 (.path 1 13 12 3 4 5) (.path 4 5 11 1 2 13)) (.branch 13 1 (.path 5 4 3 2 1 13) (.branch 13 9 (.branch 13 0 (.path 4 3 2 1 0 13) (.branch 13 10 (.path 3 11 1 0 10 13) (.branch 13 6 (.path 2 1 0 7 6 13) (.path 1 0 10 6 9 13)))) (.path 11 1 2 9 12 13)))))))) (.path 4 8 1 0 12 9)) (.branch 12 8 (.path 2 9 5 0 12 8) (.branch 12 10 (.path 5 11 1 2 10 12) (.next ⟨3,7,11⟩ (.branch 13 1 (.branch 13 5 (.branch 13 4 (.branch 13 2 (.branch 13 9 (.branch 13 8 (.branch 13 6 (.type 13) (.path 1 13 4 3 7 6)) (.path 3 7 8 1 13 5)) (.path 1 13 4 3 7 9)) (.path 7 3 2 1 13 5)) (.path 1 13 5 4 3 7)) (.branch 13 4 (.path 7 11 5 4 13 12) (.path 1 13 12 3 4 5))) (.branch 13 2 (.path 7 11 1 2 13 12) (.branch 13 9 (.path 11 1 2 9 13 12) (.branch 13 5 (.path 1 2 3 12 13 5) (.path 5 9 2 3 12 13))))))))))) (.path 0 1 2 3 12 6)) (.path 1 2 3 7 6 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert111 : Prohibits 111 :=
  certified 111 tree111 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree126 : Cert := (.first 0 ⟨7,10,0⟩ (.branch 12 1 (.branch 12 5 (.branch 12 3 (.branch 12 4 (.type 12) (.path 1 12 5 4 10 7)) (.type 12)) (.branch 12 4 (.branch 12 2 (.path 2 12 4 5 0 7) (.branch 12 3 (.path 5 0 10 2 3 12) (.branch 12 9 (.branch 12 11 (.path 0 10 2 3 11 12) (.branch 12 8 (.next ⟨0,8,1⟩ (.branch 13 5 (.branch 13 3 (.path 3 13 5 0 1 8) (.branch 13 2 (.branch 13 7 (.branch 13 4 (.branch 13 6 (.type 13) (.path 6 8 1 0 5 13)) (.path 4 8 1 0 7 13)) (.path 3 7 0 1 12 13)) (.path 3 2 1 0 5 13))) (.branch 13 3 (.path 3 13 12 1 0 5) (.branch 13 2 (.branch 13 4 (.branch 13 7 (.path 5 0 7 13 12 8) (.path 7 0 1 2 13 4)) (.path 4 5 0 1 2 13)) (.branch 13 4 (.path 0 1 2 3 4 13) (.branch 13 10 (.branch 13 11 (.branch 13 6 (.path 5 0 1 8 6 13) (.branch 13 7 (.path 4 8 1 0 7 13) (.path 3 7 0 1 12 13))) (.path 3 11 1 0 10 13)) (.path 5 0 10 8 12 13))))))) (.path 0 7 11 8 4 12))) (.path 9 7 0 1 12 4)))) (.path 4 5 0 1 12 6))) (.branch 12 2 (.branch 12 4 (.path 7 0 1 2 12 4) (.branch 12 5 (.branch 12 3 (.path 1 0 10 4 3 12) (.branch 12 8 (.path 3 7 0 1 8 12) (.branch 12 11 (.path 4 10 0 1 11 12) (.branch 12 9 (.next ⟨9,2,10⟩ (.branch 13 1 (.branch 13 3 (.branch 13 5 (.branch 13 0 (.branch 13 6 (.type 13) (.path 0 13 3 2 9 6)) (.path 10 0 1 13 12 9)) (.branch 13 0 (.branch 13 4 (.branch 13 7 (.branch 13 8 (.branch 13 6 (.type 13) (.path 0 13 3 2 9 6)) (.path 0 13 3 2 9 8)) (.path 2 9 7 0 13 4)) (.path 4 10 0 13 12 9)) (.path 9 5 0 1 13 3))) (.branch 13 4 (.branch 13 7 (.branch 13 0 (.path 0 13 4 3 2 9) (.path 10 0 1 13 12 9)) (.path 7 9 2 1 13 4)) (.branch 13 5 (.branch 13 7 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 7 3 2 1 13 5)) (.path 5 4 3 2 1 13)))) (.branch 13 0 (.branch 13 3 (.branch 13 8 (.branch 13 4 (.path 9 2 1 0 13 4) (.path 4 10 0 13 12 9)) (.path 9 8 1 0 13 3)) (.branch 13 4 (.path 9 2 1 0 13 4) (.path 4 3 2 1 0 13))) (.branch 13 3 (.branch 13 5 (.branch 13 8 (.branch 13 6 (.path 0 1 2 3 13 6) (.path 1 0 10 6 12 13)) (.path 3 13 5 0 1 8)) (.path 5 0 1 2 3 13)) (.branch 13 4 (.path 0 1 2 3 4 13) (.branch 13 7 (.branch 13 8 (.branch 13 5 (.path 3 2 1 0 5 13) (.branch 13 11 (.path 4 10 0 1 11 13) (.branch 13 6 (.path 0 1 2 9 6 13) (.path 1 0 10 6 12 13)))) (.path 4 8 1 0 7 13)) (.path 7 0 1 2 12 13))))))) (.next ⟨9,6,10⟩ (.branch 13 0 (.branch 13 3 (.path 9 6 10 0 13 3) (.branch 13 4 (.path 3 4 13 12 6 9) (.path 3 4 10 0 13 12))) (.branch 13 1 (.path 9 6 10 0 1 13) (.path 1 0 10 6 12 13)))))))) (.path 4 5 0 1 2 12))) (.path 2 1 0 7 6 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert126 : Prohibits 126 :=
  certified 126 tree126 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree127 : Cert := (.first 1 ⟨8,0,10⟩ (.branch 12 1 (.branch 12 5 (.branch 12 3 (.path 3 12 5 0 10 8) (.type 12)) (.branch 12 4 (.branch 12 2 (.type 12) (.branch 12 3 (.path 5 0 10 2 3 12) (.branch 12 9 (.branch 12 11 (.path 0 10 2 3 11 12) (.branch 12 7 (.next ⟨4,10,8⟩ (.branch 13 3 (.branch 13 0 (.branch 13 2 (.branch 13 5 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.path 8 4 5 0 13 2)) (.path 8 10 2 3 13 12)) (.branch 13 5 (.path 3 13 5 0 10 8) (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 0 (.path 0 13 2 3 4 8) (.path 8 10 0 5 13 12)) (.branch 13 0 (.path 0 13 2 3 4 8) (.path 0 5 4 3 2 13))) (.branch 13 0 (.path 0 13 12 4 3 2) (.branch 13 5 (.path 3 2 10 0 5 13) (.branch 13 1 (.path 3 4 5 0 1 13) (.branch 13 6 (.path 5 0 1 8 6 13) (.path 5 0 10 6 12 13)))))))) (.next ⟨4,10,8⟩ (.branch 13 0 (.branch 13 3 (.branch 13 2 (.branch 13 5 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.path 8 4 5 0 13 2)) (.path 8 10 2 3 13 12)) (.branch 13 2 (.path 0 13 2 3 4 8) (.path 0 13 12 4 3 2))) (.branch 13 5 (.path 8 10 0 5 13 12) (.branch 13 3 (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)) (.branch 13 2 (.path 0 5 4 3 2 13) (.branch 13 1 (.path 3 4 5 0 1 13) (.branch 13 11 (.path 4 10 0 1 11 13) (.branch 13 6 (.path 5 0 1 8 6 13) (.path 5 0 10 6 12 13))))))))))) (.branch 12 7 (.branch 12 11 (.path 0 10 2 3 11 12) (.next ⟨4,10,8⟩ (.branch 13 0 (.branch 13 2 (.branch 13 3 (.branch 13 5 (.branch 13 9 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.path 0 13 2 9 8 4)) (.path 8 4 5 0 13 2)) (.path 0 13 2 3 4 8)) (.branch 13 3 (.path 8 10 2 3 13 12) (.path 0 13 12 4 3 2))) (.branch 13 5 (.path 8 10 0 5 13 12) (.branch 13 2 (.path 0 5 4 12 13 2) (.branch 13 3 (.path 5 0 10 2 3 13) (.branch 13 9 (.path 0 10 2 9 13 12) (.path 9 2 3 4 12 13)))))))) (.path 9 7 0 1 12 4))))) (.path 4 5 0 1 12 6))) (.branch 12 2 (.branch 12 5 (.branch 12 3 (.path 3 12 5 0 1 8) (.branch 12 4 (.type 12) (.branch 12 7 (.branch 12 11 (.path 4 10 0 1 11 12) (.branch 12 9 (.next ⟨9,10,2⟩ (.branch 13 1 (.branch 13 4 (.branch 13 0 (.branch 13 3 (.branch 13 6 (.type 13) (.path 0 13 3 2 9 6)) (.path 0 13 4 3 2 9)) (.path 10 0 1 13 12 9)) (.branch 13 3 (.path 10 4 3 13 12 9) (.branch 13 5 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 5 4 3 2 1 13)))) (.branch 13 0 (.branch 13 3 (.branch 13 4 (.path 9 2 1 0 13 4) (.path 4 10 0 13 12 9)) (.branch 13 4 (.path 9 2 1 0 13 4) (.path 4 3 2 1 0 13))) (.branch 13 3 (.branch 13 5 (.branch 13 6 (.path 0 1 2 3 13 6) (.path 1 0 10 6 12 13)) (.path 5 0 1 2 3 13)) (.branch 13 4 (.path 0 1 2 3 4 13) (.branch 13 5 (.path 3 2 1 0 5 13) (.branch 13 6 (.path 0 1 2 9 6 13) (.path 1 0 10 6 12 13)))))))) (.next ⟨9,10,6⟩ (.branch 13 0 (.branch 13 4 (.branch 13 2 (.branch 13 11 (.branch 13 1 (.path 1 13 4 10 6 9) (.path 1 0 13 12 6 9)) (.path 0 13 2 9 6 11)) (.branch 13 11 (.path 0 13 11 6 9 2) (.branch 13 3 (.path 0 13 3 2 9 6) (.path 0 13 4 3 2 9)))) (.branch 13 3 (.path 9 6 10 0 13 3) (.path 3 4 10 0 13 12))) (.branch 13 1 (.path 9 6 10 0 1 13) (.path 1 0 10 6 12 13)))))) (.path 2 12 5 0 7 8)))) (.path 5 0 1 2 12 6)) (.type 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert127 : Prohibits 127 :=
  certified 127 tree127 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree164 : Cert := (.path 1 11 3 4 10 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert164 : Prohibits 164 :=
  certified 164 tree164 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree165 : Cert := (.path 1 11 3 4 10 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert165 : Prohibits 165 :=
  certified 165 tree165 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree167 : Cert := (.path 1 11 3 4 10 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert167 : Prohibits 167 :=
  certified 167 tree167 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree168 : Cert := (.path 1 11 3 4 10 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert168 : Prohibits 168 :=
  certified 168 tree168 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree169 : Cert := (.path 1 11 3 4 10 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert169 : Prohibits 169 :=
  certified 169 tree169 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree171 : Cert := (.path 1 11 3 4 10 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert171 : Prohibits 171 :=
  certified 171 tree171 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree172 : Cert := (.path 1 11 3 4 10 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert172 : Prohibits 172 :=
  certified 172 tree172 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree173 : Cert := (.path 1 11 3 4 10 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert173 : Prohibits 173 :=
  certified 173 tree173 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree175 : Cert := (.path 1 11 3 4 10 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert175 : Prohibits 175 :=
  certified 175 tree175 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree183 : Cert := (.path 1 11 3 4 10 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert183 : Prohibits 183 :=
  certified 183 tree183 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree184 : Cert := (.path 0 7 3 2 9 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert184 : Prohibits 184 :=
  certified 184 tree184 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree185 : Cert := (.path 1 11 3 4 10 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert185 : Prohibits 185 :=
  certified 185 tree185 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree187 : Cert := (.path 1 11 3 4 10 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert187 : Prohibits 187 :=
  certified 187 tree187 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree188 : Cert := (.path 0 7 3 2 9 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert188 : Prohibits 188 :=
  certified 188 tree188 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree189 : Cert := (.path 1 11 3 4 10 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert189 : Prohibits 189 :=
  certified 189 tree189 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree191 : Cert := (.path 1 11 3 4 10 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert191 : Prohibits 191 :=
  certified 191 tree191 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree204 : Cert := (.path 0 10 2 3 11 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert204 : Prohibits 204 :=
  certified 204 tree204 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree205 : Cert := (.path 0 10 2 3 11 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert205 : Prohibits 205 :=
  certified 205 tree205 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree207 : Cert := (.path 0 10 2 3 11 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert207 : Prohibits 207 :=
  certified 207 tree207 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree220 : Cert := (.path 0 7 3 2 9 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert220 : Prohibits 220 :=
  certified 220 tree220 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree221 : Cert := (.path 0 10 2 3 11 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert221 : Prohibits 221 :=
  certified 221 tree221 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree223 : Cert := (.path 0 10 2 3 11 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert223 : Prohibits 223 :=
  certified 223 tree223 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree236 : Cert := (.path 1 11 3 4 10 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert236 : Prohibits 236 :=
  certified 236 tree236 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree237 : Cert := (.path 1 11 3 4 10 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert237 : Prohibits 237 :=
  certified 237 tree237 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree238 : Cert := (.path 1 8 4 3 7 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert238 : Prohibits 238 :=
  certified 238 tree238 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree239 : Cert := (.path 1 11 3 4 10 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert239 : Prohibits 239 :=
  certified 239 tree239 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree254 : Cert := (.path 1 11 3 4 10 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert254 : Prohibits 254 :=
  certified 254 tree254 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree255 : Cert := (.path 1 11 3 4 10 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert255 : Prohibits 255 :=
  certified 255 tree255 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree492 : Cert := (.first 0 ⟨7,10,0⟩ (.branch 12 1 (.branch 12 5 (.branch 12 3 (.branch 12 8 (.branch 12 4 (.type 12) (.path 1 12 5 4 10 7)) (.path 3 12 5 0 10 8)) (.type 12)) (.branch 12 3 (.path 3 12 6 10 0 5) (.branch 12 4 (.branch 12 2 (.path 5 0 7 3 2 12) (.branch 12 9 (.path 3 7 0 1 12 9) (.branch 12 8 (.branch 12 11 (.path 0 10 2 3 11 12) (.next ⟨0,8,1⟩ (.branch 13 5 (.branch 13 2 (.branch 13 7 (.branch 13 4 (.branch 13 6 (.type 13) (.path 6 8 1 0 5 13)) (.path 4 8 1 0 7 13)) (.path 7 0 5 13 12 8)) (.branch 13 3 (.path 3 13 5 0 1 8) (.path 3 2 1 0 5 13))) (.branch 13 2 (.branch 13 4 (.branch 13 7 (.path 5 0 7 13 12 8) (.path 7 0 1 2 13 4)) (.path 4 5 0 1 2 13)) (.branch 13 3 (.path 5 0 1 2 3 13) (.branch 13 7 (.path 5 0 7 13 12 8) (.path 3 7 0 1 12 13))))))) (.path 3 7 10 8 1 12)))) (.path 3 4 5 0 1 12)))) (.branch 12 5 (.branch 12 3 (.path 1 0 10 6 12 3) (.branch 12 2 (.branch 12 4 (.path 7 0 1 2 12 4) (.branch 12 8 (.path 3 7 0 1 8 12) (.branch 12 9 (.branch 12 11 (.path 4 10 0 1 11 12) (.next ⟨0,9,5⟩ (.branch 13 1 (.branch 13 4 (.branch 13 7 (.branch 13 2 (.branch 13 6 (.type 13) (.path 6 9 5 0 1 13)) (.path 2 9 5 0 7 13)) (.path 7 0 1 13 12 9)) (.branch 13 3 (.path 9 5 0 1 13 3) (.path 3 4 5 0 1 13))) (.branch 13 4 (.branch 13 2 (.branch 13 7 (.path 1 0 7 13 12 9) (.path 7 0 1 2 13 4)) (.path 2 1 0 5 4 13)) (.branch 13 3 (.path 1 0 5 4 3 13) (.branch 13 7 (.path 1 0 7 13 12 9) (.path 3 7 0 5 12 13))))))) (.path 1 8 10 9 5 12)))) (.path 3 2 1 0 5 12))) (.type 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert492 : Prohibits 492 :=
  certified 492 tree492 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree493 : Cert := (.path 2 9 5 0 7 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert493 : Prohibits 493 :=
  certified 493 tree493 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree495 : Cert := (.first 1 ⟨8,0,10⟩ (.branch 12 1 (.branch 12 5 (.branch 12 3 (.path 3 12 5 0 10 8) (.type 12)) (.branch 12 4 (.branch 12 2 (.type 12) (.branch 12 3 (.path 5 0 10 2 3 12) (.branch 12 9 (.branch 12 11 (.path 0 10 2 3 11 12) (.branch 12 7 (.next ⟨4,10,8⟩ (.branch 13 5 (.branch 13 3 (.branch 13 1 (.branch 13 2 (.branch 13 0 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.path 3 13 5 0 10 8)) (.path 8 10 2 3 13 5)) (.path 3 13 12 1 8 10)) (.branch 13 2 (.branch 13 0 (.path 0 13 2 3 4 8) (.path 8 10 0 5 13 12)) (.branch 13 1 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 1 2 3 4 5 13)))) (.branch 13 0 (.branch 13 3 (.branch 13 2 (.path 8 4 5 0 13 2) (.path 8 10 2 3 13 12)) (.branch 13 2 (.path 0 13 2 3 4 8) (.path 2 3 4 5 0 13))) (.branch 13 3 (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)) (.branch 13 2 (.path 0 5 4 3 2 13) (.branch 13 1 (.path 3 4 5 0 1 13) (.branch 13 6 (.path 5 0 1 8 6 13) (.path 5 0 10 6 12 13)))))))) (.next ⟨4,10,8⟩ (.branch 13 3 (.branch 13 5 (.branch 13 1 (.branch 13 0 (.branch 13 2 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.path 8 10 2 3 13 5)) (.path 3 13 5 0 10 8)) (.path 3 13 12 1 8 10)) (.branch 13 0 (.branch 13 2 (.path 8 4 5 0 13 2) (.path 8 10 2 3 13 12)) (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 0 (.path 0 13 2 3 4 8) (.path 8 10 0 5 13 12)) (.branch 13 0 (.path 0 13 2 3 4 8) (.path 0 5 4 3 2 13))) (.branch 13 5 (.branch 13 1 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 1 2 3 4 5 13)) (.branch 13 0 (.path 2 3 4 5 0 13) (.branch 13 1 (.path 3 4 5 0 1 13) (.branch 13 6 (.path 5 0 1 8 6 13) (.path 5 0 10 6 12 13)))))))))) (.path 5 9 10 8 1 12)))) (.path 4 5 0 1 12 6))) (.branch 12 5 (.branch 12 2 (.branch 12 3 (.path 3 12 5 0 1 8) (.branch 12 4 (.type 12) (.branch 12 7 (.branch 12 11 (.path 4 10 0 1 11 12) (.branch 12 9 (.next ⟨4,5,9⟩ (.branch 13 3 (.branch 13 1 (.path 1 13 3 4 5 9) (.branch 13 0 (.branch 13 8 (.branch 13 2 (.branch 13 6 (.type 13) (.path 6 9 5 0 13 3)) (.path 2 9 5 0 13 8)) (.path 4 8 1 0 13 12)) (.path 1 0 5 4 3 13))) (.branch 13 1 (.path 1 13 12 5 4 3) (.branch 13 0 (.branch 13 2 (.branch 13 8 (.path 3 4 8 13 12 9) (.path 3 4 8 1 0 13)) (.path 4 3 2 1 0 13)) (.branch 13 2 (.path 4 5 0 1 2 13) (.branch 13 6 (.path 0 1 2 9 6 13) (.branch 13 8 (.path 9 5 0 1 8 13) (.path 8 1 0 5 12 13)))))))) (.path 1 8 10 9 5 12))) (.path 2 12 5 0 7 8)))) (.path 2 1 0 5 12 6)) (.path 5 0 1 8 6 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert495 : Prohibits 495 :=
  certified 495 tree495 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree511 : Cert := (.first 1 ⟨8,0,10⟩ (.branch 12 1 (.branch 12 5 (.branch 12 3 (.path 3 12 5 0 10 8) (.type 12)) (.branch 12 4 (.branch 12 3 (.path 3 12 6 10 0 5) (.branch 12 2 (.type 12) (.branch 12 7 (.branch 12 11 (.path 0 10 2 3 11 12) (.branch 12 9 (.next ⟨4,10,8⟩ (.branch 13 3 (.branch 13 5 (.branch 13 1 (.branch 13 0 (.branch 13 2 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.path 8 10 2 3 13 5)) (.path 3 13 5 0 10 8)) (.path 3 13 12 1 8 10)) (.branch 13 0 (.branch 13 2 (.path 8 4 5 0 13 2) (.path 8 10 2 3 13 12)) (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 0 (.path 0 13 2 3 4 8) (.path 8 10 0 5 13 12)) (.branch 13 0 (.path 0 13 2 3 4 8) (.path 0 5 4 3 2 13))) (.branch 13 5 (.branch 13 1 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 1 2 3 4 5 13)) (.branch 13 0 (.path 2 3 4 5 0 13) (.branch 13 1 (.path 3 4 5 0 1 13) (.branch 13 6 (.path 5 0 1 8 6 13) (.path 5 0 10 6 12 13)))))))) (.next ⟨4,10,8⟩ (.branch 13 5 (.branch 13 2 (.branch 13 0 (.branch 13 3 (.branch 13 1 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.path 3 13 12 1 8 10)) (.path 0 13 2 3 4 8)) (.path 8 10 0 5 13 12)) (.branch 13 3 (.path 8 10 2 3 13 5) (.branch 13 1 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 1 2 3 4 5 13)))) (.branch 13 0 (.branch 13 2 (.path 8 4 5 0 13 2) (.branch 13 3 (.path 8 10 2 3 13 12) (.path 2 3 4 5 0 13))) (.branch 13 2 (.path 0 5 4 12 13 2) (.branch 13 3 (.path 5 0 10 2 3 13) (.branch 13 1 (.path 3 4 5 0 1 13) (.branch 13 6 (.path 5 0 1 8 6 13) (.path 5 0 10 6 12 13)))))))))) (.branch 12 9 (.branch 12 11 (.path 0 10 2 3 11 12) (.next ⟨4,10,8⟩ (.branch 13 3 (.branch 13 0 (.branch 13 2 (.branch 13 5 (.branch 13 1 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.path 3 13 12 1 8 10)) (.path 8 4 5 0 13 2)) (.path 8 10 2 3 13 12)) (.branch 13 5 (.path 3 13 5 0 10 8) (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)))) (.branch 13 2 (.branch 13 0 (.path 0 13 2 3 4 8) (.branch 13 5 (.path 8 10 0 5 13 12) (.path 0 5 4 3 2 13))) (.branch 13 0 (.path 0 13 12 4 3 2) (.branch 13 5 (.path 3 2 10 0 5 13) (.branch 13 1 (.path 3 4 5 0 1 13) (.branch 13 6 (.path 5 0 1 8 6 13) (.path 5 0 10 6 12 13))))))))) (.path 9 7 0 1 12 4))))) (.path 4 5 0 1 12 6))) (.branch 12 5 (.branch 12 2 (.branch 12 3 (.path 3 12 5 0 1 8) (.branch 12 4 (.type 12) (.branch 12 7 (.branch 12 11 (.path 4 10 0 1 11 12) (.branch 12 9 (.first 0 ⟨7,8,9⟩ (.branch 13 1 (.branch 13 4 (.branch 13 2 (.type 13) (.path 7 9 2 1 13 4)) (.branch 13 3 (.branch 13 5 (.branch 13 10 (.branch 13 2 (.path 2 13 5 4 8 7) (.branch 13 0 (.path 0 13 3 2 9 8) (.branch 13 12 (.branch 13 11 (.path 2 12 13 11 8 4) (.next ⟨12,7,2⟩ (.branch 14 4 (.branch 14 1 (.path 7 12 2 1 14 4) (.branch 14 0 (.path 12 2 1 0 14 4) (.path 4 14 13 1 0 7))) (.branch 14 3 (.branch 14 5 (.branch 14 1 (.branch 14 10 (.branch 14 8 (.path 2 12 13 14 8 4) (.path 4 8 7 12 13 14)) (.path 7 10 2 1 14 5)) (.branch 14 8 (.path 2 12 13 14 8 4) (.path 8 1 2 3 14 5))) (.branch 14 0 (.branch 14 8 (.path 2 12 5 0 14 8) (.path 4 8 7 0 14 13)) (.path 0 5 12 2 3 14))) (.branch 14 5 (.branch 14 1 (.path 7 3 2 1 14 5) (.path 1 2 3 4 5 14)) (.branch 14 0 (.path 2 3 4 5 0 14) (.branch 14 1 (.path 3 4 5 0 1 14) (.branch 14 6 (.path 2 1 0 7 6 14) (.branch 14 8 (.path 12 5 0 1 8 14) (.path 8 7 0 5 13 14)))))))))) (.path 12 9 8 1 13 3)))) (.path 1 13 3 4 10 9)) (.path 1 13 3 4 5 9)) (.path 1 13 6 7 3 4))) (.branch 13 0 (.branch 13 2 (.branch 13 4 (.branch 13 11 (.branch 13 5 (.path 7 8 1 2 13 5) (.branch 13 3 (.path 9 8 1 0 13 3) (.branch 13 12 (.branch 13 10 (.path 1 8 10 13 12 5) (.next ⟨12,7,5⟩ (.branch 14 1 (.branch 14 4 (.path 1 14 4 5 12 7) (.branch 14 3 (.path 1 14 3 4 5 12) (.path 1 14 13 4 3 7))) (.branch 14 0 (.branch 14 2 (.branch 14 4 (.branch 14 11 (.branch 14 8 (.path 1 8 14 13 12 5) (.path 1 8 7 12 13 14)) (.path 7 11 1 2 14 4)) (.branch 14 8 (.path 1 8 14 13 12 5) (.path 8 4 5 0 14 2))) (.branch 14 3 (.branch 14 8 (.path 2 12 5 0 14 8) (.path 7 8 1 2 13 14)) (.path 3 2 12 5 0 14))) (.branch 14 2 (.branch 14 4 (.path 7 0 1 2 14 4) (.path 4 5 0 1 2 14)) (.branch 14 3 (.path 5 0 1 2 3 14) (.branch 14 4 (.path 0 1 2 3 4 14) (.branch 14 6 (.path 2 1 0 7 6 14) (.branch 14 8 (.path 12 5 0 1 8 14) (.path 7 8 1 2 13 14)))))))))) (.path 12 9 8 1 0 13)))) (.path 9 11 1 0 13 4)) (.path 4 8 7 0 13 2)) (.branch 13 3 (.path 9 8 1 0 13 3) (.path 3 2 1 0 13 6))) (.branch 13 2 (.branch 13 5 (.path 2 13 5 0 7 8) (.path 5 0 1 2 13 6)) (.path 2 1 0 7 6 13))))) (.next ⟨9,10,2⟩ (.branch 13 1 (.branch 13 3 (.branch 13 5 (.branch 13 4 (.branch 13 0 (.branch 13 6 (.type 13) (.path 0 13 3 2 9 6)) (.path 9 10 0 1 13 3)) (.path 1 13 3 4 10 9)) (.path 1 13 12 5 9 10)) (.branch 13 4 (.branch 13 0 (.path 0 13 4 3 2 9) (.path 9 10 0 1 13 12)) (.branch 13 5 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 5 4 3 2 1 13)))) (.branch 13 0 (.branch 13 4 (.path 9 2 1 0 13 4) (.branch 13 3 (.path 9 10 4 3 13 12) (.path 4 3 2 1 0 13))) (.branch 13 4 (.path 0 1 2 12 13 4) (.branch 13 3 (.path 1 0 10 4 3 13) (.branch 13 5 (.path 3 2 1 0 5 13) (.branch 13 6 (.path 0 1 2 9 6 13) (.path 1 0 10 6 12 13)))))))))) (.path 2 12 5 0 7 8)))) (.path 2 1 0 5 12 6)) (.path 5 0 1 8 6 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert511 : Prohibits 511 :=
  certified 511 tree511 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree512 : Cert := (.first 1 ⟨10,0,1⟩ (.branch 12 2 (.branch 12 5 (.branch 12 4 (.type 12) (.branch 12 8 (.branch 12 3 (.path 1 0 10 4 3 12) (.branch 12 7 (.branch 12 9 (.path 10 0 1 8 12 9) (.branch 12 11 (.first 0 ⟨11,5,12⟩ (.branch 13 0 (.branch 13 4 (.branch 13 9 (.branch 13 1 (.type 13) (.path 12 11 1 0 13 4)) (.branch 13 2 (.branch 13 7 (.path 11 5 9 2 13 7) (.path 11 12 7 0 13 4)) (.type 13))) (.branch 13 3 (.branch 13 8 (.branch 13 9 (.branch 13 1 (.path 1 13 3 4 5 12) (.path 12 11 1 0 13 9)) (.path 9 5 11 3 13 8)) (.path 0 13 3 4 8 12)) (.path 3 4 5 0 13 6))) (.branch 13 1 (.branch 13 4 (.branch 13 7 (.branch 13 9 (.branch 13 3 (.path 12 5 0 1 13 3) (.path 12 11 3 4 13 9)) (.path 9 5 11 1 13 7)) (.path 12 7 0 1 13 4)) (.path 4 5 0 1 13 6)) (.path 1 0 5 12 6 13)))) (.path 11 10 0 7 12 8))) (.path 3 7 0 1 8 12))) (.branch 12 3 (.path 0 1 8 4 3 12) (.branch 12 7 (.path 4 8 1 0 7 12) (.branch 12 9 (.branch 12 11 (.path 7 0 1 11 12 9) (.next ⟨2,10,11⟩ (.branch 13 1 (.branch 13 3 (.branch 13 0 (.branch 13 4 (.branch 13 6 (.type 13) (.branch 13 9 (.branch 13 7 (.path 7 13 9 2 10 11) (.path 11 6 7 0 13 4)) (.path 0 13 3 2 9 6))) (.path 4 10 11 1 13 12)) (.path 0 10 11 3 13 12)) (.branch 13 4 (.branch 13 7 (.path 7 13 12 2 10 11) (.path 7 3 11 1 13 12)) (.path 4 3 11 1 13 12))) (.branch 13 0 (.branch 13 3 (.branch 13 8 (.path 10 11 1 8 13 12) (.path 8 1 11 3 13 12)) (.path 3 11 1 0 13 12)) (.branch 13 7 (.path 11 1 0 7 13 12) (.path 7 0 1 2 12 13)))))) (.branch 12 11 (.next ⟨0,10,11⟩ (.branch 13 1 (.branch 13 4 (.branch 13 7 (.branch 13 5 (.branch 13 6 (.type 13) (.branch 13 9 (.path 11 10 0 7 13 9) (.path 9 6 10 0 1 13))) (.branch 13 9 (.path 11 10 0 7 13 9) (.path 9 5 11 1 13 7))) (.path 7 0 10 4 13 12)) (.path 4 10 0 1 13 12)) (.branch 13 7 (.branch 13 8 (.path 10 0 1 8 13 12) (.path 8 1 0 7 13 12)) (.path 7 0 1 11 12 13)))) (.next ⟨2,10,11⟩ (.branch 13 1 (.branch 13 3 (.branch 13 0 (.branch 13 6 (.type 13) (.branch 13 4 (.branch 13 9 (.branch 13 7 (.path 7 13 9 2 10 11) (.path 11 6 7 0 13 4)) (.path 0 13 3 2 9 6)) (.path 1 13 3 4 10 6))) (.path 0 10 11 3 13 12)) (.branch 13 4 (.branch 13 7 (.path 7 13 12 2 10 11) (.path 7 3 11 1 13 12)) (.path 4 3 11 1 13 12))) (.branch 13 0 (.branch 13 3 (.branch 13 8 (.path 10 11 1 8 13 12) (.path 8 1 11 3 13 12)) (.path 3 11 1 0 13 12)) (.branch 13 7 (.path 11 1 0 7 13 12) (.path 7 0 1 2 12 13))))))))))) (.path 5 0 1 2 12 6)) (.type 12)))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert512 : Prohibits 512 :=
  certified 512 tree512 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree513 : Cert := (.path 2 9 5 0 7 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert513 : Prohibits 513 :=
  certified 513 tree513 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree515 : Cert := (.path 8 7 9 2 10 11)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert515 : Prohibits 515 :=
  certified 515 tree515 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree516 : Cert := (.first 3 ⟨1,2,10⟩ (.branch 12 3 (.branch 12 0 (.branch 12 5 (.path 1 2 10 6 12 5) (.branch 12 9 (.branch 12 8 (.branch 12 11 (.branch 12 7 (.branch 12 4 (.type 12) (.first 0 ⟨12,3,11⟩ (.branch 13 2 (.branch 13 4 (.branch 13 1 (.type 13) (.path 12 11 1 2 13 4)) (.branch 13 5 (.branch 13 8 (.branch 13 1 (.path 1 13 5 4 3 12) (.branch 13 7 (.branch 13 0 (.path 4 3 11 1 0 13) (.branch 13 9 (.path 11 1 0 7 13 9) (.branch 13 10 (.path 9 12 3 4 10 13) (.next ⟨9,11,6⟩ (.branch 14 1 (.branch 14 4 (.path 9 6 11 1 14 4) (.branch 14 5 (.branch 14 3 (.path 4 3 14 13 6 9) (.path 4 3 11 1 14 13)) (.branch 14 3 (.path 1 14 3 4 5 9) (.path 1 14 13 5 4 3)))) (.branch 14 2 (.branch 14 0 (.path 9 6 11 1 0 14) (.path 0 1 11 6 13 14)) (.branch 14 8 (.branch 14 3 (.branch 14 0 (.path 6 9 2 1 0 14) (.path 0 1 11 3 14 13)) (.path 3 2 9 6 8 14)) (.branch 14 4 (.path 9 2 1 8 4 14) (.branch 14 3 (.path 6 8 1 2 3 14) (.path 3 11 1 8 13 14)))))))))) (.path 7 12 11 1 2 13))) (.path 8 12 3 2 13 5)) (.path 5 4 3 2 13 6))) (.branch 13 1 (.branch 13 4 (.branch 13 9 (.branch 13 5 (.path 12 3 2 1 13 5) (.branch 13 7 (.branch 13 0 (.path 2 3 11 5 0 13) (.branch 13 8 (.path 11 5 0 7 13 8) (.branch 13 10 (.path 3 12 8 1 13 10) (.next ⟨8,11,6⟩ (.branch 14 5 (.branch 14 2 (.path 2 14 5 11 6 8) (.branch 14 1 (.branch 14 3 (.path 2 3 14 13 6 8) (.path 2 3 11 5 14 13)) (.branch 14 3 (.path 8 1 2 3 14 5) (.path 3 2 1 13 14 5)))) (.branch 14 4 (.branch 14 0 (.path 0 14 4 8 6 11) (.path 0 5 11 6 13 14)) (.branch 14 9 (.branch 14 3 (.branch 14 0 (.path 0 14 3 4 8 6) (.path 0 5 11 3 14 13)) (.path 3 4 8 6 9 14)) (.branch 14 2 (.path 8 4 5 9 2 14) (.branch 14 3 (.path 8 6 9 2 3 14) (.path 2 3 11 6 13 14)))))))))) (.path 7 3 11 1 13 9))) (.path 12 9 2 1 13 4)) (.path 4 3 2 1 13 6)) (.path 1 2 3 12 6 13))))) (.path 7 10 2 1 8 12)) (.path 10 11 1 8 12 9)) (.branch 12 4 (.type 12) (.path 4 8 1 0 12 9))) (.branch 12 8 (.path 2 9 5 0 12 8) (.branch 12 4 (.path 9 2 1 0 12 4) (.branch 12 7 (.path 8 1 2 10 7 12) (.branch 12 11 (.next ⟨0,1,7⟩ (.branch 13 2 (.branch 13 8 (.branch 13 5 (.branch 13 3 (.branch 13 6 (.type 13) (.path 6 7 0 1 2 13)) (.path 3 7 0 1 8 13)) (.branch 13 9 (.path 7 0 1 8 13 9) (.path 9 5 0 1 8 13))) (.branch 13 4 (.path 7 0 1 2 13 4) (.path 4 8 1 0 12 13))) (.branch 13 8 (.branch 13 9 (.path 7 0 1 2 9 13) (.path 9 2 1 0 12 13)) (.branch 13 4 (.path 2 1 0 12 13 4) (.path 4 8 1 0 12 13))))) (.next ⟨0,1,7⟩ (.branch 13 8 (.branch 13 5 (.branch 13 2 (.branch 13 3 (.branch 13 6 (.type 13) (.path 6 7 0 1 2 13)) (.path 3 7 0 1 8 13)) (.branch 13 3 (.branch 13 10 (.branch 13 6 (.path 0 1 2 3 13 6) (.branch 13 9 (.path 7 0 1 2 9 13) (.path 9 2 1 0 12 13))) (.path 3 13 8 1 0 10)) (.path 3 2 1 0 5 13))) (.branch 13 9 (.path 7 0 1 8 13 9) (.path 9 5 0 1 8 13))) (.branch 13 4 (.path 7 0 1 8 4 13) (.path 4 8 1 0 12 13)))))))))) (.path 0 1 2 3 12 6)) (.type 12)))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert516 : Prohibits 516 :=
  certified 516 tree516 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree517 : Cert := (.path 2 9 5 0 7 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert517 : Prohibits 517 :=
  certified 517 tree517 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree519 : Cert := (.first 0 ⟨7,10,0⟩ (.branch 12 1 (.branch 12 5 (.branch 12 3 (.branch 12 2 (.type 12) (.path 7 10 2 1 12 5)) (.type 12)) (.branch 12 4 (.branch 12 2 (.path 2 12 4 5 0 7) (.branch 12 9 (.branch 12 3 (.path 5 0 10 2 3 12) (.branch 12 8 (.path 0 10 2 9 12 8) (.branch 12 11 (.path 0 7 8 4 12 11) (.next ⟨8,6,10⟩ (.branch 13 0 (.branch 13 3 (.path 8 6 10 0 13 3) (.branch 13 11 (.branch 13 4 (.branch 13 2 (.path 3 2 13 12 6 8) (.path 3 2 10 0 13 12)) (.path 0 13 11 3 4 8)) (.path 0 13 12 6 11 3))) (.branch 13 5 (.path 8 6 10 0 5 13) (.path 5 0 10 6 12 13))))))) (.path 9 7 0 1 12 4))) (.path 4 5 0 1 12 6))) (.branch 12 5 (.branch 12 2 (.branch 12 4 (.path 7 0 1 2 12 4) (.branch 12 8 (.branch 12 3 (.path 1 0 10 4 3 12) (.branch 12 9 (.path 10 0 1 8 12 9) (.branch 12 11 (.path 9 7 0 1 11 12) (.next ⟨9,6,10⟩ (.branch 13 0 (.branch 13 3 (.path 9 6 10 0 13 3) (.branch 13 11 (.branch 13 2 (.branch 13 4 (.path 3 4 13 12 6 9) (.path 3 4 10 0 13 12)) (.path 0 13 11 3 2 9)) (.path 0 13 12 6 11 3))) (.branch 13 1 (.path 9 6 10 0 1 13) (.path 1 0 10 6 12 13))))))) (.path 2 12 5 0 7 8))) (.path 2 1 0 5 12 6)) (.type 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert519 : Prohibits 519 :=
  certified 519 tree519 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree524 : Cert := (.first 3 ⟨1,2,10⟩ (.branch 12 0 (.branch 12 3 (.branch 12 5 (.path 1 2 10 6 12 5) (.branch 12 9 (.branch 12 4 (.type 12) (.branch 12 8 (.branch 12 7 (.branch 12 11 (.first 0 ⟨12,3,11⟩ (.branch 13 2 (.branch 13 4 (.branch 13 1 (.type 13) (.path 12 11 1 2 13 4)) (.branch 13 5 (.branch 13 8 (.branch 13 1 (.path 1 13 5 4 3 12) (.branch 13 0 (.path 4 3 11 1 0 13) (.branch 13 9 (.path 3 11 1 8 13 9) (.branch 13 7 (.branch 13 10 (.path 9 12 3 4 10 13) (.next ⟨9,11,6⟩ (.branch 14 4 (.branch 14 2 (.path 11 6 9 2 14 4) (.branch 14 1 (.path 6 9 2 1 14 4) (.path 4 14 13 2 1 11))) (.branch 14 5 (.branch 14 3 (.path 4 3 14 13 6 9) (.path 4 3 11 6 13 14)) (.branch 14 3 (.path 6 9 5 4 3 14) (.path 4 3 11 6 13 14)))))) (.path 3 7 0 1 8 13))))) (.path 8 12 3 2 13 5)) (.path 5 4 3 2 13 6))) (.branch 13 1 (.branch 13 4 (.branch 13 9 (.branch 13 5 (.path 12 3 2 1 13 5) (.branch 13 0 (.path 2 3 11 5 0 13) (.branch 13 8 (.path 8 13 9 2 3 11) (.branch 13 7 (.branch 13 10 (.path 3 12 8 1 13 10) (.next ⟨8,11,6⟩ (.branch 14 2 (.branch 14 4 (.path 2 14 4 8 6 11) (.branch 14 5 (.path 2 14 5 4 8 6) (.path 2 14 13 4 5 11))) (.branch 14 1 (.branch 14 3 (.path 2 3 14 13 6 8) (.path 2 3 11 6 13 14)) (.branch 14 3 (.path 6 8 1 2 3 14) (.path 2 3 11 6 13 14)))))) (.path 3 7 0 1 13 9))))) (.path 12 9 2 1 13 4)) (.path 4 3 2 1 13 6)) (.path 1 2 3 12 6 13)))) (.path 10 11 1 8 12 9)) (.path 7 10 2 1 8 12)) (.path 4 8 1 0 12 9))) (.branch 12 4 (.path 9 2 1 0 12 4) (.branch 12 8 (.path 2 9 5 0 12 8) (.branch 12 7 (.path 8 1 2 10 7 12) (.branch 12 11 (.next ⟨0,1,7⟩ (.branch 13 2 (.branch 13 8 (.branch 13 5 (.branch 13 3 (.branch 13 6 (.type 13) (.path 6 7 0 1 2 13)) (.path 3 7 0 1 8 13)) (.branch 13 9 (.path 7 0 1 8 13 9) (.path 9 5 0 1 8 13))) (.branch 13 4 (.path 7 0 1 2 13 4) (.path 4 8 1 0 12 13))) (.branch 13 8 (.branch 13 9 (.path 7 0 1 2 9 13) (.path 9 2 1 0 12 13)) (.branch 13 4 (.path 2 1 0 12 13 4) (.path 4 8 1 0 12 13))))) (.next ⟨0,1,7⟩ (.branch 13 2 (.branch 13 8 (.branch 13 5 (.branch 13 3 (.branch 13 6 (.type 13) (.path 6 7 0 1 2 13)) (.path 3 7 0 1 8 13)) (.branch 13 11 (.branch 13 4 (.path 7 0 1 2 13 4) (.path 4 5 0 1 2 13)) (.path 2 13 12 0 5 11))) (.branch 13 4 (.path 7 0 1 2 13 4) (.path 4 8 1 0 12 13))) (.branch 13 8 (.branch 13 9 (.path 7 0 1 2 9 13) (.path 9 2 1 0 12 13)) (.branch 13 4 (.path 2 1 0 12 13 4) (.path 4 8 1 0 12 13))))))))))) (.path 3 2 1 0 12 6)) (.type 12)))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert524 : Prohibits 524 :=
  certified 524 tree524 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree525 : Cert := (.path 2 9 5 0 7 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert525 : Prohibits 525 :=
  certified 525 tree525 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree527 : Cert := (.first 0 ⟨7,10,11⟩ (.branch 12 1 (.branch 12 4 (.branch 12 2 (.type 12) (.branch 12 5 (.path 7 10 2 1 12 5) (.branch 12 9 (.branch 12 0 (.type 12) (.branch 12 3 (.path 5 0 10 2 3 12) (.branch 12 8 (.path 0 10 2 9 12 8) (.next ⟨8,6,10⟩ (.branch 13 0 (.branch 13 3 (.path 8 6 10 0 13 3) (.branch 13 2 (.path 3 2 13 12 6 8) (.path 3 2 10 0 13 12))) (.branch 13 5 (.path 8 6 10 0 5 13) (.path 5 0 10 6 12 13))))))) (.path 7 9 2 1 12 4)))) (.branch 12 5 (.path 1 12 5 4 10 7) (.path 1 12 6 10 4 5))) (.branch 12 2 (.branch 12 0 (.branch 12 4 (.path 7 11 1 2 12 4) (.type 12)) (.branch 12 5 (.branch 12 4 (.path 7 0 1 2 12 4) (.branch 12 8 (.branch 12 3 (.path 1 0 10 4 3 12) (.branch 12 9 (.path 10 0 1 8 12 9) (.next ⟨9,6,10⟩ (.branch 13 0 (.branch 13 3 (.path 9 6 10 0 13 3) (.branch 13 4 (.path 3 4 13 12 6 9) (.path 3 4 10 0 13 12))) (.branch 13 1 (.path 9 6 10 0 1 13) (.path 1 0 10 6 12 13)))))) (.path 2 12 5 0 7 8))) (.path 5 0 1 2 12 6))) (.branch 12 0 (.branch 12 3 (.branch 12 4 (.path 2 1 11 6 12 4) (.branch 12 8 (.branch 12 5 (.path 1 2 10 4 5 12) (.branch 12 9 (.path 10 11 1 8 12 9) (.path 2 9 5 0 12 8))) (.branch 12 5 (.path 8 1 2 3 12 5) (.branch 12 9 (.path 4 8 1 0 12 9) (.next ⟨0,7,10⟩ (.branch 13 2 (.branch 13 4 (.branch 13 1 (.branch 13 5 (.branch 13 8 (.branch 13 9 (.branch 13 6 (.type 13) (.path 6 7 0 1 13 4)) (.path 9 7 0 1 13 4)) (.path 0 7 8 4 13 2)) (.path 2 13 4 5 0 7)) (.path 7 0 1 2 13 4)) (.branch 13 5 (.path 7 10 4 5 13 12) (.path 2 13 12 0 5 4))) (.branch 13 1 (.path 7 10 2 1 13 12) (.branch 13 9 (.branch 13 8 (.path 10 0 1 8 13 9) (.path 8 1 0 12 13 9)) (.path 9 2 1 0 12 13))))))))) (.path 3 2 1 0 12 6)) (.path 2 1 0 7 6 12)))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert527 : Prohibits 527 :=
  certified 527 tree527 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree531 : Cert := (.first 1 ⟨10,0,1⟩ (.branch 12 2 (.branch 12 5 (.branch 12 4 (.type 12) (.branch 12 8 (.branch 12 3 (.path 1 0 10 4 3 12) (.branch 12 7 (.branch 12 9 (.branch 12 11 (.next ⟨4,10,8⟩ (.branch 13 0 (.branch 13 3 (.branch 13 6 (.branch 13 2 (.type 13) (.branch 13 9 (.branch 13 1 (.type 13) (.branch 13 5 (.path 8 1 2 3 13 5) (.branch 13 11 (.branch 13 7 (.path 10 2 1 8 7 13) (.path 4 8 7 0 13 11)) (.path 11 10 0 13 9 8)))) (.path 0 13 3 2 9 8))) (.path 0 13 3 4 8 6)) (.path 0 13 12 8 4 3)) (.path 0 10 4 8 12 13))) (.next ⟨4,10,8⟩ (.branch 13 0 (.branch 13 3 (.branch 13 11 (.branch 13 6 (.branch 13 2 (.type 13) (.branch 13 9 (.branch 13 1 (.type 13) (.branch 13 5 (.path 8 1 2 3 13 5) (.branch 13 7 (.path 10 2 1 8 7 13) (.path 4 8 7 0 13 11)))) (.path 0 13 3 2 9 8))) (.path 0 13 3 4 8 6)) (.path 11 10 0 13 12 8)) (.path 0 13 12 8 4 3)) (.path 0 10 4 8 12 13)))) (.branch 12 11 (.path 0 10 11 12 8 9) (.next ⟨4,10,8⟩ (.branch 13 3 (.branch 13 0 (.branch 13 6 (.branch 13 11 (.branch 13 2 (.type 13) (.branch 13 9 (.branch 13 1 (.type 13) (.branch 13 5 (.path 8 1 2 3 13 5) (.branch 13 7 (.path 10 2 1 8 7 13) (.path 4 8 7 0 13 11)))) (.path 0 13 3 2 9 8))) (.path 11 10 0 13 12 8)) (.path 0 13 3 4 8 6)) (.path 0 10 4 3 13 12)) (.branch 13 0 (.path 0 13 12 8 4 3) (.path 0 10 4 8 12 13)))))) (.branch 12 11 (.branch 12 9 (.path 4 10 0 7 9 12) (.path 9 7 0 1 11 12)) (.path 11 10 0 7 8 12)))) (.branch 12 3 (.path 0 1 8 4 3 12) (.branch 12 7 (.branch 12 11 (.branch 12 9 (.path 10 0 1 8 9 12) (.path 4 8 9 2 12 11)) (.path 10 11 1 8 7 12)) (.path 2 12 5 0 7 8))))) (.path 5 0 1 2 12 6)) (.type 12)))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert531 : Prohibits 531 :=
  certified 531 tree531 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree532 : Cert := (.path 0 7 3 2 9 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert532 : Prohibits 532 :=
  certified 532 tree532 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree533 : Cert := (.first 3 ⟨7,2,10⟩ (.branch 12 3 (.branch 12 5 (.branch 12 1 (.path 7 10 2 1 12 5) (.path 1 2 10 6 12 5)) (.branch 12 0 (.branch 12 9 (.path 10 7 3 12 9 5) (.branch 12 8 (.branch 12 1 (.type 12) (.branch 12 4 (.path 9 2 1 0 12 4) (.branch 12 11 (.next ⟨0,10,7⟩ (.branch 13 5 (.branch 13 2 (.branch 13 6 (.branch 13 3 (.type 13) (.path 5 13 12 3 7 10)) (.path 2 13 5 0 7 6)) (.branch 13 1 (.path 7 10 2 1 13 5) (.branch 13 9 (.path 7 0 1 2 9 13) (.path 9 2 1 0 12 13)))) (.branch 13 9 (.branch 13 4 (.branch 13 1 (.branch 13 3 (.path 3 13 9 5 0 10) (.path 3 7 0 1 13 9)) (.path 1 0 10 4 13 9)) (.path 4 10 0 12 13 9)) (.branch 13 2 (.path 7 0 5 9 2 13) (.path 2 9 5 0 12 13))))) (.path 11 10 0 12 8 9)))) (.path 0 12 3 2 9 8))) (.path 5 0 10 2 3 12))) (.branch 12 5 (.path 2 3 7 6 12 5) (.branch 12 4 (.branch 12 0 (.type 12) (.branch 12 1 (.branch 12 9 (.path 3 7 0 1 12 9) (.branch 12 8 (.path 0 10 2 9 8 12) (.branch 12 11 (.path 0 7 8 4 12 11) (.next ⟨8,10,6⟩ (.branch 13 9 (.branch 13 0 (.branch 13 11 (.branch 13 3 (.path 8 6 10 0 13 3) (.branch 13 7 (.branch 13 4 (.branch 13 2 (.path 3 2 13 12 6 8) (.path 3 2 10 0 13 12)) (.path 0 13 9 8 4 3)) (.path 3 7 8 9 13 12))) (.path 11 10 0 13 9 8)) (.branch 13 7 (.branch 13 5 (.path 8 6 10 0 5 13) (.path 5 0 10 6 12 13)) (.path 0 7 8 9 13 12))) (.branch 13 5 (.branch 13 2 (.path 8 6 10 2 13 5) (.path 2 10 6 12 13 5)) (.branch 13 2 (.branch 13 0 (.path 5 0 13 12 6 8) (.path 0 5 9 2 13 12)) (.branch 13 0 (.path 2 9 5 0 13 12) (.path 0 5 9 6 12 13))))))))) (.path 0 1 2 3 4 12))) (.path 5 4 3 7 6 12)))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert533 : Prohibits 533 :=
  certified 533 tree533 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree535 : Cert := (.first 3 ⟨7,2,10⟩ (.branch 12 1 (.branch 12 3 (.branch 12 5 (.path 7 10 2 1 12 5) (.type 12)) (.branch 12 4 (.branch 12 5 (.path 7 3 2 1 12 5) (.branch 12 9 (.branch 12 0 (.type 12) (.branch 12 8 (.branch 12 11 (.next ⟨8,10,4⟩ (.branch 13 0 (.branch 13 3 (.branch 13 6 (.branch 13 5 (.type 13) (.branch 13 2 (.path 8 4 5 0 13 2) (.path 2 10 0 13 12 8))) (.path 0 13 3 4 8 6)) (.branch 13 2 (.path 0 13 2 3 4 8) (.path 0 13 12 4 3 2))) (.branch 13 5 (.path 10 0 5 13 12 8) (.branch 13 3 (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)) (.branch 13 2 (.path 0 5 4 3 2 13) (.branch 13 1 (.path 3 4 5 0 1 13) (.branch 13 6 (.path 5 0 1 8 6 13) (.path 5 0 10 6 12 13)))))))) (.path 11 5 0 7 8 12)) (.branch 12 11 (.path 0 7 8 4 12 11) (.next ⟨8,9,2⟩ (.branch 13 3 (.branch 13 0 (.path 0 13 3 2 9 8) (.branch 13 5 (.branch 13 1 (.branch 13 10 (.path 0 10 13 12 9 8) (.path 0 10 2 3 13 12)) (.path 3 13 5 0 1 8)) (.path 0 5 9 2 3 13))) (.branch 13 0 (.path 0 13 12 9 2 3) (.branch 13 1 (.branch 13 5 (.branch 13 7 (.branch 13 6 (.type 13) (.path 0 5 13 12 6 8)) (.path 2 3 7 0 5 13)) (.branch 13 4 (.branch 13 11 (.path 8 9 2 3 11 13) (.path 11 3 2 9 12 13)) (.path 3 4 5 0 1 13))) (.branch 13 5 (.path 3 2 1 0 5 13) (.branch 13 11 (.path 8 9 2 3 11 13) (.path 11 3 2 9 12 13)))))))))) (.path 7 9 2 1 12 4))) (.path 4 3 2 1 12 6))) (.branch 12 0 (.branch 12 3 (.branch 12 5 (.path 1 2 10 6 12 5) (.branch 12 9 (.branch 12 4 (.type 12) (.branch 12 11 (.branch 12 8 (.next ⟨0,10,7⟩ (.branch 13 1 (.branch 13 5 (.branch 13 2 (.branch 13 4 (.branch 13 6 (.type 13) (.path 6 7 0 1 13 4)) (.path 1 13 5 4 10 7)) (.path 7 10 2 1 13 5)) (.branch 13 4 (.branch 13 6 (.branch 13 2 (.path 2 13 4 5 0 7) (.path 7 10 2 1 13 12)) (.path 6 7 0 1 13 4)) (.branch 13 3 (.branch 13 9 (.path 4 10 0 1 13 9) (.path 9 5 0 1 13 3)) (.path 3 4 5 0 1 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 6 (.branch 13 4 (.path 7 0 1 2 13 4) (.path 7 10 4 5 13 12)) (.path 6 7 0 1 2 13)) (.branch 13 4 (.path 7 0 1 2 13 4) (.path 4 5 0 1 2 13))) (.branch 13 5 (.branch 13 3 (.branch 13 8 (.path 3 13 8 1 0 10) (.path 3 13 5 0 1 8)) (.path 3 2 1 0 5 13)) (.branch 13 4 (.path 2 1 0 5 4 13) (.branch 13 3 (.path 5 0 1 2 3 13) (.branch 13 6 (.path 2 1 0 7 6 13) (.path 1 2 10 6 12 13)))))))) (.path 4 8 7 0 12 11)) (.path 1 11 10 7 9 12))) (.branch 12 4 (.path 9 2 1 0 12 4) (.branch 12 8 (.branch 12 11 (.path 2 9 7 0 12 11) (.path 11 10 0 12 8 9)) (.path 9 8 1 0 12 3))))) (.path 3 2 1 0 12 6)) (.path 2 1 0 7 6 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert535 : Prohibits 535 :=
  certified 535 tree535 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree540 : Cert := (.path 0 7 3 2 9 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert540 : Prohibits 540 :=
  certified 540 tree540 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree541 : Cert := (.first 3 ⟨7,2,10⟩ (.branch 12 3 (.branch 12 0 (.branch 12 5 (.type 12) (.branch 12 9 (.path 10 7 3 12 9 5) (.branch 12 8 (.branch 12 1 (.type 12) (.branch 12 4 (.path 9 2 1 0 12 4) (.branch 12 11 (.next ⟨0,10,7⟩ (.branch 13 2 (.branch 13 5 (.branch 13 6 (.branch 13 3 (.type 13) (.path 5 13 12 3 7 10)) (.path 2 13 5 0 7 6)) (.branch 13 4 (.path 2 13 4 5 0 7) (.path 2 13 12 0 5 4))) (.branch 13 9 (.path 2 9 13 12 0 7) (.path 9 2 10 0 12 13)))) (.path 11 10 0 12 8 9)))) (.path 0 12 3 2 9 8)))) (.branch 12 1 (.branch 12 5 (.path 7 10 2 1 12 5) (.path 5 0 10 2 3 12)) (.path 0 1 2 3 12 6))) (.branch 12 0 (.type 12) (.branch 12 1 (.branch 12 5 (.path 2 3 7 0 5 12) (.branch 12 4 (.branch 12 9 (.path 3 7 0 1 12 9) (.branch 12 8 (.path 0 10 2 9 8 12) (.branch 12 11 (.path 8 9 2 3 11 12) (.next ⟨8,10,6⟩ (.branch 13 9 (.branch 13 0 (.branch 13 3 (.path 8 6 10 0 13 3) (.branch 13 11 (.branch 13 4 (.branch 13 7 (.branch 13 2 (.path 3 2 13 12 6 8) (.path 3 2 10 0 13 12)) (.path 3 7 8 9 13 12)) (.path 0 13 9 8 4 3)) (.path 0 13 9 6 11 3))) (.branch 13 3 (.path 0 10 6 9 13 3) (.branch 13 7 (.branch 13 5 (.path 8 6 10 0 5 13) (.path 5 0 10 6 12 13)) (.path 0 7 8 9 13 12)))) (.branch 13 2 (.branch 13 5 (.path 8 6 10 2 13 5) (.branch 13 0 (.path 5 0 13 12 6 8) (.path 0 5 9 2 13 12))) (.branch 13 5 (.path 2 10 6 12 13 5) (.branch 13 3 (.path 5 9 2 3 13 12) (.path 3 2 9 6 12 13))))))))) (.path 3 4 5 0 1 12))) (.path 2 1 0 7 6 12)))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert541 : Prohibits 541 :=
  certified 541 tree541 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree543 : Cert := (.first 1 ⟨8,0,10⟩ (.branch 12 1 (.branch 12 4 (.branch 12 5 (.type 12) (.branch 12 3 (.path 3 12 6 10 0 5) (.branch 12 2 (.type 12) (.branch 12 9 (.branch 12 11 (.path 0 10 11 12 9 8) (.next ⟨8,10,6⟩ (.branch 13 0 (.branch 13 3 (.path 8 6 10 0 13 3) (.branch 13 2 (.path 3 2 13 12 6 8) (.path 3 2 10 0 13 12))) (.branch 13 5 (.path 8 6 10 0 5 13) (.path 5 0 10 6 12 13))))) (.branch 12 7 (.branch 12 11 (.path 8 9 2 3 11 12) (.next ⟨8,10,6⟩ (.branch 13 2 (.branch 13 5 (.path 8 6 10 2 13 5) (.branch 13 0 (.path 5 0 13 12 6 8) (.path 5 0 10 2 13 12))) (.branch 13 9 (.branch 13 3 (.path 8 6 10 2 3 13) (.path 3 2 10 6 12 13)) (.branch 13 3 (.path 8 6 10 2 3 13) (.path 3 2 9 6 12 13)))))) (.path 9 7 0 1 12 4)))))) (.branch 12 5 (.branch 12 3 (.branch 12 9 (.path 4 10 0 1 12 9) (.branch 12 2 (.type 12) (.branch 12 7 (.branch 12 11 (.path 8 9 2 10 11 12) (.next ⟨7,0,10⟩ (.branch 13 2 (.branch 13 4 (.branch 13 1 (.branch 13 5 (.branch 13 6 (.type 13) (.path 6 7 0 1 13 4)) (.path 2 13 4 5 0 7)) (.path 7 0 1 2 13 4)) (.branch 13 5 (.branch 13 8 (.path 0 10 4 8 13 12) (.path 2 13 5 0 7 8)) (.branch 13 8 (.path 0 5 4 8 13 2) (.path 2 13 12 5 4 8)))) (.branch 13 1 (.branch 13 5 (.path 7 10 2 1 13 5) (.path 2 10 0 5 12 13)) (.branch 13 3 (.branch 13 5 (.branch 13 8 (.path 3 13 8 1 0 10) (.path 3 13 5 0 1 8)) (.path 5 0 1 2 3 13)) (.path 0 10 2 3 12 13)))))) (.path 7 10 2 1 12 5)))) (.path 3 4 10 0 1 12)) (.path 4 5 0 1 12 6))) (.branch 12 2 (.branch 12 5 (.branch 12 3 (.path 3 12 5 0 1 8) (.branch 12 4 (.type 12) (.branch 12 7 (.branch 12 9 (.path 10 0 1 8 9 12) (.branch 12 11 (.path 4 8 9 2 12 11) (.next ⟨9,10,6⟩ (.branch 13 4 (.branch 13 1 (.path 1 13 4 10 6 9) (.branch 13 0 (.path 1 0 13 12 6 9) (.path 1 0 10 4 13 12))) (.branch 13 8 (.branch 13 3 (.path 9 6 10 4 3 13) (.path 3 4 10 6 12 13)) (.branch 13 3 (.path 9 6 10 4 3 13) (.path 3 4 8 6 12 13))))))) (.path 2 12 5 0 7 8)))) (.path 5 0 1 2 12 6)) (.type 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert543 : Prohibits 543 :=
  certified 543 tree543 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree548 : Cert := (.first 3 ⟨7,2,10⟩ (.branch 12 3 (.branch 12 5 (.branch 12 1 (.path 7 10 2 1 12 5) (.path 1 2 10 6 12 5)) (.branch 12 0 (.branch 12 9 (.path 10 7 3 12 9 5) (.branch 12 1 (.type 12) (.branch 12 4 (.path 9 2 1 0 12 4) (.branch 12 8 (.path 2 9 5 0 12 8) (.path 1 8 10 7 3 12))))) (.path 5 0 10 2 3 12))) (.branch 12 1 (.branch 12 5 (.path 7 3 2 1 12 5) (.branch 12 4 (.branch 12 9 (.branch 12 0 (.type 12) (.path 3 7 0 1 12 9)) (.branch 12 0 (.path 0 12 4 3 2 9) (.branch 12 8 (.path 9 5 0 10 8 12) (.path 3 7 10 8 1 12)))) (.path 5 4 3 2 1 12))) (.path 1 2 3 7 6 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert548 : Prohibits 548 :=
  certified 548 tree548 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree549 : Cert := (.path 2 9 5 0 7 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert549 : Prohibits 549 :=
  certified 549 tree549 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree550 : Cert := (.path 1 8 4 3 7 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert550 : Prohibits 550 :=
  certified 550 tree550 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree551 : Cert := (.first 0 ⟨7,10,4⟩ (.branch 12 5 (.branch 12 3 (.branch 12 1 (.path 1 12 5 4 10 7) (.type 12)) (.branch 12 1 (.path 1 12 5 4 3 7) (.branch 12 2 (.branch 12 8 (.branch 12 0 (.type 12) (.branch 12 9 (.branch 12 11 (.next ⟨9,2,10⟩ (.branch 13 1 (.branch 13 4 (.branch 13 6 (.branch 13 5 (.type 13) (.branch 13 0 (.type 13) (.path 10 0 1 13 12 9))) (.path 6 9 2 1 13 4)) (.branch 13 3 (.path 10 4 3 13 12 9) (.branch 13 5 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 5 4 3 2 1 13)))) (.branch 13 0 (.branch 13 3 (.branch 13 6 (.branch 13 5 (.path 1 2 10 6 13 5) (.branch 13 4 (.path 9 2 1 0 13 4) (.path 4 10 0 13 12 9))) (.path 6 9 2 1 0 13)) (.branch 13 4 (.path 9 2 1 0 13 4) (.path 4 3 2 1 0 13))) (.branch 13 5 (.branch 13 3 (.branch 13 6 (.path 0 1 2 3 13 6) (.path 1 0 10 6 12 13)) (.path 3 2 1 0 5 13)) (.branch 13 4 (.path 2 1 0 5 4 13) (.branch 13 3 (.path 5 0 1 2 3 13) (.branch 13 6 (.path 0 1 2 9 6 13) (.path 1 0 10 6 12 13)))))))) (.path 11 1 0 7 9 12)) (.branch 12 11 (.path 9 7 0 1 11 12) (.next ⟨8,11,10⟩ (.branch 13 1 (.branch 13 3 (.branch 13 9 (.path 8 10 11 3 13 9) (.branch 13 6 (.branch 13 5 (.path 10 8 1 13 5 9) (.type 13)) (.path 9 6 8 1 13 3))) (.path 3 11 10 8 12 13)) (.branch 13 0 (.branch 13 3 (.branch 13 6 (.branch 13 5 (.type 13) (.branch 13 4 (.path 1 11 10 4 13 12) (.branch 13 9 (.path 4 8 1 0 13 9) (.branch 13 2 (.path 8 4 5 0 13 2) (.branch 13 7 (.path 11 1 2 9 7 13) (.path 10 7 3 13 12 5)))))) (.path 6 8 1 0 13 3)) (.path 3 11 1 0 13 12)) (.branch 13 3 (.path 0 1 8 12 13 3) (.path 3 11 1 8 12 13)))))))) (.path 7 8 1 2 12 5)) (.path 1 2 3 4 5 12)))) (.branch 12 0 (.branch 12 3 (.branch 12 1 (.path 1 12 6 10 4 5) (.branch 12 8 (.branch 12 2 (.type 12) (.branch 12 9 (.branch 12 11 (.next ⟨0,7,10⟩ (.branch 13 1 (.branch 13 5 (.branch 13 4 (.branch 13 2 (.branch 13 6 (.type 13) (.path 6 7 0 1 13 4)) (.path 7 10 2 1 13 5)) (.path 1 13 5 4 10 7)) (.branch 13 4 (.branch 13 9 (.branch 13 6 (.branch 13 3 (.path 3 13 6 10 0 5) (.path 1 13 12 3 7 10)) (.path 6 7 0 1 13 4)) (.path 9 7 0 1 13 4)) (.branch 13 9 (.path 4 10 0 1 13 9) (.path 1 13 12 9 5 4)))) (.branch 13 5 (.branch 13 2 (.branch 13 6 (.branch 13 4 (.path 7 0 1 2 13 4) (.path 7 10 4 5 13 12)) (.path 6 7 0 1 2 13)) (.branch 13 3 (.branch 13 6 (.path 0 1 2 3 13 6) (.path 3 13 5 0 10 6)) (.path 3 2 1 0 5 13))) (.branch 13 4 (.branch 13 2 (.path 7 0 1 2 13 4) (.path 2 1 0 5 4 13)) (.branch 13 2 (.path 4 5 0 1 2 13) (.branch 13 9 (.branch 13 3 (.path 5 0 1 2 3 13) (.branch 13 6 (.path 2 1 0 7 6 13) (.path 1 0 10 6 9 13))) (.path 4 10 2 9 12 13))))))) (.path 1 11 10 7 9 12)) (.path 2 9 5 0 12 8))) (.branch 12 2 (.path 8 4 5 0 12 2) (.branch 12 9 (.path 4 8 1 0 12 9) (.branch 12 11 (.path 2 9 7 0 12 11) (.next ⟨0,7,10⟩ (.branch 13 5 (.branch 13 1 (.branch 13 9 (.branch 13 4 (.branch 13 3 (.branch 13 6 (.type 13) (.path 6 10 0 1 13 3)) (.path 1 13 12 3 7 10)) (.path 4 10 0 1 13 9)) (.path 1 13 5 9 7 10)) (.branch 13 2 (.branch 13 8 (.branch 13 4 (.path 7 0 1 2 13 4) (.path 7 10 4 5 13 12)) (.path 2 13 5 0 7 8)) (.branch 13 9 (.branch 13 3 (.branch 13 4 (.path 0 1 2 9 13 4) (.path 1 0 10 4 3 13)) (.path 3 2 1 0 5 13)) (.path 9 2 1 0 12 13)))) (.branch 13 9 (.branch 13 4 (.branch 13 1 (.branch 13 11 (.branch 13 6 (.branch 13 2 (.path 2 13 4 5 0 7) (.path 7 10 2 1 13 12)) (.path 6 7 0 1 13 4)) (.path 9 13 12 0 10 11)) (.path 1 0 7 9 13 4)) (.path 4 10 0 12 13 9)) (.branch 13 2 (.branch 13 4 (.path 2 13 4 5 0 7) (.path 2 13 12 0 5 4)) (.path 2 9 5 0 12 13)))))))))) (.path 3 4 5 0 12 6)) (.path 4 5 0 7 6 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert551 : Prohibits 551 :=
  certified 551 tree551 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree552 : Cert := (.first 1 ⟨5,0,10⟩ (.branch 12 4 (.branch 12 1 (.branch 12 3 (.path 3 12 6 10 0 5) (.branch 12 2 (.type 12) (.branch 12 9 (.branch 12 7 (.branch 12 8 (.branch 12 11 (.first 2 ⟨0,7,1⟩ (.branch 13 5 (.branch 13 2 (.branch 13 3 (.type 13) (.branch 13 4 (.path 7 0 1 2 13 4) (.branch 13 12 (.branch 13 8 (.path 3 7 0 1 8 13) (.branch 13 9 (.branch 13 10 (.path 3 7 0 10 13 9) (.branch 13 11 (.path 4 8 1 11 13 9) (.next ⟨10,11,12⟩ (.branch 14 0 (.branch 14 3 (.branch 14 9 (.branch 14 8 (.branch 14 4 (.branch 14 1 (.branch 14 6 (.type 14) (.path 12 6 10 0 14 3)) (.path 1 11 10 4 14 9)) (.branch 14 7 (.path 4 10 11 7 14 9) (.path 11 7 0 14 8 4))) (.path 12 8 10 0 14 3)) (.path 0 14 3 11 12 9)) (.path 3 11 10 0 14 13)) (.path 0 10 11 12 13 14))))) (.branch 13 10 (.path 1 8 10 13 5 9) (.branch 13 11 (.path 0 7 11 13 2 9) (.next ⟨10,11,12⟩ (.branch 14 0 (.branch 14 3 (.branch 14 8 (.branch 14 9 (.branch 14 4 (.branch 14 1 (.branch 14 6 (.type 14) (.path 12 6 10 0 14 3)) (.path 1 11 10 4 14 9)) (.branch 14 7 (.path 4 10 11 7 14 9) (.path 11 7 0 14 8 4))) (.path 0 14 3 11 12 9)) (.path 12 8 10 0 14 3)) (.path 3 11 10 0 14 13)) (.path 0 10 11 12 13 14))))))) (.path 2 13 5 0 7 12)))) (.path 2 1 0 5 13 6)) (.type 13))) (.path 8 12 9 2 3 11)) (.path 8 10 0 5 9 12)) (.path 3 7 0 1 12 9)) (.branch 12 7 (.path 2 9 5 0 7 12) (.branch 12 8 (.path 3 7 0 10 8 12) (.branch 12 11 (.path 0 7 11 12 4 8) (.next ⟨0,1,8⟩ (.branch 13 5 (.branch 13 2 (.branch 13 7 (.branch 13 4 (.branch 13 6 (.type 13) (.path 6 8 1 0 5 13)) (.path 4 8 1 0 7 13)) (.branch 13 6 (.branch 13 3 (.path 3 13 5 0 1 8) (.path 3 7 0 1 12 13)) (.path 6 7 0 1 2 13))) (.branch 13 3 (.path 3 13 5 0 1 8) (.path 3 2 1 0 5 13))) (.branch 13 9 (.path 8 1 0 5 9 13) (.path 9 5 0 1 12 13)))))))))) (.path 1 0 5 4 12 6)) (.type 12)))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert552 : Prohibits 552 :=
  certified 552 tree552 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree553 : Cert := (.path 2 9 5 0 7 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert553 : Prohibits 553 :=
  certified 553 tree553 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree554 : Cert := (.path 1 8 4 3 7 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert554 : Prohibits 554 :=
  certified 554 tree554 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree555 : Cert := (.first 0 ⟨7,3,11⟩ (.branch 12 4 (.branch 12 2 (.branch 12 5 (.type 12) (.path 2 12 4 5 11 7)) (.branch 12 1 (.branch 12 5 (.path 7 3 2 1 12 5) (.branch 12 9 (.branch 12 0 (.path 2 3 11 5 0 12) (.branch 12 8 (.path 8 12 9 2 3 11) (.branch 12 10 (.next ⟨8,11,6⟩ (.branch 13 5 (.branch 13 3 (.branch 13 1 (.branch 13 10 (.branch 13 2 (.path 2 13 5 11 6 8) (.path 2 3 13 12 6 8)) (.branch 13 9 (.path 8 10 11 3 13 9) (.path 9 6 8 1 13 3))) (.branch 13 9 (.path 1 8 6 9 13 3) (.path 1 8 6 9 5 13))) (.branch 13 2 (.path 8 6 11 3 2 13) (.path 2 3 11 5 13 12))) (.branch 13 0 (.path 8 6 11 5 0 13) (.path 0 5 11 6 12 13)))) (.path 8 10 0 5 9 12)))) (.path 7 9 2 1 12 4))) (.path 1 2 3 4 12 6))) (.branch 12 5 (.branch 12 2 (.branch 12 1 (.path 1 12 5 4 3 7) (.branch 12 8 (.branch 12 0 (.path 4 3 11 1 0 12) (.branch 12 9 (.path 3 11 1 8 12 9) (.branch 12 10 (.path 9 7 3 4 10 12) (.next ⟨8,11,10⟩ (.branch 13 4 (.branch 13 1 (.branch 13 9 (.path 9 13 12 8 10 11) (.branch 13 6 (.branch 13 7 (.branch 13 3 (.type 13) (.path 3 11 10 8 12 13)) (.path 9 7 11 1 13 4)) (.path 1 13 4 10 6 9))) (.path 1 11 10 4 13 12)) (.branch 13 3 (.branch 13 0 (.branch 13 6 (.branch 13 5 (.type 13) (.branch 13 1 (.path 1 13 6 10 4 5) (.branch 13 2 (.path 8 4 5 0 13 2) (.branch 13 9 (.path 4 8 1 0 13 9) (.branch 13 7 (.path 4 10 2 9 7 13) (.path 11 7 0 13 12 2)))))) (.path 0 13 3 4 8 6)) (.path 0 10 4 3 13 12)) (.path 11 3 4 8 12 13))))))) (.path 7 8 1 2 12 5))) (.path 2 3 4 5 12 6)) (.path 5 4 3 7 6 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert555 : Prohibits 555 :=
  certified 555 tree555 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree556 : Cert := (.first 3 ⟨7,2,10⟩ (.branch 12 3 (.branch 12 5 (.branch 12 1 (.path 7 10 2 1 12 5) (.path 1 2 10 6 12 5)) (.branch 12 0 (.branch 12 9 (.path 10 7 3 12 9 5) (.branch 12 1 (.type 12) (.branch 12 4 (.path 9 2 1 0 12 4) (.branch 12 8 (.path 2 9 5 0 12 8) (.path 1 8 10 7 3 12))))) (.path 5 0 10 2 3 12))) (.branch 12 1 (.branch 12 5 (.path 7 3 2 1 12 5) (.branch 12 4 (.branch 12 0 (.type 12) (.branch 12 9 (.path 3 7 0 1 12 9) (.branch 12 8 (.path 9 5 0 10 8 12) (.path 3 7 10 8 1 12)))) (.path 5 4 3 2 1 12))) (.path 1 2 3 7 6 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert556 : Prohibits 556 :=
  certified 556 tree556 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree557 : Cert := (.path 2 9 5 0 7 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert557 : Prohibits 557 :=
  certified 557 tree557 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree558 : Cert := (.path 1 8 4 3 7 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert558 : Prohibits 558 :=
  certified 558 tree558 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree559 : Cert := (.first 0 ⟨7,3,11⟩ (.branch 12 4 (.branch 12 2 (.branch 12 1 (.type 12) (.path 7 11 1 2 12 4)) (.branch 12 1 (.branch 12 5 (.path 7 3 2 1 12 5) (.branch 12 9 (.branch 12 0 (.path 2 3 11 5 0 12) (.branch 12 8 (.path 8 12 9 2 3 11) (.branch 12 10 (.next ⟨0,7,10⟩ (.branch 13 5 (.branch 13 3 (.branch 13 1 (.branch 13 6 (.branch 13 4 (.type 13) (.path 1 13 5 4 10 7)) (.path 6 10 0 1 13 3)) (.branch 13 6 (.path 1 0 10 6 13 3) (.path 3 13 5 0 10 6))) (.path 3 7 0 5 13 12)) (.branch 13 4 (.branch 13 1 (.branch 13 9 (.branch 13 3 (.path 5 0 7 3 13 12) (.branch 13 2 (.path 5 0 7 3 2 13) (.branch 13 6 (.branch 13 8 (.path 5 0 7 8 13 12) (.path 8 10 0 5 9 13)) (.path 6 7 0 1 13 4)))) (.path 9 7 0 1 13 4)) (.branch 13 2 (.path 7 0 1 2 13 4) (.path 2 1 0 5 4 13))) (.path 7 0 5 4 12 13)))) (.path 8 10 0 5 9 12)))) (.path 7 9 2 1 12 4))) (.path 1 2 3 4 12 6))) (.branch 12 5 (.branch 12 2 (.branch 12 1 (.path 1 12 5 4 3 7) (.branch 12 8 (.branch 12 0 (.path 4 3 11 1 0 12) (.branch 12 9 (.path 3 11 1 8 12 9) (.branch 12 10 (.next ⟨9,11,6⟩ (.branch 13 1 (.branch 13 3 (.branch 13 5 (.branch 13 4 (.path 9 6 11 1 13 4) (.path 4 3 13 12 6 9)) (.branch 13 4 (.path 1 13 4 5 9 6) (.path 1 13 3 4 5 9))) (.branch 13 4 (.path 9 6 11 1 13 4) (.path 4 3 11 1 13 12))) (.branch 13 0 (.path 9 6 11 1 0 13) (.path 0 1 11 6 12 13)))) (.next ⟨9,11,6⟩ (.branch 13 3 (.branch 13 0 (.path 0 13 3 11 6 9) (.branch 13 1 (.path 0 1 13 12 6 9) (.path 0 1 11 3 13 12))) (.branch 13 4 (.path 9 6 11 3 4 13) (.path 4 3 11 6 12 13))))))) (.path 7 8 1 2 12 5))) (.path 2 3 4 5 12 6)) (.path 5 4 3 7 6 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert559 : Prohibits 559 :=
  certified 559 tree559 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree566 : Cert := (.first 0 ⟨7,10,0⟩ (.branch 12 1 (.branch 12 5 (.branch 12 3 (.branch 12 9 (.branch 12 4 (.type 12) (.path 4 10 0 1 12 9)) (.path 1 12 5 9 7 10)) (.type 12)) (.branch 12 4 (.branch 12 3 (.path 3 12 6 10 0 5) (.branch 12 2 (.path 5 0 7 3 2 12) (.branch 12 9 (.branch 12 8 (.branch 12 11 (.path 0 7 3 11 12 8) (.next ⟨0,8,1⟩ (.branch 13 3 (.branch 13 5 (.path 3 13 5 0 1 8) (.path 3 13 12 1 0 5)) (.branch 13 7 (.branch 13 2 (.branch 13 5 (.branch 13 11 (.branch 13 4 (.branch 13 6 (.type 13) (.path 6 8 1 0 5 13)) (.path 4 8 1 0 7 13)) (.path 8 1 11 3 7 13)) (.path 5 0 7 13 12 8)) (.path 8 1 2 3 7 13)) (.path 3 7 0 1 12 13))))) (.path 3 7 10 8 1 12)) (.path 9 7 0 1 12 4)))) (.path 4 5 0 1 12 6))) (.branch 12 3 (.path 1 0 10 6 12 3) (.branch 12 2 (.branch 12 4 (.path 7 0 1 2 12 4) (.branch 12 5 (.branch 12 8 (.path 3 7 0 1 8 12) (.branch 12 9 (.branch 12 11 (.next ⟨9,2,10⟩ (.branch 13 1 (.branch 13 3 (.branch 13 5 (.branch 13 6 (.branch 13 0 (.type 13) (.path 10 0 1 13 12 9)) (.path 6 10 2 1 13 5)) (.branch 13 0 (.branch 13 4 (.branch 13 6 (.type 13) (.path 0 13 3 2 9 6)) (.path 4 10 0 13 12 9)) (.path 9 5 0 1 13 3))) (.branch 13 4 (.branch 13 7 (.branch 13 6 (.branch 13 0 (.path 0 13 4 3 2 9) (.path 10 0 1 13 12 9)) (.path 6 9 2 1 13 4)) (.path 7 9 2 1 13 4)) (.branch 13 5 (.branch 13 7 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 7 3 2 1 13 5)) (.path 5 4 3 2 1 13)))) (.branch 13 0 (.branch 13 3 (.branch 13 8 (.branch 13 6 (.branch 13 4 (.path 9 2 1 0 13 4) (.path 4 10 0 13 12 9)) (.path 6 9 2 1 0 13)) (.path 9 8 1 0 13 3)) (.branch 13 4 (.path 9 2 1 0 13 4) (.path 4 3 2 1 0 13))) (.branch 13 3 (.branch 13 5 (.branch 13 8 (.branch 13 6 (.path 0 1 2 3 13 6) (.path 1 0 10 6 12 13)) (.path 3 13 5 0 1 8)) (.path 5 0 1 2 3 13)) (.branch 13 7 (.branch 13 4 (.path 0 1 2 3 4 13) (.branch 13 8 (.branch 13 5 (.path 3 2 1 0 5 13) (.branch 13 6 (.path 0 1 2 9 6 13) (.path 1 0 10 6 12 13))) (.path 4 8 1 0 7 13))) (.path 7 0 1 2 12 13)))))) (.path 11 1 0 7 9 12)) (.branch 12 11 (.path 9 7 0 1 11 12) (.next ⟨9,6,10⟩ (.branch 13 1 (.branch 13 3 (.branch 13 5 (.path 1 13 5 9 6 10) (.branch 13 0 (.path 6 9 5 0 13 3) (.path 9 5 0 1 13 3))) (.branch 13 7 (.branch 13 4 (.path 1 13 4 10 6 9) (.path 1 13 12 6 10 4)) (.path 1 13 12 6 7 3))) (.branch 13 8 (.branch 13 3 (.branch 13 0 (.path 1 0 13 12 6 9) (.path 1 0 10 6 12 13)) (.branch 13 7 (.branch 13 11 (.branch 13 2 (.branch 13 0 (.path 1 0 13 12 6 9) (.path 1 0 10 6 12 13)) (.branch 13 0 (.path 6 9 2 1 0 13) (.path 1 0 10 6 12 13))) (.path 1 11 3 7 13 12)) (.path 3 7 9 8 13 12))) (.branch 13 0 (.path 1 0 13 12 6 9) (.path 0 1 8 6 12 13)))))))) (.path 4 5 0 1 2 12))) (.path 2 1 0 7 6 12)))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert566 : Prohibits 566 :=
  certified 566 tree566 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree567 : Cert := (.first 1 ⟨8,0,10⟩ (.branch 12 1 (.branch 12 5 (.branch 12 3 (.path 3 12 5 0 10 8) (.type 12)) (.branch 12 4 (.branch 12 3 (.path 3 12 6 10 0 5) (.branch 12 2 (.type 12) (.branch 12 9 (.branch 12 11 (.branch 12 7 (.next ⟨4,10,8⟩ (.branch 13 3 (.branch 13 5 (.branch 13 1 (.branch 13 6 (.branch 13 0 (.type 13) (.path 3 13 5 0 10 8)) (.path 1 13 3 4 10 6)) (.path 3 13 12 1 8 10)) (.branch 13 0 (.branch 13 6 (.branch 13 1 (.path 1 13 6 10 4 5) (.path 3 13 12 1 8 10)) (.path 0 13 3 4 8 6)) (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 6 (.branch 13 0 (.path 0 13 2 3 4 8) (.path 8 10 0 5 13 12)) (.path 6 8 4 3 2 13)) (.branch 13 0 (.path 0 13 2 3 4 8) (.path 0 5 4 3 2 13))) (.branch 13 5 (.branch 13 1 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 1 2 3 4 5 13)) (.branch 13 0 (.path 2 3 4 5 0 13) (.branch 13 1 (.path 3 4 5 0 1 13) (.branch 13 6 (.path 5 0 1 8 6 13) (.path 5 0 10 6 12 13)))))))) (.path 0 7 8 4 12 11)) (.path 3 11 10 8 9 12)) (.branch 12 7 (.branch 12 11 (.path 8 9 2 3 11 12) (.next ⟨1,10,11⟩ (.branch 13 5 (.branch 13 2 (.branch 13 3 (.branch 13 0 (.branch 13 8 (.branch 13 6 (.type 13) (.branch 13 9 (.path 9 13 12 1 11 10) (.path 9 6 11 1 0 13))) (.path 3 13 12 1 8 10)) (.path 3 13 12 1 0 10)) (.branch 13 0 (.path 3 11 10 0 13 12) (.branch 13 8 (.path 3 11 10 8 13 12) (.path 8 10 0 5 13 12)))) (.path 5 13 12 1 2 10)) (.branch 13 0 (.branch 13 3 (.branch 13 9 (.path 9 13 12 1 11 10) (.path 9 5 11 1 12 13)) (.path 3 11 5 0 13 12)) (.branch 13 3 (.path 3 13 12 1 0 5) (.branch 13 2 (.path 0 5 11 3 2 13) (.branch 13 9 (.path 9 13 12 1 0 10) (.path 9 5 0 1 12 13)))))))) (.path 9 7 0 1 12 4))))) (.path 4 5 0 1 12 6))) (.branch 12 5 (.branch 12 2 (.branch 12 3 (.path 3 12 5 0 1 8) (.branch 12 4 (.type 12) (.branch 12 7 (.branch 12 9 (.branch 12 11 (.next ⟨9,10,2⟩ (.branch 13 1 (.branch 13 4 (.branch 13 6 (.branch 13 3 (.type 13) (.branch 13 0 (.path 0 13 4 3 2 9) (.path 10 0 1 13 12 9))) (.path 6 9 2 1 13 4)) (.branch 13 3 (.path 10 4 3 13 12 9) (.branch 13 5 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 5 4 3 2 1 13)))) (.branch 13 0 (.branch 13 3 (.branch 13 8 (.branch 13 6 (.branch 13 4 (.path 9 2 1 0 13 4) (.path 4 10 0 13 12 9)) (.path 6 9 2 1 0 13)) (.path 9 8 1 0 13 3)) (.branch 13 4 (.path 9 2 1 0 13 4) (.path 4 3 2 1 0 13))) (.branch 13 3 (.branch 13 5 (.branch 13 6 (.path 0 1 2 3 13 6) (.path 1 0 10 6 12 13)) (.path 5 0 1 2 3 13)) (.branch 13 4 (.path 0 1 2 3 4 13) (.branch 13 5 (.path 3 2 1 0 5 13) (.branch 13 6 (.path 0 1 2 9 6 13) (.path 1 0 10 6 12 13)))))))) (.path 3 11 1 8 9 12)) (.branch 12 11 (.path 4 8 9 2 12 11) (.next ⟨7,10,11⟩ (.branch 13 1 (.branch 13 3 (.branch 13 5 (.branch 13 6 (.branch 13 4 (.type 13) (.path 1 13 5 4 10 7)) (.branch 13 9 (.branch 13 4 (.path 7 6 11 1 13 4) (.path 1 13 3 4 10 6)) (.path 1 13 5 9 6 10))) (.branch 13 0 (.branch 13 9 (.branch 13 4 (.branch 13 6 (.type 13) (.path 11 6 7 0 13 4)) (.path 1 13 9 5 4 10)) (.path 1 13 3 7 9 5)) (.path 3 13 12 5 0 10))) (.branch 13 4 (.branch 13 6 (.branch 13 5 (.type 13) (.branch 13 0 (.path 3 11 10 0 13 12) (.branch 13 8 (.path 11 5 0 7 8 13) (.path 8 10 0 5 12 13)))) (.path 1 13 4 3 7 6)) (.path 1 13 12 7 3 4))) (.path 1 11 10 7 12 13))))) (.path 2 12 5 0 7 8)))) (.path 2 1 0 5 12 6)) (.path 5 0 1 8 6 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert567 : Prohibits 567 :=
  certified 567 tree567 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree570 : Cert := (.first 1 ⟨8,0,10⟩ (.branch 12 1 (.branch 12 4 (.branch 12 3 (.type 12) (.branch 12 7 (.path 10 8 1 12 7 3) (.branch 12 9 (.branch 12 2 (.type 12) (.branch 12 5 (.path 2 3 7 0 5 12) (.branch 12 11 (.path 0 7 11 12 4 8) (.path 3 11 10 8 9 12)))) (.path 9 7 0 1 12 4)))) (.branch 12 3 (.branch 12 5 (.path 3 12 5 0 10 8) (.path 4 5 0 1 12 6)) (.path 3 4 10 0 1 12))) (.branch 12 3 (.path 0 1 8 6 12 3) (.branch 12 2 (.branch 12 4 (.type 12) (.branch 12 5 (.branch 12 7 (.path 4 8 1 0 7 12) (.branch 12 9 (.path 4 10 0 7 9 12) (.branch 12 11 (.path 4 8 9 2 12 11) (.next ⟨9,10,6⟩ (.branch 13 4 (.branch 13 7 (.branch 13 1 (.path 1 13 4 10 6 9) (.branch 13 8 (.branch 13 2 (.branch 13 11 (.branch 13 0 (.path 1 0 13 12 6 9) (.path 1 0 10 4 13 12)) (.path 6 11 1 2 13 4)) (.path 1 2 9 7 13 4)) (.path 1 8 9 7 13 12))) (.branch 13 0 (.branch 13 11 (.branch 13 8 (.branch 13 2 (.branch 13 3 (.path 9 6 10 0 13 3) (.path 3 4 13 12 6 9)) (.path 2 9 7 0 13 4)) (.path 8 9 7 0 13 12)) (.path 9 7 11 10 4 13)) (.path 0 7 6 12 13 4))) (.branch 13 3 (.path 9 6 10 4 3 13) (.path 3 4 10 6 12 13))))))) (.path 4 5 0 1 2 12))) (.path 3 2 1 8 6 12)))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert570 : Prohibits 570 :=
  certified 570 tree570 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree571 : Cert := (.first 0 ⟨7,10,11⟩ (.branch 12 4 (.branch 12 2 (.branch 12 0 (.branch 12 5 (.type 12) (.path 2 12 4 5 11 7)) (.type 12)) (.branch 12 1 (.branch 12 3 (.type 12) (.branch 12 5 (.path 7 3 2 1 12 5) (.branch 12 9 (.branch 12 0 (.path 2 3 11 5 0 12) (.branch 12 8 (.next ⟨8,10,11⟩ (.branch 13 3 (.branch 13 0 (.branch 13 5 (.branch 13 2 (.branch 13 6 (.type 13) (.path 0 13 3 11 6 8)) (.path 8 10 2 3 13 5)) (.path 11 5 0 13 12 8)) (.path 0 10 8 12 13 3)) (.path 3 11 10 8 12 13))) (.path 3 11 10 8 9 12))) (.path 7 9 2 1 12 4)))) (.path 2 1 11 6 12 4))) (.branch 12 3 (.branch 12 5 (.branch 12 1 (.branch 12 0 (.type 12) (.branch 12 9 (.path 4 10 0 1 12 9) (.branch 12 8 (.branch 12 2 (.type 12) (.next ⟨8,4,10⟩ (.branch 13 2 (.branch 13 0 (.branch 13 3 (.branch 13 5 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.path 8 4 5 0 13 2)) (.path 0 13 2 3 4 8)) (.branch 13 5 (.branch 13 3 (.path 3 13 5 0 10 8) (.path 0 10 4 3 12 13)) (.branch 13 6 (.path 0 5 4 8 6 13) (.branch 13 7 (.path 2 13 7 0 5 4) (.path 2 13 12 5 0 7))))) (.branch 13 3 (.branch 13 5 (.path 8 10 2 3 13 5) (.path 2 10 4 5 12 13)) (.branch 13 0 (.branch 13 9 (.path 0 13 9 2 3 4) (.path 0 13 12 3 2 9)) (.path 0 10 2 3 12 13)))))) (.path 3 12 5 0 10 8)))) (.type 12)) (.branch 12 0 (.branch 12 1 (.path 1 12 6 10 4 5) (.branch 12 2 (.path 4 5 11 1 2 12) (.branch 12 9 (.path 4 10 11 7 9 12) (.branch 12 8 (.next ⟨0,10,11⟩ (.branch 13 5 (.branch 13 2 (.branch 13 4 (.branch 13 7 (.branch 13 6 (.type 13) (.branch 13 1 (.branch 13 9 (.path 9 13 12 0 10 11) (.path 9 6 10 0 1 13)) (.path 4 13 12 0 1 11))) (.path 2 13 12 0 7 11)) (.branch 13 3 (.branch 13 1 (.path 4 10 11 1 13 12) (.path 1 0 10 4 3 13)) (.branch 13 7 (.path 4 10 11 7 13 12) (.path 2 13 12 0 7 11)))) (.path 2 10 11 5 13 12)) (.branch 13 4 (.branch 13 1 (.branch 13 9 (.path 9 13 12 0 10 11) (.path 9 5 11 1 13 12)) (.path 4 13 12 0 1 11)) (.branch 13 9 (.path 4 10 0 12 13 9) (.branch 13 2 (.path 2 13 12 0 5 4) (.path 2 9 5 0 12 13)))))) (.path 9 8 1 0 12 3))))) (.path 0 5 4 3 12 6))) (.branch 12 5 (.branch 12 2 (.branch 12 1 (.path 1 12 5 4 3 7) (.branch 12 0 (.path 4 3 11 1 0 12) (.branch 12 8 (.branch 12 9 (.path 4 10 0 7 9 12) (.next ⟨8,10,11⟩ (.branch 13 3 (.branch 13 0 (.branch 13 4 (.branch 13 6 (.type 13) (.path 0 13 3 11 6 8)) (.branch 13 5 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.branch 13 9 (.branch 13 6 (.branch 13 2 (.path 8 4 5 0 13 2) (.branch 13 1 (.path 5 4 10 2 1 13) (.branch 13 7 (.path 4 10 2 12 13 7) (.path 11 7 0 13 12 2)))) (.path 0 13 3 4 8 6)) (.path 0 13 3 4 8 9)))) (.path 0 10 8 12 13 3)) (.path 3 11 10 8 12 13)))) (.path 2 12 5 0 7 8)))) (.path 2 3 4 5 12 6)) (.path 5 4 3 7 6 12)))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert571 : Prohibits 571 :=
  certified 571 tree571 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree572 : Cert := (.path 0 7 3 2 9 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert572 : Prohibits 572 :=
  certified 572 tree572 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree573 : Cert := (.first 0 ⟨7,8,4⟩ (.branch 12 3 (.branch 12 5 (.branch 12 2 (.path 2 12 5 4 8 7) (.branch 12 1 (.branch 12 10 (.branch 12 0 (.type 12) (.branch 12 9 (.branch 12 11 (.path 0 7 11 12 9 2) (.next ⟨0,7,5⟩ (.branch 13 4 (.branch 13 6 (.branch 13 2 (.path 2 13 4 5 0 7) (.branch 13 1 (.branch 13 3 (.type 13) (.branch 13 9 (.path 3 7 0 1 13 9) (.branch 13 8 (.branch 13 11 (.path 0 7 11 13 12 9) (.path 11 3 2 9 8 13)) (.path 0 7 8 4 13 12)))) (.path 2 1 0 5 4 13))) (.path 6 7 0 5 4 13)) (.branch 13 3 (.branch 13 6 (.path 0 5 4 3 13 6) (.branch 13 9 (.branch 13 1 (.branch 13 10 (.branch 13 8 (.branch 13 2 (.path 0 5 4 8 13 2) (.branch 13 11 (.path 0 7 11 13 9 2) (.path 0 5 11 3 13 8))) (.path 8 7 0 5 12 13)) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)) (.path 9 5 0 7 3 13))) (.branch 13 2 (.path 0 5 4 3 2 13) (.branch 13 6 (.path 4 5 0 7 6 13) (.branch 13 9 (.path 0 7 3 2 9 13) (.branch 13 1 (.path 3 4 5 0 1 13) (.branch 13 8 (.branch 13 11 (.path 0 7 11 13 12 9) (.path 0 5 11 6 8 13)) (.path 8 7 0 5 12 13)))))))))) (.branch 12 11 (.path 2 9 8 7 11 12) (.next ⟨11,7,3⟩ (.branch 13 2 (.branch 13 4 (.branch 13 0 (.branch 13 6 (.branch 13 8 (.branch 13 5 (.type 13) (.path 3 11 5 0 13 8)) (.path 2 13 4 8 7 11)) (.path 0 13 2 3 11 6)) (.branch 13 5 (.branch 13 6 (.type 13) (.path 2 13 5 0 7 6)) (.path 5 0 7 3 2 13))) (.branch 13 5 (.branch 13 8 (.branch 13 6 (.branch 13 1 (.path 1 13 5 4 3 7) (.branch 13 0 (.path 4 3 11 1 0 13) (.branch 13 9 (.path 7 0 1 12 13 9) (.path 9 8 13 12 3 11)))) (.path 6 7 3 2 13 5)) (.path 8 7 3 2 13 5)) (.path 2 13 12 5 11 7))) (.branch 13 9 (.branch 13 0 (.path 0 13 9 2 3 11) (.path 0 7 3 2 9 13)) (.branch 13 6 (.branch 13 4 (.branch 13 0 (.path 0 13 4 3 2 9) (.branch 13 1 (.branch 13 5 (.path 2 3 7 0 5 13) (.branch 13 8 (.path 11 3 2 9 8 13) (.path 0 7 8 4 13 12))) (.path 0 1 2 3 4 13))) (.path 4 3 2 9 6 13)) (.branch 13 4 (.path 6 9 2 3 4 13) (.branch 13 5 (.path 7 3 2 9 5 13) (.branch 13 0 (.path 2 3 4 5 0 13) (.branch 13 8 (.path 0 5 11 6 8 13) (.path 8 7 0 5 12 13)))))))))))) (.path 7 10 2 1 12 5)) (.path 8 1 2 3 12 5))) (.branch 12 0 (.branch 12 2 (.path 8 4 5 0 12 2) (.branch 12 9 (.branch 12 1 (.type 12) (.branch 12 10 (.branch 12 11 (.next ⟨8,4,10⟩ (.branch 13 5 (.branch 13 1 (.branch 13 3 (.branch 13 6 (.branch 13 0 (.type 13) (.path 3 13 5 0 10 8)) (.path 1 13 3 4 10 6)) (.branch 13 6 (.path 1 13 6 10 4 3) (.path 1 13 5 4 10 6))) (.path 1 8 4 5 13 12)) (.branch 13 3 (.branch 13 0 (.branch 13 9 (.branch 13 6 (.branch 13 1 (.path 1 13 6 10 4 5) (.branch 13 2 (.path 8 4 5 0 13 2) (.branch 13 7 (.path 2 1 8 7 13 12) (.path 10 7 3 13 9 5)))) (.path 0 13 3 4 8 6)) (.path 0 13 3 4 8 9)) (.path 8 4 5 0 12 13)) (.branch 13 2 (.branch 13 0 (.path 0 13 2 3 4 8) (.path 0 5 4 3 2 13)) (.branch 13 1 (.path 5 4 3 2 1 13) (.path 8 1 2 3 12 13)))))) (.path 11 7 0 12 9 2)) (.path 10 7 3 12 9 5))) (.path 0 12 3 2 9 8))) (.path 0 5 4 3 12 6))) (.branch 12 2 (.branch 12 5 (.path 8 7 3 2 12 5) (.path 5 4 3 2 12 6)) (.path 2 3 4 8 6 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert573 : Prohibits 573 :=
  certified 573 tree573 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree574 : Cert := (.first 0 ⟨7,10,11⟩ (.branch 12 3 (.branch 12 1 (.branch 12 5 (.branch 12 4 (.type 12) (.path 1 12 5 4 10 7)) (.type 12)) (.branch 12 0 (.branch 12 4 (.type 12) (.branch 12 8 (.path 11 7 0 12 8 4) (.path 1 8 10 7 3 12))) (.path 1 0 10 6 12 3))) (.branch 12 4 (.branch 12 1 (.branch 12 2 (.type 12) (.branch 12 5 (.path 7 3 2 1 12 5) (.branch 12 9 (.branch 12 0 (.path 2 3 11 5 0 12) (.branch 12 8 (.next ⟨0,8,1⟩ (.branch 13 3 (.branch 13 5 (.path 3 13 5 0 1 8) (.path 3 13 12 1 0 5)) (.branch 13 2 (.branch 13 5 (.branch 13 7 (.branch 13 4 (.branch 13 6 (.type 13) (.path 6 8 1 0 5 13)) (.path 4 8 1 0 7 13)) (.path 3 7 0 1 12 13)) (.branch 13 4 (.branch 13 7 (.path 5 0 7 13 12 8) (.path 7 0 1 2 13 4)) (.path 4 5 0 1 2 13))) (.branch 13 5 (.path 3 2 1 0 5 13) (.branch 13 4 (.path 0 1 2 3 4 13) (.branch 13 6 (.path 5 0 1 8 6 13) (.branch 13 7 (.path 4 8 1 0 7 13) (.path 3 7 0 1 12 13)))))))) (.path 3 7 10 8 1 12))) (.path 7 9 2 1 12 4)))) (.branch 12 2 (.path 7 11 1 2 12 4) (.path 1 2 3 4 12 6))) (.branch 12 5 (.branch 12 1 (.path 1 12 5 4 3 7) (.branch 12 2 (.branch 12 0 (.path 4 3 11 1 0 12) (.branch 12 8 (.path 3 7 0 1 8 12) (.branch 12 9 (.path 3 11 1 8 9 12) (.next ⟨9,6,10⟩ (.branch 13 8 (.branch 13 3 (.branch 13 0 (.path 9 6 10 0 13 3) (.path 0 10 6 12 13 3)) (.branch 13 7 (.branch 13 4 (.path 3 4 13 12 6 9) (.path 3 4 10 6 12 13)) (.path 3 7 9 8 13 12))) (.branch 13 1 (.branch 13 4 (.path 1 13 4 10 6 9) (.path 1 13 12 6 10 4)) (.branch 13 0 (.path 1 0 13 12 6 9) (.path 0 1 8 6 12 13)))))))) (.path 1 2 3 4 5 12))) (.path 5 4 3 7 6 12)))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert574 : Prohibits 574 :=
  certified 574 tree574 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree575 : Cert := (.first 1 ⟨8,0,10⟩ (.branch 12 1 (.branch 12 5 (.branch 12 3 (.path 3 12 5 0 10 8) (.type 12)) (.branch 12 4 (.branch 12 3 (.path 3 12 6 10 0 5) (.branch 12 2 (.type 12) (.branch 12 9 (.branch 12 11 (.branch 12 7 (.next ⟨4,10,8⟩ (.branch 13 3 (.branch 13 0 (.branch 13 5 (.branch 13 2 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.path 8 10 2 3 13 5)) (.branch 13 6 (.branch 13 2 (.path 8 4 5 0 13 2) (.path 8 10 2 3 13 12)) (.path 0 13 3 4 8 6))) (.branch 13 5 (.path 3 13 5 0 10 8) (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 6 (.branch 13 0 (.path 0 13 2 3 4 8) (.path 8 10 0 5 13 12)) (.path 6 8 4 3 2 13)) (.branch 13 0 (.path 0 13 2 3 4 8) (.path 0 5 4 3 2 13))) (.branch 13 5 (.branch 13 1 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 1 2 3 4 5 13)) (.branch 13 0 (.path 2 3 4 5 0 13) (.branch 13 6 (.path 0 5 4 8 6 13) (.path 5 0 10 6 12 13))))))) (.next ⟨4,10,8⟩ (.branch 13 3 (.branch 13 0 (.branch 13 5 (.branch 13 2 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.path 8 10 2 3 13 5)) (.branch 13 6 (.branch 13 2 (.path 8 4 5 0 13 2) (.path 8 10 2 3 13 12)) (.path 0 13 3 4 8 6))) (.branch 13 5 (.path 3 13 5 0 10 8) (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 7 (.branch 13 6 (.branch 13 0 (.path 0 13 2 3 4 8) (.path 8 10 0 5 13 12)) (.path 6 8 4 3 2 13)) (.path 8 7 3 2 13 5)) (.branch 13 0 (.path 0 13 2 3 4 8) (.path 0 5 4 3 2 13))) (.branch 13 0 (.path 0 13 12 4 3 2) (.branch 13 5 (.path 3 2 10 0 5 13) (.branch 13 1 (.path 3 4 5 0 1 13) (.branch 13 6 (.path 5 0 1 8 6 13) (.path 5 0 10 6 12 13))))))))) (.path 3 11 10 8 9 12)) (.branch 12 7 (.branch 12 11 (.path 8 9 2 3 11 12) (.next ⟨1,10,11⟩ (.branch 13 3 (.branch 13 0 (.branch 13 9 (.path 9 13 12 1 11 10) (.branch 13 8 (.branch 13 2 (.branch 13 5 (.branch 13 6 (.type 13) (.path 9 6 11 1 0 13)) (.path 9 5 11 1 12 13)) (.path 9 2 10 0 13 12)) (.path 9 8 1 0 13 3))) (.path 3 13 12 1 0 10)) (.branch 13 2 (.branch 13 5 (.branch 13 0 (.path 3 11 10 0 13 12) (.branch 13 8 (.path 3 11 10 8 13 12) (.path 8 10 0 5 13 12))) (.path 5 11 3 2 13 12)) (.branch 13 5 (.path 3 2 1 12 13 5) (.branch 13 9 (.path 3 11 1 12 13 9) (.path 5 9 2 1 12 13))))))) (.path 9 7 0 1 12 4))))) (.path 4 5 0 1 12 6))) (.branch 12 5 (.branch 12 2 (.branch 12 3 (.path 3 12 5 0 1 8) (.branch 12 4 (.type 12) (.branch 12 7 (.branch 12 9 (.branch 12 11 (.next ⟨9,10,2⟩ (.branch 13 3 (.branch 13 1 (.branch 13 5 (.branch 13 6 (.branch 13 4 (.type 13) (.path 10 4 3 13 12 9)) (.path 6 10 2 1 13 5)) (.branch 13 0 (.branch 13 4 (.branch 13 6 (.type 13) (.path 0 13 3 2 9 6)) (.path 4 10 0 13 12 9)) (.path 9 5 0 1 13 3))) (.branch 13 0 (.branch 13 8 (.branch 13 6 (.branch 13 4 (.path 9 2 1 0 13 4) (.path 4 10 0 13 12 9)) (.path 6 9 2 1 0 13)) (.path 9 8 1 0 13 3)) (.branch 13 5 (.branch 13 6 (.path 0 1 2 3 13 6) (.path 1 0 10 6 12 13)) (.path 5 0 1 2 3 13)))) (.branch 13 4 (.branch 13 1 (.branch 13 6 (.branch 13 0 (.path 0 13 4 3 2 9) (.path 10 0 1 13 12 9)) (.path 6 9 2 1 13 4)) (.branch 13 0 (.path 9 2 1 0 13 4) (.path 0 1 2 3 4 13))) (.branch 13 1 (.branch 13 5 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 5 4 3 2 1 13)) (.branch 13 0 (.path 4 3 2 1 0 13) (.branch 13 6 (.path 0 1 2 9 6 13) (.path 1 0 10 6 12 13))))))) (.path 3 11 1 8 9 12)) (.branch 12 11 (.path 4 8 9 2 12 11) (.next ⟨9,10,6⟩ (.branch 13 3 (.branch 13 0 (.path 9 6 10 0 13 3) (.path 0 10 6 12 13 3)) (.branch 13 4 (.path 3 4 13 12 6 9) (.path 3 4 10 6 12 13)))))) (.path 2 12 5 0 7 8)))) (.path 2 1 0 5 12 6)) (.path 5 0 1 8 6 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert575 : Prohibits 575 :=
  certified 575 tree575 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree620 : Cert := (.first 3 ⟨7,2,10⟩ (.branch 12 3 (.branch 12 5 (.branch 12 1 (.path 7 10 2 1 12 5) (.path 1 2 10 6 12 5)) (.branch 12 0 (.branch 12 9 (.path 10 7 3 12 9 5) (.branch 12 1 (.type 12) (.branch 12 4 (.path 9 2 1 0 12 4) (.branch 12 8 (.path 2 9 5 0 12 8) (.path 1 8 10 7 3 12))))) (.path 5 0 10 2 3 12))) (.branch 12 1 (.branch 12 4 (.branch 12 5 (.path 7 3 2 1 12 5) (.branch 12 0 (.type 12) (.branch 12 9 (.path 3 7 0 1 12 9) (.branch 12 8 (.path 9 5 0 10 8 12) (.path 3 7 10 8 1 12))))) (.path 4 3 2 1 12 6)) (.path 1 2 3 7 6 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert620 : Prohibits 620 :=
  certified 620 tree620 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree621 : Cert := (.path 2 9 5 0 7 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert621 : Prohibits 621 :=
  certified 621 tree621 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree622 : Cert := (.path 1 8 4 3 7 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert622 : Prohibits 622 :=
  certified 622 tree622 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree623 : Cert := (.first 2 ⟨11,7,1⟩ (.branch 12 2 (.branch 12 0 (.branch 12 4 (.path 7 11 1 2 12 4) (.type 12)) (.branch 12 5 (.branch 12 4 (.path 7 0 1 2 12 4) (.branch 12 3 (.type 12) (.branch 12 8 (.branch 12 9 (.branch 12 10 (.next ⟨5,9,11⟩ (.branch 13 4 (.branch 13 1 (.branch 13 6 (.branch 13 2 (.type 13) (.branch 13 3 (.type 13) (.path 3 11 1 13 12 9))) (.path 1 13 4 5 9 6)) (.branch 13 0 (.path 11 1 0 13 12 9) (.branch 13 2 (.branch 13 6 (.path 5 0 1 2 13 6) (.path 0 1 11 6 12 13)) (.path 2 1 0 5 4 13)))) (.branch 13 3 (.branch 13 0 (.branch 13 6 (.branch 13 1 (.path 1 13 3 4 5 9) (.path 11 1 0 13 12 9)) (.path 6 9 5 0 13 3)) (.branch 13 1 (.path 9 5 0 1 13 3) (.path 1 0 5 4 3 13))) (.branch 13 0 (.branch 13 2 (.branch 13 6 (.path 3 4 5 0 13 6) (.path 0 13 2 3 11 6)) (.path 2 3 4 5 0 13)) (.branch 13 1 (.path 3 4 5 0 1 13) (.branch 13 2 (.path 4 5 0 1 2 13) (.branch 13 6 (.path 0 1 2 9 6 13) (.path 0 1 11 6 12 13)))))))) (.next ⟨5,9,11⟩ (.branch 13 4 (.branch 13 1 (.branch 13 0 (.branch 13 6 (.type 13) (.path 1 13 4 5 9 6)) (.branch 13 3 (.path 9 5 0 1 13 3) (.path 3 11 1 13 12 9))) (.branch 13 0 (.path 11 1 0 13 12 9) (.branch 13 2 (.branch 13 6 (.path 5 0 1 2 13 6) (.path 0 1 11 6 12 13)) (.path 2 1 0 5 4 13)))) (.branch 13 3 (.branch 13 0 (.branch 13 6 (.branch 13 1 (.path 1 13 3 4 5 9) (.path 11 1 0 13 12 9)) (.path 6 9 5 0 13 3)) (.branch 13 1 (.path 9 5 0 1 13 3) (.path 1 0 5 4 3 13))) (.branch 13 0 (.branch 13 2 (.branch 13 6 (.path 3 4 5 0 13 6) (.path 0 13 2 3 11 6)) (.path 2 3 4 5 0 13)) (.branch 13 1 (.path 3 4 5 0 1 13) (.branch 13 2 (.path 4 5 0 1 2 13) (.branch 13 6 (.path 0 1 2 9 6 13) (.path 0 1 11 6 12 13))))))))) (.next ⟨6,9,11⟩ (.branch 13 1 (.branch 13 4 (.path 9 6 11 1 13 4) (.branch 13 3 (.path 4 3 13 12 6 9) (.path 4 3 11 1 13 12))) (.branch 13 0 (.path 9 6 11 1 0 13) (.path 0 1 11 6 12 13))))) (.path 2 12 5 0 7 8)))) (.path 5 0 1 2 12 6))) (.branch 12 3 (.branch 12 0 (.branch 12 4 (.path 2 1 11 6 12 4) (.branch 12 5 (.type 12) (.branch 12 8 (.branch 12 9 (.branch 12 10 (.next ⟨3,7,11⟩ (.branch 13 4 (.branch 13 1 (.branch 13 2 (.branch 13 5 (.branch 13 6 (.type 13) (.path 1 13 4 3 7 6)) (.path 2 13 4 5 11 7)) (.branch 13 9 (.branch 13 6 (.branch 13 5 (.path 7 3 2 1 13 5) (.path 7 11 5 4 13 12)) (.path 6 7 3 2 1 13)) (.path 7 9 2 1 13 4))) (.branch 13 2 (.path 7 11 1 2 13 4) (.branch 13 0 (.branch 13 9 (.path 3 11 1 0 13 9) (.path 9 2 1 0 13 4)) (.path 0 1 2 3 4 13)))) (.branch 13 5 (.branch 13 2 (.branch 13 6 (.branch 13 1 (.path 1 13 5 4 3 7) (.path 7 11 1 2 13 12)) (.path 6 7 3 2 13 5)) (.branch 13 1 (.path 7 3 2 1 13 5) (.path 1 2 3 4 5 13))) (.branch 13 2 (.branch 13 0 (.branch 13 6 (.path 3 4 5 0 13 6) (.path 0 13 2 3 11 6)) (.path 0 5 4 3 2 13)) (.branch 13 1 (.path 5 4 3 2 1 13) (.branch 13 6 (.path 1 2 3 7 6 13) (.path 2 1 11 6 12 13))))))) (.next ⟨3,7,11⟩ (.branch 13 4 (.branch 13 1 (.branch 13 2 (.branch 13 5 (.branch 13 9 (.branch 13 6 (.type 13) (.path 1 13 4 3 7 6)) (.path 1 13 4 3 7 9)) (.path 2 13 4 5 11 7)) (.branch 13 9 (.branch 13 5 (.path 7 3 2 1 13 5) (.path 7 11 5 4 13 12)) (.path 7 9 2 1 13 4))) (.branch 13 2 (.path 7 11 1 2 13 4) (.branch 13 9 (.path 4 13 9 2 1 11) (.path 1 2 9 12 13 4)))) (.branch 13 5 (.branch 13 2 (.branch 13 1 (.path 1 13 5 4 3 7) (.path 7 11 1 2 13 12)) (.branch 13 1 (.path 7 3 2 1 13 5) (.path 1 2 3 4 5 13))) (.branch 13 2 (.branch 13 0 (.branch 13 6 (.path 3 4 5 0 13 6) (.path 0 13 2 3 11 6)) (.path 0 5 4 3 2 13)) (.branch 13 1 (.path 5 4 3 2 1 13) (.branch 13 6 (.path 1 2 3 7 6 13) (.path 2 1 11 6 12 13)))))))) (.path 2 9 5 0 12 8)) (.branch 12 9 (.path 4 8 1 0 12 9) (.branch 12 10 (.next ⟨3,7,11⟩ (.branch 13 1 (.branch 13 4 (.branch 13 9 (.branch 13 2 (.branch 13 0 (.branch 13 6 (.type 13) (.path 0 13 2 3 11 6)) (.path 2 13 12 0 7 11)) (.branch 13 5 (.path 7 3 2 1 13 5) (.path 7 11 5 4 13 12))) (.path 1 13 4 3 7 9)) (.branch 13 5 (.path 1 13 5 4 3 7) (.path 1 13 12 3 4 5))) (.branch 13 2 (.path 7 11 1 2 13 12) (.branch 13 9 (.path 11 1 2 9 13 12) (.branch 13 5 (.path 1 2 3 12 13 5) (.path 5 9 2 3 12 13)))))) (.next ⟨3,7,11⟩ (.branch 13 2 (.branch 13 4 (.branch 13 1 (.branch 13 9 (.branch 13 5 (.branch 13 0 (.branch 13 6 (.type 13) (.path 0 13 2 3 11 6)) (.path 2 13 12 0 7 11)) (.path 2 13 4 5 11 7)) (.path 1 13 4 3 7 9)) (.path 7 11 1 2 13 4)) (.branch 13 5 (.branch 13 1 (.path 1 13 5 4 3 7) (.path 7 11 1 2 13 12)) (.branch 13 9 (.branch 13 1 (.path 1 13 9 5 4 3) (.path 4 5 11 1 2 13)) (.path 4 5 9 2 13 12)))) (.branch 13 1 (.branch 13 9 (.branch 13 4 (.branch 13 5 (.path 7 3 2 1 13 5) (.path 7 11 5 4 13 12)) (.path 1 13 9 7 3 4)) (.path 7 9 2 1 13 12)) (.branch 13 9 (.path 11 1 2 9 13 12) (.branch 13 5 (.path 1 2 3 12 13 5) (.path 5 9 2 3 12 13))))))))))) (.path 0 1 2 3 12 6)) (.path 1 2 3 7 6 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert623 : Prohibits 623 :=
  certified 623 tree623 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree638 : Cert := (.first 0 ⟨7,10,11⟩ (.branch 12 0 (.branch 12 3 (.branch 12 1 (.type 12) (.branch 12 2 (.type 12) (.branch 12 4 (.path 2 1 11 6 12 4) (.branch 12 8 (.branch 12 5 (.path 1 2 10 4 5 12) (.branch 12 9 (.next ⟨0,7,10⟩ (.branch 13 1 (.branch 13 4 (.branch 13 5 (.branch 13 3 (.branch 13 6 (.type 13) (.path 6 10 0 1 13 3)) (.path 1 13 12 3 7 10)) (.branch 13 9 (.branch 13 6 (.branch 13 2 (.path 2 13 4 5 0 7) (.path 7 10 2 1 13 12)) (.path 6 7 0 1 13 4)) (.path 9 7 0 1 13 4))) (.branch 13 5 (.path 1 13 5 4 10 7) (.branch 13 3 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 3 4 5 0 1 13)))) (.branch 13 2 (.branch 13 4 (.path 7 0 1 2 13 4) (.branch 13 5 (.path 7 10 4 5 13 12) (.path 4 5 0 1 2 13))) (.branch 13 5 (.branch 13 3 (.branch 13 6 (.path 0 1 2 3 13 6) (.path 3 13 5 0 10 6)) (.path 3 2 1 0 5 13)) (.branch 13 4 (.path 2 1 0 5 4 13) (.branch 13 3 (.path 5 0 1 2 3 13) (.branch 13 6 (.path 2 1 0 7 6 13) (.path 1 2 10 6 12 13)))))))) (.next ⟨0,7,10⟩ (.branch 13 1 (.branch 13 5 (.branch 13 4 (.branch 13 9 (.branch 13 3 (.branch 13 6 (.type 13) (.path 6 10 0 1 13 3)) (.path 1 13 12 3 7 10)) (.path 9 7 0 1 13 4)) (.path 1 13 5 4 10 7)) (.branch 13 4 (.branch 13 9 (.branch 13 6 (.branch 13 2 (.path 2 13 4 5 0 7) (.path 7 10 2 1 13 12)) (.path 6 7 0 1 13 4)) (.path 9 7 0 1 13 4)) (.branch 13 3 (.branch 13 9 (.path 4 10 0 1 13 9) (.path 9 5 0 1 13 3)) (.path 3 4 5 0 1 13)))) (.branch 13 2 (.branch 13 4 (.path 7 0 1 2 13 4) (.branch 13 5 (.path 7 10 4 5 13 12) (.path 4 5 0 1 2 13))) (.branch 13 5 (.branch 13 3 (.branch 13 6 (.path 0 1 2 3 13 6) (.path 3 13 5 0 10 6)) (.path 3 2 1 0 5 13)) (.branch 13 4 (.path 2 1 0 5 4 13) (.branch 13 9 (.path 4 10 0 12 13 9) (.path 9 2 1 0 12 13))))))))) (.path 4 8 11 7 0 12))))) (.branch 12 4 (.branch 12 2 (.branch 12 1 (.type 12) (.path 7 11 1 2 12 4)) (.path 0 12 6 11 3 2)) (.path 0 12 6 11 3 4))) (.branch 12 1 (.branch 12 5 (.branch 12 3 (.branch 12 4 (.type 12) (.path 1 12 5 4 10 7)) (.type 12)) (.branch 12 4 (.branch 12 2 (.path 2 12 4 5 0 7) (.branch 12 3 (.path 5 0 10 2 3 12) (.branch 12 9 (.branch 12 8 (.next ⟨0,8,1⟩ (.branch 13 5 (.branch 13 3 (.path 3 13 5 0 1 8) (.branch 13 2 (.branch 13 7 (.branch 13 4 (.branch 13 6 (.type 13) (.path 6 8 1 0 5 13)) (.path 4 8 1 0 7 13)) (.path 3 7 0 1 12 13)) (.path 3 2 1 0 5 13))) (.branch 13 3 (.path 3 13 12 1 0 5) (.branch 13 2 (.branch 13 4 (.branch 13 7 (.path 5 0 7 13 12 8) (.path 7 0 1 2 13 4)) (.path 4 5 0 1 2 13)) (.branch 13 4 (.path 0 1 2 3 4 13) (.branch 13 6 (.path 5 0 1 8 6 13) (.branch 13 7 (.path 4 8 1 0 7 13) (.path 3 7 0 1 12 13)))))))) (.path 0 7 11 8 4 12)) (.path 9 7 0 1 12 4)))) (.path 4 5 0 1 12 6))) (.branch 12 3 (.path 1 0 10 6 12 3) (.branch 12 2 (.branch 12 4 (.path 7 0 1 2 12 4) (.branch 12 5 (.branch 12 8 (.path 3 7 0 1 8 12) (.branch 12 9 (.next ⟨9,2,10⟩ (.branch 13 1 (.branch 13 3 (.branch 13 0 (.branch 13 4 (.branch 13 6 (.type 13) (.path 0 13 3 2 9 6)) (.path 4 10 0 13 12 9)) (.path 10 0 1 13 12 9)) (.branch 13 4 (.branch 13 7 (.branch 13 0 (.path 0 13 4 3 2 9) (.path 10 0 1 13 12 9)) (.path 7 9 2 1 13 4)) (.branch 13 5 (.branch 13 7 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 7 3 2 1 13 5)) (.path 5 4 3 2 1 13)))) (.branch 13 0 (.branch 13 3 (.branch 13 8 (.branch 13 4 (.path 9 2 1 0 13 4) (.path 4 10 0 13 12 9)) (.path 9 8 1 0 13 3)) (.branch 13 4 (.path 9 2 1 0 13 4) (.path 4 3 2 1 0 13))) (.branch 13 3 (.branch 13 5 (.branch 13 8 (.branch 13 6 (.path 0 1 2 3 13 6) (.path 1 0 10 6 12 13)) (.path 3 13 5 0 1 8)) (.path 5 0 1 2 3 13)) (.branch 13 4 (.path 0 1 2 3 4 13) (.branch 13 7 (.branch 13 8 (.branch 13 5 (.path 3 2 1 0 5 13) (.branch 13 6 (.path 0 1 2 9 6 13) (.path 1 0 10 6 12 13))) (.path 4 8 1 0 7 13)) (.path 7 0 1 2 12 13))))))) (.next ⟨9,6,10⟩ (.branch 13 1 (.branch 13 4 (.path 1 13 4 10 6 9) (.path 1 13 12 6 10 4)) (.branch 13 0 (.path 1 0 13 12 6 9) (.path 1 0 10 6 12 13)))))) (.path 4 5 0 1 2 12))) (.path 2 1 0 7 6 12))))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert638 : Prohibits 638 :=
  certified 638 tree638 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree639 : Cert := (.first 1 ⟨8,0,10⟩ (.branch 12 1 (.branch 12 5 (.branch 12 3 (.path 3 12 5 0 10 8) (.type 12)) (.branch 12 4 (.branch 12 3 (.path 3 12 6 10 0 5) (.branch 12 2 (.type 12) (.branch 12 7 (.branch 12 9 (.branch 12 11 (.next ⟨4,10,8⟩ (.branch 13 3 (.branch 13 0 (.branch 13 5 (.branch 13 2 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.path 8 10 2 3 13 5)) (.branch 13 6 (.branch 13 2 (.path 8 4 5 0 13 2) (.path 8 10 2 3 13 12)) (.path 0 13 3 4 8 6))) (.branch 13 5 (.path 3 13 5 0 10 8) (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 6 (.branch 13 0 (.path 0 13 2 3 4 8) (.path 8 10 0 5 13 12)) (.path 6 8 4 3 2 13)) (.branch 13 0 (.path 0 13 2 3 4 8) (.path 0 5 4 3 2 13))) (.branch 13 5 (.branch 13 1 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 1 2 3 4 5 13)) (.branch 13 0 (.path 2 3 4 5 0 13) (.branch 13 6 (.path 0 5 4 8 6 13) (.path 5 0 10 6 12 13))))))) (.next ⟨4,10,8⟩ (.branch 13 3 (.branch 13 0 (.branch 13 5 (.branch 13 2 (.branch 13 9 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.path 0 13 2 9 8 4)) (.path 8 10 2 3 13 5)) (.branch 13 9 (.branch 13 2 (.path 8 4 5 0 13 2) (.path 8 10 2 3 13 12)) (.path 0 13 3 4 8 9))) (.branch 13 5 (.path 3 13 5 0 10 8) (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 0 (.path 0 13 2 3 4 8) (.path 8 10 0 5 13 12)) (.branch 13 0 (.path 0 13 2 3 4 8) (.path 0 5 4 3 2 13))) (.branch 13 5 (.branch 13 1 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 1 2 3 4 5 13)) (.branch 13 0 (.path 2 3 4 5 0 13) (.branch 13 6 (.path 0 5 4 8 6 13) (.path 5 0 10 6 12 13)))))))) (.branch 12 11 (.next ⟨4,10,8⟩ (.branch 13 0 (.branch 13 3 (.branch 13 9 (.branch 13 5 (.branch 13 1 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.path 3 13 12 1 8 10)) (.branch 13 6 (.branch 13 2 (.path 8 4 5 0 13 2) (.path 8 10 2 3 13 12)) (.path 0 13 3 4 8 6))) (.path 0 13 3 4 8 9)) (.branch 13 2 (.path 0 13 2 3 4 8) (.path 0 13 12 4 3 2))) (.branch 13 5 (.path 8 10 0 5 13 12) (.branch 13 3 (.branch 13 1 (.branch 13 9 (.path 4 10 0 1 13 9) (.path 9 5 0 1 13 3)) (.path 1 0 5 4 3 13)) (.branch 13 2 (.path 0 5 4 3 2 13) (.branch 13 9 (.path 0 10 2 9 13 12) (.path 9 2 3 4 12 13))))))) (.next ⟨4,10,8⟩ (.branch 13 3 (.branch 13 0 (.branch 13 9 (.branch 13 5 (.branch 13 2 (.branch 13 1 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.path 3 13 12 1 8 10)) (.path 8 10 2 3 13 5)) (.branch 13 2 (.path 8 4 5 0 13 2) (.path 8 10 2 3 13 12))) (.path 0 13 3 4 8 9)) (.branch 13 5 (.path 3 13 5 0 10 8) (.branch 13 9 (.path 0 10 4 3 13 9) (.branch 13 1 (.path 9 5 0 1 13 3) (.path 1 0 5 4 3 13))))) (.branch 13 2 (.branch 13 5 (.branch 13 0 (.path 0 13 2 3 4 8) (.path 8 10 0 5 13 12)) (.branch 13 0 (.path 0 13 2 3 4 8) (.path 0 5 4 3 2 13))) (.branch 13 5 (.branch 13 1 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 1 2 3 4 5 13)) (.branch 13 9 (.branch 13 0 (.path 2 3 4 5 0 13) (.path 0 10 2 9 13 12)) (.path 9 2 3 4 12 13)))))))) (.branch 12 9 (.branch 12 11 (.next ⟨4,10,8⟩ (.branch 13 3 (.branch 13 0 (.branch 13 5 (.branch 13 1 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.path 3 13 12 1 8 10)) (.branch 13 6 (.branch 13 2 (.path 8 4 5 0 13 2) (.path 8 10 2 3 13 12)) (.path 0 13 3 4 8 6))) (.branch 13 5 (.path 3 13 5 0 10 8) (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)))) (.branch 13 2 (.branch 13 0 (.path 0 13 2 3 4 8) (.branch 13 5 (.path 8 10 0 5 13 12) (.path 0 5 4 3 2 13))) (.branch 13 0 (.path 0 13 12 4 3 2) (.branch 13 5 (.path 3 2 10 0 5 13) (.branch 13 1 (.path 3 4 5 0 1 13) (.branch 13 6 (.path 5 0 1 8 6 13) (.path 5 0 10 6 12 13)))))))) (.next ⟨4,10,8⟩ (.branch 13 3 (.branch 13 0 (.branch 13 5 (.branch 13 2 (.branch 13 9 (.branch 13 1 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.path 3 13 12 1 8 10)) (.path 0 13 2 9 8 4)) (.path 8 10 2 3 13 5)) (.branch 13 9 (.branch 13 2 (.path 8 4 5 0 13 2) (.path 8 10 2 3 13 12)) (.path 0 13 3 4 8 9))) (.branch 13 5 (.path 3 13 5 0 10 8) (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)))) (.branch 13 2 (.branch 13 0 (.path 0 13 2 3 4 8) (.branch 13 5 (.path 8 10 0 5 13 12) (.path 0 5 4 3 2 13))) (.branch 13 0 (.path 0 13 12 4 3 2) (.branch 13 5 (.path 3 2 10 0 5 13) (.branch 13 6 (.path 0 5 4 8 6 13) (.path 5 0 10 6 12 13)))))))) (.path 9 7 0 1 12 4))))) (.path 4 5 0 1 12 6))) (.branch 12 5 (.branch 12 2 (.branch 12 3 (.path 3 12 5 0 1 8) (.branch 12 4 (.type 12) (.branch 12 7 (.branch 12 9 (.branch 12 11 (.next ⟨9,10,2⟩ (.branch 13 1 (.branch 13 4 (.branch 13 0 (.branch 13 6 (.type 13) (.path 6 9 2 1 13 4)) (.path 10 0 1 13 12 9)) (.branch 13 3 (.path 10 4 3 13 12 9) (.branch 13 5 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 5 4 3 2 1 13)))) (.branch 13 0 (.branch 13 3 (.branch 13 8 (.branch 13 6 (.branch 13 4 (.path 9 2 1 0 13 4) (.path 4 10 0 13 12 9)) (.path 6 9 2 1 0 13)) (.path 9 8 1 0 13 3)) (.branch 13 4 (.path 9 2 1 0 13 4) (.path 4 3 2 1 0 13))) (.branch 13 3 (.branch 13 5 (.branch 13 6 (.path 0 1 2 3 13 6) (.path 1 0 10 6 12 13)) (.path 5 0 1 2 3 13)) (.branch 13 4 (.path 0 1 2 3 4 13) (.branch 13 6 (.path 0 1 2 9 6 13) (.path 1 0 10 6 12 13))))))) (.next ⟨9,5,11⟩ (.branch 13 4 (.branch 13 1 (.branch 13 0 (.branch 13 3 (.branch 13 6 (.type 13) (.path 6 9 5 0 13 3)) (.path 3 11 1 13 12 9)) (.branch 13 3 (.path 9 5 0 1 13 3) (.path 3 11 1 13 12 9))) (.branch 13 0 (.path 11 1 0 13 12 9) (.branch 13 2 (.branch 13 6 (.path 5 0 1 2 13 6) (.path 0 1 11 6 12 13)) (.path 2 1 0 5 4 13)))) (.branch 13 3 (.branch 13 0 (.branch 13 1 (.path 1 13 3 4 5 9) (.path 11 1 0 13 12 9)) (.branch 13 1 (.path 9 5 0 1 13 3) (.path 1 0 5 4 3 13))) (.branch 13 0 (.branch 13 2 (.branch 13 6 (.path 3 4 5 0 13 6) (.path 0 13 2 3 11 6)) (.path 2 3 4 5 0 13)) (.branch 13 1 (.path 3 4 5 0 1 13) (.branch 13 6 (.path 1 0 5 9 6 13) (.path 0 1 11 6 12 13)))))))) (.branch 12 11 (.next ⟨9,10,6⟩ (.branch 13 0 (.branch 13 4 (.branch 13 2 (.branch 13 11 (.branch 13 1 (.path 1 13 4 10 6 9) (.path 1 0 13 12 6 9)) (.path 0 13 2 9 6 11)) (.branch 13 1 (.path 6 9 2 1 13 4) (.path 9 2 1 0 13 4))) (.branch 13 3 (.path 9 6 10 0 13 3) (.path 3 4 10 0 13 12))) (.branch 13 1 (.path 9 6 10 0 1 13) (.path 1 0 10 6 12 13)))) (.next ⟨9,10,6⟩ (.branch 13 1 (.branch 13 4 (.path 1 13 4 10 6 9) (.path 1 13 12 6 10 4)) (.branch 13 0 (.path 1 0 13 12 6 9) (.path 1 0 10 6 12 13)))))) (.path 2 12 5 0 7 8)))) (.path 2 1 0 5 12 6)) (.path 5 0 1 8 6 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert639 : Prohibits 639 :=
  certified 639 tree639 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree676 : Cert := (.first 0 ⟨7,10,0⟩ (.branch 12 3 (.branch 12 1 (.branch 12 5 (.branch 12 8 (.branch 12 4 (.type 12) (.path 1 12 5 4 10 7)) (.path 3 12 5 0 10 8)) (.path 3 12 6 10 0 5)) (.path 1 0 10 6 12 3)) (.branch 12 1 (.branch 12 5 (.type 12) (.branch 12 4 (.branch 12 2 (.path 5 0 7 3 2 12) (.branch 12 9 (.path 3 7 0 1 12 9) (.branch 12 8 (.branch 12 11 (.path 0 7 3 11 12 8) (.next ⟨0,8,1⟩ (.branch 13 5 (.branch 13 3 (.path 3 13 5 0 1 8) (.branch 13 2 (.branch 13 7 (.branch 13 11 (.branch 13 4 (.branch 13 6 (.type 13) (.path 6 8 1 0 5 13)) (.path 4 8 1 0 7 13)) (.path 8 1 11 3 7 13)) (.path 3 7 0 1 12 13)) (.path 3 2 1 0 5 13))) (.branch 13 7 (.path 5 0 7 13 12 8) (.branch 13 3 (.path 3 13 12 1 0 5) (.path 3 7 0 1 12 13)))))) (.path 3 7 10 8 1 12)))) (.path 3 4 5 0 1 12))) (.branch 12 2 (.branch 12 5 (.branch 12 4 (.path 7 0 1 2 12 4) (.branch 12 8 (.path 3 7 0 1 8 12) (.branch 12 9 (.branch 12 11 (.path 7 0 1 11 12 9) (.next ⟨0,9,5⟩ (.branch 13 1 (.branch 13 3 (.path 9 5 0 1 13 3) (.branch 13 4 (.branch 13 7 (.branch 13 11 (.branch 13 2 (.branch 13 6 (.type 13) (.path 6 9 5 0 1 13)) (.path 2 9 5 0 7 13)) (.path 3 11 1 13 12 9)) (.path 3 7 0 1 13 12)) (.path 3 4 5 0 1 13))) (.branch 13 7 (.path 1 0 7 13 12 9) (.branch 13 3 (.path 1 0 5 12 13 3) (.path 3 7 0 5 12 13)))))) (.path 1 8 10 9 5 12)))) (.path 5 0 1 2 12 6)) (.path 2 1 0 7 6 12)))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert676 : Prohibits 676 :=
  certified 676 tree676 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree677 : Cert := (.path 2 9 5 0 7 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert677 : Prohibits 677 :=
  certified 677 tree677 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree679 : Cert := (.first 1 ⟨8,0,10⟩ (.branch 12 1 (.branch 12 5 (.branch 12 3 (.path 3 12 5 0 10 8) (.type 12)) (.branch 12 4 (.branch 12 3 (.path 3 12 6 10 0 5) (.branch 12 2 (.type 12) (.branch 12 7 (.branch 12 9 (.branch 12 11 (.next ⟨4,10,8⟩ (.branch 13 5 (.branch 13 3 (.branch 13 1 (.branch 13 6 (.branch 13 2 (.type 13) (.path 8 10 2 3 13 5)) (.path 1 13 3 4 10 6)) (.path 3 13 12 1 8 10)) (.branch 13 2 (.branch 13 6 (.branch 13 1 (.path 1 13 6 10 4 3) (.path 5 13 12 1 8 10)) (.path 6 8 4 3 2 13)) (.branch 13 1 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 1 2 3 4 5 13)))) (.branch 13 0 (.branch 13 6 (.branch 13 3 (.branch 13 1 (.path 1 13 6 10 4 5) (.path 3 13 12 1 8 10)) (.path 3 4 5 0 13 6)) (.path 6 8 4 5 0 13)) (.branch 13 1 (.branch 13 3 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 3 4 5 0 1 13)) (.branch 13 3 (.path 1 0 5 4 3 13) (.branch 13 2 (.path 4 5 0 1 2 13) (.branch 13 6 (.path 5 0 1 8 6 13) (.path 5 0 10 6 12 13)))))))) (.next ⟨4,10,8⟩ (.branch 13 5 (.branch 13 3 (.branch 13 1 (.branch 13 6 (.branch 13 2 (.type 13) (.path 8 10 2 3 13 5)) (.path 1 13 3 4 10 6)) (.path 3 13 12 1 8 10)) (.branch 13 2 (.branch 13 6 (.branch 13 1 (.path 1 13 6 10 4 3) (.path 5 13 12 1 8 10)) (.path 6 8 4 3 2 13)) (.branch 13 1 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 1 2 3 4 5 13)))) (.branch 13 3 (.branch 13 0 (.branch 13 6 (.branch 13 1 (.path 1 13 6 10 4 5) (.path 3 13 12 1 8 10)) (.path 0 13 3 4 8 6)) (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13))) (.branch 13 2 (.branch 13 0 (.path 0 13 2 3 4 8) (.path 0 5 4 3 2 13)) (.branch 13 6 (.path 2 3 4 8 6 13) (.path 3 2 10 6 12 13))))))) (.path 5 9 10 8 1 12)) (.branch 12 9 (.branch 12 11 (.path 0 7 8 4 12 11) (.next ⟨4,10,8⟩ (.branch 13 3 (.branch 13 5 (.branch 13 1 (.branch 13 6 (.branch 13 0 (.type 13) (.path 3 13 5 0 10 8)) (.path 1 13 3 4 10 6)) (.path 3 13 12 1 8 10)) (.branch 13 0 (.branch 13 6 (.branch 13 1 (.path 1 13 6 10 4 5) (.path 3 13 12 1 8 10)) (.path 0 13 3 4 8 6)) (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)))) (.branch 13 5 (.branch 13 2 (.branch 13 7 (.branch 13 6 (.branch 13 0 (.path 0 13 2 3 4 8) (.path 8 10 0 5 13 12)) (.path 6 8 4 3 2 13)) (.path 8 7 3 2 13 5)) (.branch 13 1 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 1 2 3 4 5 13))) (.branch 13 0 (.branch 13 2 (.path 0 13 2 3 4 8) (.path 2 3 4 5 0 13)) (.branch 13 2 (.path 0 5 4 3 2 13) (.branch 13 1 (.path 3 4 5 0 1 13) (.branch 13 7 (.branch 13 6 (.path 5 0 1 8 6 13) (.path 5 0 10 6 12 13)) (.path 3 7 0 1 12 13))))))))) (.path 9 7 0 1 12 4))))) (.path 4 5 0 1 12 6))) (.branch 12 5 (.branch 12 2 (.branch 12 3 (.path 3 12 5 0 1 8) (.branch 12 7 (.branch 12 4 (.type 12) (.branch 12 9 (.branch 12 11 (.path 4 8 1 11 12 9) (.next ⟨4,5,9⟩ (.branch 13 1 (.branch 13 3 (.path 1 13 3 4 5 9) (.path 1 13 12 5 4 3)) (.branch 13 8 (.branch 13 0 (.branch 13 3 (.branch 13 11 (.branch 13 2 (.branch 13 6 (.type 13) (.path 6 9 5 0 13 3)) (.path 2 9 5 0 13 8)) (.path 11 1 0 13 12 9)) (.path 3 4 8 13 12 9)) (.path 9 5 0 1 8 13)) (.path 1 8 4 5 12 13))))) (.path 1 8 10 9 5 12))) (.path 2 12 5 0 7 8))) (.path 2 1 0 5 12 6)) (.path 5 0 1 8 6 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert679 : Prohibits 679 :=
  certified 679 tree679 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree680 : Cert := (.first 1 ⟨8,0,10⟩ (.branch 12 1 (.branch 12 3 (.branch 12 5 (.path 3 12 5 0 10 8) (.path 3 12 6 10 0 5)) (.branch 12 4 (.branch 12 5 (.type 12) (.branch 12 7 (.path 10 8 1 12 7 3) (.branch 12 2 (.path 5 0 7 3 2 12) (.branch 12 9 (.path 3 7 0 1 12 9) (.path 5 9 10 8 1 12))))) (.path 3 4 10 0 1 12))) (.branch 12 5 (.branch 12 3 (.path 3 12 5 0 1 8) (.branch 12 2 (.branch 12 4 (.type 12) (.branch 12 7 (.path 4 8 1 0 7 12) (.branch 12 9 (.path 3 7 0 10 9 12) (.path 1 8 10 9 5 12)))) (.path 3 2 1 0 5 12))) (.path 5 0 1 8 6 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert680 : Prohibits 680 :=
  certified 680 tree680 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree681 : Cert := (.path 2 9 5 0 7 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert681 : Prohibits 681 :=
  certified 681 tree681 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree683 : Cert := (.first 0 ⟨7,3,11⟩ (.branch 12 2 (.branch 12 4 (.branch 12 1 (.type 12) (.path 7 11 1 2 12 4)) (.branch 12 5 (.branch 12 1 (.path 1 12 5 4 3 7) (.branch 12 8 (.branch 12 0 (.path 4 3 11 1 0 12) (.branch 12 9 (.path 3 11 1 8 12 9) (.branch 12 10 (.next ⟨9,11,6⟩ (.branch 13 3 (.branch 13 1 (.branch 13 5 (.branch 13 4 (.path 9 6 11 1 13 4) (.path 4 3 13 12 6 9)) (.branch 13 4 (.path 1 13 4 5 9 6) (.path 1 13 3 4 5 9))) (.branch 13 0 (.path 9 6 11 1 0 13) (.path 0 1 11 3 13 12))) (.branch 13 4 (.path 9 6 11 3 4 13) (.path 4 3 11 6 12 13)))) (.next ⟨8,4,10⟩ (.branch 13 3 (.branch 13 1 (.branch 13 5 (.branch 13 6 (.branch 13 0 (.type 13) (.path 4 10 0 1 13 12)) (.path 1 13 3 4 10 6)) (.path 1 13 12 5 4 10)) (.branch 13 0 (.branch 13 9 (.path 4 8 1 0 13 9) (.path 9 10 4 3 13 12)) (.path 0 1 8 4 3 13))) (.branch 13 1 (.branch 13 6 (.path 1 13 6 10 4 3) (.path 1 13 12 6 10 4)) (.branch 13 2 (.branch 13 0 (.path 3 4 8 1 0 13) (.branch 13 5 (.branch 13 7 (.path 4 10 0 7 13 12) (.path 2 13 5 0 7 8)) (.path 4 5 0 1 2 13))) (.branch 13 0 (.path 4 3 2 1 0 13) (.branch 13 6 (.path 3 2 1 8 6 13) (.path 1 0 10 6 12 13)))))))))) (.path 7 8 1 2 12 5))) (.path 5 4 3 2 12 6))) (.branch 12 1 (.branch 12 4 (.branch 12 5 (.path 7 3 2 1 12 5) (.branch 12 9 (.branch 12 0 (.path 2 3 11 5 0 12) (.branch 12 8 (.path 8 12 9 2 3 11) (.branch 12 10 (.next ⟨8,11,6⟩ (.branch 13 3 (.branch 13 5 (.branch 13 1 (.branch 13 2 (.path 2 13 5 11 6 8) (.path 2 3 13 12 6 8)) (.branch 13 2 (.path 6 8 1 2 13 5) (.path 8 1 2 3 13 5))) (.branch 13 0 (.path 0 13 3 11 6 8) (.path 0 5 11 3 13 12))) (.branch 13 2 (.path 8 6 11 3 2 13) (.path 2 3 11 6 12 13)))) (.next ⟨8,4,10⟩ (.branch 13 3 (.branch 13 5 (.branch 13 2 (.branch 13 7 (.branch 13 6 (.type 13) (.path 2 13 5 4 8 6)) (.path 2 13 5 4 8 7)) (.path 8 10 2 3 13 5)) (.branch 13 0 (.branch 13 6 (.branch 13 2 (.path 8 4 5 0 13 2) (.path 8 10 2 3 13 12)) (.path 0 13 3 4 8 6)) (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 7 (.branch 13 6 (.branch 13 1 (.path 1 13 6 10 4 3) (.path 5 13 12 1 8 10)) (.path 6 8 4 3 2 13)) (.path 8 7 3 2 13 5)) (.branch 13 0 (.path 0 13 2 3 4 8) (.path 0 5 4 3 2 13))) (.branch 13 5 (.branch 13 1 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 1 2 3 4 5 13)) (.branch 13 0 (.path 2 3 4 5 0 13) (.branch 13 1 (.path 3 4 5 0 1 13) (.branch 13 6 (.path 5 0 1 8 6 13) (.path 5 0 10 6 12 13))))))))))) (.path 7 9 2 1 12 4))) (.path 4 3 2 1 12 6)) (.path 1 2 3 7 6 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert683 : Prohibits 683 :=
  certified 683 tree683 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree684 : Cert := (.first 0 ⟨7,10,0⟩ (.branch 12 1 (.branch 12 5 (.branch 12 3 (.branch 12 8 (.branch 12 4 (.type 12) (.path 1 12 5 4 10 7)) (.path 3 12 5 0 10 8)) (.type 12)) (.branch 12 3 (.path 3 12 6 10 0 5) (.branch 12 4 (.branch 12 2 (.path 5 0 7 3 2 12) (.branch 12 9 (.path 3 7 0 1 12 9) (.branch 12 8 (.branch 12 11 (.path 8 12 11 3 2 9) (.next ⟨0,8,1⟩ (.branch 13 5 (.branch 13 3 (.path 3 13 5 0 1 8) (.branch 13 2 (.branch 13 7 (.branch 13 4 (.branch 13 6 (.type 13) (.path 6 8 1 0 5 13)) (.path 4 8 1 0 7 13)) (.path 3 7 0 1 12 13)) (.path 3 2 1 0 5 13))) (.branch 13 9 (.path 8 1 0 5 9 13) (.path 9 5 0 1 12 13))))) (.path 3 7 10 8 1 12)))) (.path 3 4 5 0 1 12)))) (.branch 12 3 (.path 1 0 10 6 12 3) (.branch 12 2 (.branch 12 5 (.branch 12 4 (.path 7 0 1 2 12 4) (.branch 12 8 (.path 3 7 0 1 8 12) (.branch 12 9 (.branch 12 11 (.path 4 8 1 11 12 9) (.next ⟨0,9,5⟩ (.branch 13 1 (.branch 13 3 (.path 9 5 0 1 13 3) (.branch 13 4 (.branch 13 7 (.branch 13 2 (.branch 13 6 (.type 13) (.path 6 9 5 0 1 13)) (.path 2 9 5 0 7 13)) (.path 3 7 0 1 13 12)) (.path 3 4 5 0 1 13))) (.branch 13 8 (.path 9 5 0 1 8 13) (.path 8 1 0 5 12 13))))) (.path 1 8 10 9 5 12)))) (.path 5 0 1 2 12 6)) (.path 2 1 0 7 6 12)))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert684 : Prohibits 684 :=
  certified 684 tree684 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree685 : Cert := (.path 2 9 5 0 7 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert685 : Prohibits 685 :=
  certified 685 tree685 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree687 : Cert := (.first 0 ⟨7,3,11⟩ (.branch 12 2 (.branch 12 4 (.branch 12 1 (.type 12) (.path 7 11 1 2 12 4)) (.branch 12 5 (.branch 12 1 (.path 1 12 5 4 3 7) (.branch 12 8 (.branch 12 0 (.path 4 3 11 1 0 12) (.branch 12 9 (.path 3 11 1 8 12 9) (.branch 12 10 (.next ⟨9,11,6⟩ (.branch 13 3 (.branch 13 1 (.branch 13 5 (.branch 13 4 (.path 9 6 11 1 13 4) (.path 4 3 13 12 6 9)) (.branch 13 4 (.path 1 13 4 5 9 6) (.path 1 13 3 4 5 9))) (.branch 13 0 (.path 9 6 11 1 0 13) (.path 0 1 11 3 13 12))) (.branch 13 4 (.path 9 6 11 3 4 13) (.path 4 3 11 6 12 13)))) (.next ⟨8,4,10⟩ (.branch 13 3 (.branch 13 1 (.branch 13 5 (.branch 13 6 (.branch 13 0 (.type 13) (.path 4 10 0 1 13 12)) (.path 1 13 3 4 10 6)) (.path 1 13 12 5 4 10)) (.branch 13 0 (.branch 13 9 (.path 4 8 1 0 13 9) (.path 9 10 4 3 13 12)) (.path 0 1 8 4 3 13))) (.branch 13 1 (.branch 13 5 (.branch 13 6 (.path 1 13 6 10 4 3) (.path 1 13 5 4 10 6)) (.path 1 13 12 5 4 3)) (.branch 13 0 (.path 3 4 8 1 0 13) (.branch 13 2 (.branch 13 5 (.branch 13 6 (.branch 13 9 (.path 0 1 8 12 13 9) (.path 1 8 10 9 5 13)) (.path 6 8 1 0 5 13)) (.path 4 5 0 1 2 13)) (.branch 13 6 (.path 3 2 1 8 6 13) (.path 1 0 10 6 12 13)))))))))) (.path 7 8 1 2 12 5))) (.path 5 4 3 2 12 6))) (.branch 12 1 (.branch 12 4 (.branch 12 5 (.path 7 3 2 1 12 5) (.branch 12 9 (.branch 12 0 (.path 2 3 11 5 0 12) (.branch 12 8 (.path 8 12 9 2 3 11) (.branch 12 10 (.next ⟨8,11,6⟩ (.branch 13 3 (.branch 13 5 (.branch 13 1 (.branch 13 2 (.path 2 13 5 11 6 8) (.path 2 3 13 12 6 8)) (.branch 13 2 (.path 6 8 1 2 13 5) (.path 8 1 2 3 13 5))) (.branch 13 0 (.path 0 13 3 11 6 8) (.path 0 5 11 3 13 12))) (.branch 13 2 (.path 8 6 11 3 2 13) (.path 2 3 11 6 12 13)))) (.next ⟨8,4,10⟩ (.branch 13 3 (.branch 13 5 (.branch 13 1 (.branch 13 6 (.branch 13 0 (.type 13) (.path 3 13 5 0 10 8)) (.path 1 13 3 4 10 6)) (.path 3 13 12 1 8 10)) (.branch 13 0 (.branch 13 6 (.branch 13 1 (.path 1 13 6 10 4 5) (.path 3 13 12 1 8 10)) (.path 0 13 3 4 8 6)) (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 7 (.branch 13 6 (.branch 13 0 (.path 0 13 2 3 4 8) (.path 8 10 0 5 13 12)) (.path 6 8 4 3 2 13)) (.path 8 7 3 2 13 5)) (.branch 13 0 (.path 0 13 2 3 4 8) (.path 0 5 4 3 2 13))) (.branch 13 5 (.branch 13 1 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 1 2 3 4 5 13)) (.branch 13 0 (.path 2 3 4 5 0 13) (.branch 13 1 (.path 3 4 5 0 1 13) (.branch 13 6 (.path 5 0 1 8 6 13) (.path 5 0 10 6 12 13))))))))))) (.path 7 9 2 1 12 4))) (.path 4 3 2 1 12 6)) (.path 1 2 3 7 6 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert687 : Prohibits 687 :=
  certified 687 tree687 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree695 : Cert := (.first 0 ⟨11,10,0⟩ (.branch 12 1 (.branch 12 5 (.branch 12 3 (.branch 12 2 (.type 12) (.branch 12 4 (.type 12) (.branch 12 7 (.branch 12 8 (.branch 12 9 (.next ⟨10,0,7⟩ (.branch 13 1 (.branch 13 5 (.branch 13 3 (.branch 13 6 (.branch 13 2 (.type 13) (.path 7 10 2 1 13 5)) (.path 6 10 0 1 13 3)) (.branch 13 2 (.branch 13 4 (.branch 13 6 (.type 13) (.path 6 7 0 1 13 4)) (.path 4 3 7 0 1 13)) (.path 2 3 7 0 5 13))) (.branch 13 4 (.branch 13 6 (.branch 13 2 (.path 2 13 4 5 0 7) (.path 2 10 0 5 12 13)) (.path 6 7 0 1 13 4)) (.branch 13 3 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 3 4 5 0 1 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 6 (.branch 13 4 (.path 7 0 1 2 13 4) (.path 4 10 0 1 12 13)) (.path 6 7 0 1 2 13)) (.branch 13 4 (.path 7 0 1 2 13 4) (.path 4 5 0 1 2 13))) (.branch 13 3 (.branch 13 5 (.branch 13 6 (.path 0 1 2 3 13 6) (.path 3 13 5 0 10 6)) (.path 5 0 1 2 3 13)) (.path 0 10 2 3 12 13))))) (.path 9 10 0 1 12 3)) (.path 3 12 5 0 10 8)) (.path 7 10 2 1 12 5)))) (.type 12)) (.branch 12 4 (.branch 12 3 (.path 3 12 6 10 0 5) (.branch 12 2 (.path 0 5 11 3 2 12) (.branch 12 7 (.branch 12 8 (.branch 12 9 (.next ⟨10,11,7⟩ (.branch 13 5 (.branch 13 3 (.branch 13 2 (.branch 13 6 (.type 13) (.path 2 13 5 11 6 7)) (.path 2 10 7 12 13 5)) (.branch 13 2 (.branch 13 6 (.branch 13 1 (.type 13) (.branch 13 0 (.path 3 11 10 0 13 12) (.branch 13 4 (.path 7 0 1 2 13 4) (.branch 13 8 (.branch 13 9 (.path 11 1 0 7 9 13) (.path 3 11 10 9 12 13)) (.path 2 13 5 0 7 8))))) (.path 6 7 3 2 13 5)) (.path 2 3 7 12 13 5))) (.path 5 11 10 7 12 13))) (.path 11 3 2 9 8 12)) (.branch 12 9 (.next ⟨3,8,7⟩ (.branch 13 2 (.branch 13 5 (.path 8 7 3 2 13 5) (.branch 13 0 (.branch 13 4 (.branch 13 11 (.path 5 11 13 12 7 8) (.path 3 11 5 0 13 12)) (.path 0 13 2 3 4 8)) (.path 5 0 7 3 2 13))) (.branch 13 5 (.path 2 3 7 12 13 5) (.branch 13 4 (.branch 13 0 (.branch 13 11 (.path 5 11 13 12 7 8) (.path 2 3 11 5 0 13)) (.branch 13 1 (.branch 13 11 (.path 0 7 8 4 13 11) (.path 11 5 0 7 12 13)) (.path 0 1 2 3 4 13))) (.branch 13 0 (.path 2 3 4 5 0 13) (.branch 13 6 (.path 4 5 0 7 6 13) (.branch 13 11 (.path 8 7 0 5 11 13) (.path 0 5 11 6 12 13)))))))) (.next ⟨3,8,7⟩ (.branch 13 2 (.branch 13 5 (.path 8 7 3 2 13 5) (.branch 13 0 (.branch 13 11 (.path 5 11 13 12 7 8) (.path 3 11 5 0 13 12)) (.path 5 0 7 3 2 13))) (.branch 13 5 (.path 2 3 7 12 13 5) (.branch 13 4 (.branch 13 9 (.branch 13 11 (.path 5 11 13 12 7 8) (.path 11 3 2 9 13 12)) (.branch 13 0 (.path 0 13 4 3 2 9) (.branch 13 1 (.path 9 7 0 1 13 4) (.path 0 1 2 3 4 13)))) (.branch 13 0 (.path 2 3 4 5 0 13) (.branch 13 6 (.path 4 5 0 7 6 13) (.branch 13 9 (.branch 13 11 (.path 8 7 0 5 11 13) (.path 0 5 11 6 12 13)) (.path 0 5 9 6 12 13)))))))))) (.branch 12 9 (.branch 12 8 (.path 11 5 0 7 8 12) (.next ⟨11,9,10⟩ (.branch 13 3 (.branch 13 5 (.branch 13 1 (.branch 13 0 (.branch 13 6 (.type 13) (.path 0 13 3 11 6 9)) (.path 9 10 0 1 13 3)) (.branch 13 2 (.branch 13 8 (.branch 13 6 (.type 13) (.branch 13 0 (.path 9 6 11 1 0 13) (.path 3 13 12 1 0 10))) (.path 1 8 9 5 13 3)) (.path 5 13 12 1 2 10))) (.branch 13 0 (.branch 13 6 (.branch 13 1 (.type 13) (.branch 13 2 (.path 5 11 10 2 13 12) (.branch 13 8 (.path 5 11 10 8 13 12) (.path 9 8 1 0 13 3)))) (.path 6 9 5 0 13 3)) (.path 0 5 9 12 13 3))) (.path 3 11 10 9 12 13)))) (.path 9 7 0 1 12 4))))) (.path 4 5 0 1 12 6))) (.branch 12 5 (.branch 12 2 (.branch 12 3 (.path 1 0 10 6 12 3) (.branch 12 4 (.path 0 1 11 3 4 12) (.branch 12 7 (.branch 12 8 (.branch 12 9 (.next ⟨10,11,7⟩ (.branch 13 1 (.branch 13 3 (.branch 13 4 (.branch 13 6 (.type 13) (.path 7 6 11 1 13 4)) (.path 1 13 12 7 10 4)) (.branch 13 4 (.branch 13 6 (.branch 13 5 (.type 13) (.branch 13 0 (.path 3 11 10 0 13 12) (.branch 13 2 (.path 5 0 7 3 2 13) (.branch 13 9 (.branch 13 8 (.path 11 5 0 7 8 13) (.path 3 11 10 8 12 13)) (.path 9 7 0 1 13 4))))) (.path 1 13 4 3 7 6)) (.path 1 13 12 7 3 4))) (.path 1 11 10 7 12 13))) (.next ⟨3,9,7⟩ (.branch 13 4 (.branch 13 1 (.path 1 13 4 3 7 9) (.branch 13 0 (.branch 13 2 (.branch 13 11 (.path 1 11 13 12 7 9) (.path 3 11 1 0 13 12)) (.path 9 2 1 0 13 4)) (.path 1 0 7 3 4 13))) (.branch 13 1 (.path 1 13 12 7 3 4) (.branch 13 2 (.branch 13 0 (.branch 13 11 (.path 1 11 13 12 7 9) (.path 4 3 11 1 0 13)) (.branch 13 5 (.branch 13 11 (.path 9 7 0 1 11 13) (.path 11 1 0 7 12 13)) (.path 4 5 0 1 2 13))) (.branch 13 0 (.path 4 3 2 1 0 13) (.branch 13 6 (.path 2 1 0 7 6 13) (.branch 13 11 (.path 9 7 0 1 11 13) (.path 0 1 11 6 12 13))))))))) (.branch 12 9 (.path 3 11 1 8 9 12) (.next ⟨3,9,7⟩ (.branch 13 1 (.branch 13 4 (.path 1 13 4 3 7 9) (.path 1 13 12 7 3 4)) (.branch 13 2 (.branch 13 0 (.branch 13 11 (.path 1 11 13 12 7 9) (.path 3 11 1 0 13 12)) (.branch 13 4 (.path 7 0 1 2 13 4) (.branch 13 5 (.branch 13 11 (.path 9 7 0 1 11 13) (.path 11 1 0 7 12 13)) (.path 4 5 0 1 2 13)))) (.branch 13 0 (.branch 13 4 (.path 9 2 1 0 13 4) (.path 4 3 2 1 0 13)) (.branch 13 4 (.path 0 1 2 3 4 13) (.branch 13 6 (.path 2 1 0 7 6 13) (.branch 13 8 (.branch 13 11 (.path 9 7 0 1 11 13) (.path 0 1 11 6 12 13)) (.path 0 1 8 6 12 13)))))))))) (.branch 12 8 (.branch 12 9 (.path 11 1 0 7 9 12) (.next ⟨11,8,10⟩ (.branch 13 3 (.branch 13 1 (.branch 13 5 (.branch 13 0 (.branch 13 6 (.type 13) (.path 0 13 3 11 6 8)) (.path 3 13 5 0 10 8)) (.branch 13 4 (.branch 13 9 (.branch 13 6 (.type 13) (.branch 13 0 (.path 0 13 3 11 6 8) (.path 6 10 0 1 13 3))) (.path 5 9 8 1 13 3)) (.path 1 13 12 5 4 10))) (.branch 13 0 (.branch 13 6 (.branch 13 5 (.type 13) (.branch 13 4 (.path 1 11 10 4 13 12) (.branch 13 9 (.path 1 11 10 9 13 12) (.path 9 8 1 0 13 3)))) (.path 6 8 1 0 13 3)) (.path 0 1 8 12 13 3))) (.path 3 11 10 8 12 13)))) (.path 2 12 5 0 7 8))))) (.path 2 1 0 5 12 6)) (.type 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert695 : Prohibits 695 :=
  certified 695 tree695 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree696 : Cert := (.path 0 7 3 2 9 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert696 : Prohibits 696 :=
  certified 696 tree696 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree697 : Cert := (.first 1 ⟨10,9,0⟩ (.branch 12 5 (.branch 12 2 (.branch 12 3 (.type 12) (.branch 12 4 (.type 12) (.branch 12 7 (.path 9 10 4 3 7 12) (.branch 12 8 (.branch 12 1 (.path 4 3 7 0 1 12) (.branch 12 11 (.path 0 7 11 12 2 9) (.next ⟨0,9,5⟩ (.branch 13 3 (.branch 13 1 (.path 9 5 0 1 13 3) (.path 1 0 5 12 13 3)) (.branch 13 4 (.branch 13 7 (.path 3 7 13 12 5 9) (.path 0 7 3 4 13 12)) (.branch 13 7 (.path 9 5 4 3 7 13) (.path 3 7 0 5 12 13))))))) (.path 2 12 5 0 7 8))))) (.branch 12 3 (.branch 12 1 (.path 9 10 0 1 12 3) (.path 0 1 2 3 12 6)) (.path 3 2 10 0 5 12))) (.branch 12 3 (.path 0 5 9 6 12 3) (.branch 12 4 (.branch 12 2 (.type 12) (.branch 12 1 (.branch 12 7 (.path 2 9 5 0 7 12) (.branch 12 8 (.branch 12 11 (.next ⟨11,5,7⟩ (.branch 13 0 (.branch 13 2 (.branch 13 6 (.branch 13 4 (.path 2 13 4 5 11 7) (.path 2 13 6 11 5 4)) (.path 6 11 5 0 13 2)) (.branch 13 3 (.branch 13 9 (.path 11 7 0 13 9 2) (.path 2 9 5 0 13 12)) (.path 2 3 11 5 0 13))) (.branch 13 2 (.path 0 5 11 12 13 2) (.branch 13 3 (.path 5 0 7 3 13 12) (.branch 13 9 (.path 0 7 3 2 9 13) (.path 9 2 3 11 12 13)))))) (.path 11 3 2 9 8 12)) (.branch 12 11 (.path 8 9 2 3 11 12) (.next ⟨4,8,10⟩ (.branch 13 3 (.branch 13 5 (.branch 13 7 (.branch 13 2 (.branch 13 0 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.path 3 13 5 0 10 8)) (.path 8 10 2 3 13 5)) (.path 10 8 7 3 13 5)) (.branch 13 0 (.branch 13 9 (.branch 13 2 (.path 8 4 5 0 13 2) (.path 8 10 2 3 13 12)) (.path 0 13 3 4 8 9)) (.branch 13 7 (.branch 13 2 (.path 2 13 7 0 5 4) (.path 5 0 10 2 3 13)) (.path 5 0 7 3 13 12)))) (.branch 13 2 (.branch 13 7 (.branch 13 5 (.branch 13 6 (.branch 13 0 (.path 0 13 2 3 4 8) (.path 8 10 0 5 13 12)) (.path 6 8 4 3 2 13)) (.path 2 13 7 8 4 5)) (.path 8 7 3 2 13 12)) (.branch 13 7 (.path 10 2 3 7 13 12) (.branch 13 0 (.path 0 13 12 4 3 2) (.path 0 7 3 4 12 13))))))))) (.path 0 1 2 3 4 12))) (.path 3 4 5 9 6 12)))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert697 : Prohibits 697 :=
  certified 697 tree697 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree699 : Cert := (.first 1 ⟨8,11,10⟩ (.branch 12 3 (.branch 12 5 (.branch 12 1 (.branch 12 2 (.type 12) (.path 8 10 2 3 12 5)) (.type 12)) (.branch 12 0 (.branch 12 4 (.type 12) (.branch 12 2 (.path 8 4 5 0 12 2) (.branch 12 1 (.path 5 4 10 2 1 12) (.branch 12 9 (.branch 12 7 (.next ⟨7,10,0⟩ (.branch 13 1 (.branch 13 4 (.branch 13 2 (.branch 13 5 (.branch 13 6 (.type 13) (.path 6 7 0 1 13 4)) (.path 2 13 4 5 0 7)) (.path 10 2 1 13 12 7)) (.branch 13 5 (.path 10 4 5 13 12 7) (.branch 13 3 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 3 4 5 0 1 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 8 (.branch 13 4 (.path 7 0 1 2 13 4) (.path 4 10 2 13 12 7)) (.path 2 13 5 0 7 8)) (.branch 13 4 (.path 7 0 1 2 13 4) (.path 4 5 0 1 2 13))) (.branch 13 5 (.branch 13 3 (.branch 13 6 (.path 0 1 2 3 13 6) (.path 3 13 5 0 10 6)) (.path 3 2 1 0 5 13)) (.branch 13 4 (.path 2 1 0 5 4 13) (.branch 13 6 (.path 2 1 0 7 6 13) (.path 1 2 10 6 12 13))))))) (.next ⟨6,7,10⟩ (.branch 13 4 (.branch 13 1 (.path 1 13 4 10 6 7) (.branch 13 2 (.path 1 2 13 12 6 7) (.path 1 2 10 4 13 12))) (.branch 13 5 (.path 7 6 10 4 5 13) (.path 5 4 10 6 12 13))))) (.path 9 8 1 0 12 3))))) (.path 3 12 6 10 0 5))) (.branch 12 4 (.branch 12 2 (.branch 12 0 (.branch 12 1 (.type 12) (.branch 12 7 (.branch 12 9 (.path 3 11 1 0 12 9) (.branch 12 5 (.type 12) (.next ⟨7,3,11⟩ (.branch 13 1 (.branch 13 5 (.branch 13 6 (.type 13) (.branch 13 2 (.path 6 7 3 2 13 5) (.path 7 3 2 1 13 5))) (.branch 13 4 (.branch 13 9 (.path 3 11 5 9 13 12) (.path 1 13 4 3 7 9)) (.branch 13 6 (.path 1 13 6 7 3 4) (.branch 13 9 (.path 1 13 9 5 4 3) (.path 1 13 12 4 5 9))))) (.branch 13 2 (.branch 13 4 (.path 7 11 1 2 13 4) (.path 1 11 3 4 12 13)) (.branch 13 5 (.branch 13 6 (.path 1 2 3 7 6 13) (.branch 13 8 (.path 3 2 1 8 13 5) (.path 5 13 12 2 1 8))) (.path 5 11 1 2 12 13))))))) (.path 7 11 1 2 12 4))) (.type 12)) (.branch 12 1 (.branch 12 5 (.path 3 2 10 6 12 5) (.branch 12 0 (.path 2 3 11 5 0 12) (.branch 12 7 (.branch 12 9 (.next ⟨4,10,8⟩ (.branch 13 3 (.branch 13 5 (.branch 13 2 (.branch 13 0 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.path 3 13 5 0 10 8)) (.path 8 10 2 3 13 5)) (.branch 13 0 (.branch 13 6 (.branch 13 2 (.path 8 4 5 0 13 2) (.path 8 10 2 3 13 12)) (.path 0 13 3 4 8 6)) (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 6 (.branch 13 0 (.path 0 13 2 3 4 8) (.path 8 10 0 5 13 12)) (.path 6 8 4 3 2 13)) (.branch 13 0 (.path 0 13 2 3 4 8) (.path 0 5 4 3 2 13))) (.branch 13 5 (.branch 13 6 (.path 2 3 4 5 13 6) (.path 3 2 10 6 12 13)) (.branch 13 6 (.path 2 3 4 8 6 13) (.path 3 2 10 6 12 13)))))) (.next ⟨4,10,8⟩ (.branch 13 3 (.branch 13 5 (.branch 13 2 (.branch 13 0 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.path 3 13 5 0 10 8)) (.path 8 10 2 3 13 5)) (.branch 13 0 (.branch 13 9 (.branch 13 6 (.branch 13 2 (.path 8 4 5 0 13 2) (.path 8 10 2 3 13 12)) (.path 0 13 3 4 8 6)) (.path 0 13 3 4 8 9)) (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 6 (.branch 13 0 (.path 0 13 2 3 4 8) (.path 8 10 0 5 13 12)) (.path 6 8 4 3 2 13)) (.branch 13 0 (.path 0 13 2 3 4 8) (.path 0 5 4 3 2 13))) (.branch 13 5 (.branch 13 1 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 1 2 3 4 5 13)) (.branch 13 0 (.path 2 3 4 5 0 13) (.branch 13 6 (.path 0 5 4 8 6 13) (.path 5 0 10 6 12 13)))))))) (.branch 12 9 (.next ⟨4,10,8⟩ (.branch 13 3 (.branch 13 5 (.branch 13 2 (.branch 13 7 (.branch 13 0 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.path 3 13 5 0 10 8)) (.path 2 13 5 4 8 7)) (.path 8 10 2 3 13 5)) (.branch 13 0 (.branch 13 2 (.path 8 4 5 0 13 2) (.path 8 10 2 3 13 12)) (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 7 (.branch 13 6 (.branch 13 0 (.path 0 13 2 3 4 8) (.path 8 10 0 5 13 12)) (.path 6 8 4 3 2 13)) (.path 8 7 3 2 13 5)) (.branch 13 0 (.path 0 13 2 3 4 8) (.path 0 5 4 3 2 13))) (.branch 13 5 (.branch 13 1 (.branch 13 7 (.path 4 10 2 1 13 7) (.path 7 3 2 1 13 5)) (.path 1 2 3 4 5 13)) (.branch 13 0 (.path 2 3 4 5 0 13) (.branch 13 6 (.path 0 5 4 8 6 13) (.path 5 0 10 6 12 13))))))) (.path 9 7 0 1 12 4))))) (.path 1 2 3 4 12 6))) (.branch 12 2 (.branch 12 5 (.branch 12 1 (.path 1 12 6 10 4 3) (.branch 12 0 (.path 3 4 8 1 0 12) (.branch 12 7 (.branch 12 9 (.path 3 11 1 8 9 12) (.next ⟨6,11,9⟩ (.branch 13 3 (.branch 13 1 (.branch 13 4 (.path 9 6 11 1 13 4) (.path 4 3 13 12 6 9)) (.branch 13 0 (.path 9 6 11 1 0 13) (.path 0 1 11 3 13 12))) (.branch 13 4 (.path 9 6 11 3 4 13) (.path 4 3 11 6 12 13))))) (.path 2 12 5 0 7 8)))) (.path 5 4 3 2 12 6)) (.path 2 3 4 8 6 12)))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert699 : Prohibits 699 :=
  certified 699 tree699 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree700 : Cert := (.path 0 7 3 2 9 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert700 : Prohibits 700 :=
  certified 700 tree700 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree701 : Cert := (.first 0 ⟨7,10,11⟩ (.branch 12 3 (.branch 12 5 (.branch 12 1 (.branch 12 2 (.type 12) (.path 7 10 2 1 12 5)) (.type 12)) (.branch 12 0 (.branch 12 2 (.type 12) (.branch 12 1 (.type 12) (.branch 12 9 (.path 11 7 0 12 9 2) (.path 5 9 10 7 3 12)))) (.path 3 12 6 10 0 5))) (.branch 12 2 (.branch 12 4 (.branch 12 0 (.branch 12 5 (.type 12) (.path 2 12 4 5 11 7)) (.type 12)) (.branch 12 5 (.branch 12 1 (.path 1 12 5 4 3 7) (.branch 12 0 (.path 4 3 11 1 0 12) (.branch 12 8 (.branch 12 9 (.next ⟨0,9,5⟩ (.branch 13 3 (.branch 13 1 (.path 9 5 0 1 13 3) (.path 1 0 5 12 13 3)) (.branch 13 4 (.branch 13 1 (.branch 13 7 (.branch 13 2 (.branch 13 6 (.type 13) (.path 6 9 5 0 1 13)) (.path 2 9 5 0 7 13)) (.path 3 7 0 1 13 12)) (.branch 13 2 (.branch 13 7 (.path 1 0 7 13 12 9) (.path 7 0 1 2 13 4)) (.path 0 1 2 3 4 13))) (.branch 13 1 (.path 3 4 5 0 1 13) (.branch 13 2 (.path 4 5 0 1 2 13) (.branch 13 7 (.path 9 2 1 0 7 13) (.path 7 0 1 2 12 13))))))) (.path 3 7 10 9 5 12)) (.path 2 12 5 0 7 8)))) (.path 5 4 3 2 12 6))) (.branch 12 1 (.branch 12 5 (.path 7 3 2 1 12 5) (.branch 12 4 (.branch 12 0 (.path 2 3 11 5 0 12) (.branch 12 9 (.path 3 7 0 1 12 9) (.branch 12 8 (.path 11 3 2 9 8 12) (.next ⟨6,8,11⟩ (.branch 13 3 (.branch 13 5 (.branch 13 2 (.path 2 13 5 11 6 8) (.path 2 3 13 12 6 8)) (.branch 13 9 (.branch 13 0 (.path 0 13 3 11 6 8) (.path 0 5 11 3 13 12)) (.path 3 13 12 6 9 5))) (.branch 13 2 (.path 8 6 11 3 2 13) (.path 2 3 11 6 12 13))))))) (.path 5 4 3 2 1 12))) (.path 1 2 3 7 6 12)))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert701 : Prohibits 701 :=
  certified 701 tree701 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree703 : Cert := (.first 0 ⟨7,10,11⟩ (.branch 12 3 (.branch 12 1 (.branch 12 5 (.branch 12 2 (.type 12) (.path 7 10 2 1 12 5)) (.type 12)) (.branch 12 0 (.branch 12 2 (.type 12) (.branch 12 4 (.path 2 1 11 6 12 4) (.branch 12 5 (.path 1 2 10 4 5 12) (.branch 12 8 (.branch 12 9 (.next ⟨0,7,10⟩ (.branch 13 1 (.branch 13 5 (.branch 13 3 (.branch 13 2 (.branch 13 4 (.branch 13 6 (.type 13) (.path 6 10 0 1 13 3)) (.path 1 13 5 4 10 7)) (.path 7 10 2 1 13 5)) (.path 1 13 12 3 7 10)) (.branch 13 4 (.branch 13 2 (.path 2 13 4 5 0 7) (.path 7 10 2 1 13 12)) (.branch 13 3 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 3 4 5 0 1 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 4 (.path 7 0 1 2 13 4) (.path 7 10 4 5 13 12)) (.branch 13 4 (.path 7 0 1 2 13 4) (.path 4 5 0 1 2 13))) (.branch 13 5 (.branch 13 3 (.branch 13 6 (.path 0 1 2 3 13 6) (.path 3 13 5 0 10 6)) (.path 3 2 1 0 5 13)) (.branch 13 4 (.path 2 1 0 5 4 13) (.branch 13 6 (.path 2 1 0 7 6 13) (.path 1 2 10 6 12 13))))))) (.next ⟨0,7,10⟩ (.branch 13 5 (.branch 13 1 (.branch 13 2 (.branch 13 4 (.branch 13 3 (.branch 13 6 (.type 13) (.path 6 10 0 1 13 3)) (.path 1 13 12 3 7 10)) (.path 1 13 5 4 10 7)) (.path 7 10 2 1 13 5)) (.branch 13 2 (.branch 13 4 (.path 7 0 1 2 13 4) (.path 7 10 4 5 13 12)) (.branch 13 3 (.branch 13 6 (.path 0 1 2 3 13 6) (.path 3 13 5 0 10 6)) (.path 3 2 1 0 5 13)))) (.branch 13 4 (.branch 13 1 (.branch 13 9 (.branch 13 2 (.path 2 13 4 5 0 7) (.path 7 10 2 1 13 12)) (.path 9 7 0 1 13 4)) (.branch 13 2 (.path 7 0 1 2 13 4) (.path 2 1 0 5 4 13))) (.branch 13 1 (.branch 13 3 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 3 4 5 0 1 13)) (.branch 13 2 (.path 4 5 0 1 2 13) (.branch 13 3 (.path 5 0 1 2 3 13) (.branch 13 6 (.path 2 1 0 7 6 13) (.path 1 2 10 6 12 13))))))))) (.branch 12 9 (.next ⟨0,7,10⟩ (.branch 13 1 (.branch 13 5 (.branch 13 4 (.branch 13 2 (.branch 13 3 (.branch 13 6 (.type 13) (.path 6 10 0 1 13 3)) (.path 1 13 12 3 7 10)) (.path 7 10 2 1 13 5)) (.path 1 13 5 4 10 7)) (.branch 13 4 (.branch 13 2 (.path 2 13 4 5 0 7) (.path 7 10 2 1 13 12)) (.branch 13 3 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 3 4 5 0 1 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 8 (.branch 13 4 (.path 7 0 1 2 13 4) (.path 7 10 4 5 13 12)) (.path 2 13 5 0 7 8)) (.branch 13 4 (.path 7 0 1 2 13 4) (.path 4 5 0 1 2 13))) (.branch 13 5 (.branch 13 3 (.branch 13 6 (.path 0 1 2 3 13 6) (.path 3 13 5 0 10 6)) (.path 3 2 1 0 5 13)) (.branch 13 4 (.path 2 1 0 5 4 13) (.branch 13 3 (.path 5 0 1 2 3 13) (.branch 13 6 (.path 2 1 0 7 6 13) (.path 1 2 10 6 12 13)))))))) (.path 9 8 1 0 12 3)))))) (.path 1 0 10 6 12 3))) (.branch 12 2 (.branch 12 4 (.branch 12 0 (.branch 12 1 (.type 12) (.path 7 11 1 2 12 4)) (.type 12)) (.branch 12 5 (.branch 12 1 (.path 1 12 5 4 3 7) (.branch 12 0 (.path 4 3 11 1 0 12) (.branch 12 8 (.branch 12 9 (.next ⟨9,10,11⟩ (.branch 13 3 (.branch 13 1 (.branch 13 4 (.branch 13 0 (.branch 13 6 (.type 13) (.path 0 13 3 11 6 9)) (.path 9 10 0 1 13 3)) (.path 1 13 3 4 10 9)) (.path 1 11 3 13 12 9)) (.path 3 11 10 9 12 13))) (.next ⟨6,9,11⟩ (.branch 13 3 (.branch 13 0 (.path 0 13 3 11 6 9) (.branch 13 1 (.path 0 1 13 12 6 9) (.path 0 1 11 3 13 12))) (.branch 13 4 (.path 9 6 11 3 4 13) (.path 4 3 11 6 12 13))))) (.path 2 12 5 0 7 8)))) (.path 5 4 3 2 12 6))) (.branch 12 1 (.branch 12 4 (.branch 12 5 (.path 7 3 2 1 12 5) (.branch 12 0 (.path 2 3 11 5 0 12) (.branch 12 9 (.branch 12 8 (.next ⟨8,10,11⟩ (.branch 13 3 (.branch 13 5 (.branch 13 2 (.branch 13 0 (.branch 13 6 (.type 13) (.path 0 13 3 11 6 8)) (.path 3 13 5 0 10 8)) (.path 8 10 2 3 13 5)) (.path 5 11 3 13 12 8)) (.path 3 11 10 8 12 13))) (.next ⟨6,8,11⟩ (.branch 13 3 (.branch 13 0 (.path 0 13 3 11 6 8) (.branch 13 5 (.path 0 5 13 12 6 8) (.path 0 5 11 3 13 12))) (.branch 13 2 (.path 8 6 11 3 2 13) (.path 2 3 11 6 12 13))))) (.path 9 7 0 1 12 4)))) (.path 4 3 2 1 12 6)) (.path 1 2 3 7 6 12)))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert703 : Prohibits 703 :=
  certified 703 tree703 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree716 : Cert := (.first 0 ⟨7,10,4⟩ (.branch 12 3 (.branch 12 1 (.branch 12 5 (.path 1 12 5 4 10 7) (.path 1 12 6 10 4 5)) (.branch 12 0 (.branch 12 2 (.type 12) (.branch 12 8 (.path 7 10 2 1 8 12) (.branch 12 5 (.path 8 1 2 3 12 5) (.branch 12 9 (.path 4 8 1 0 12 9) (.path 5 9 10 7 3 12))))) (.path 1 0 10 4 3 12))) (.branch 12 2 (.branch 12 5 (.branch 12 1 (.path 1 12 5 4 3 7) (.branch 12 0 (.type 12) (.branch 12 8 (.path 3 7 0 1 8 12) (.branch 12 9 (.path 8 1 0 10 9 12) (.path 3 7 10 9 5 12))))) (.path 5 4 3 2 12 6)) (.type 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert716 : Prohibits 716 :=
  certified 716 tree716 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree717 : Cert := (.path 1 8 7 10 9 5)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert717 : Prohibits 717 :=
  certified 717 tree717 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree719 : Cert := (.first 0 ⟨7,10,11⟩ (.branch 12 1 (.branch 12 5 (.branch 12 3 (.branch 12 2 (.type 12) (.path 7 10 2 1 12 5)) (.type 12)) (.branch 12 4 (.branch 12 2 (.path 2 12 4 5 11 7) (.branch 12 9 (.branch 12 3 (.type 12) (.branch 12 0 (.path 2 3 11 5 0 12) (.branch 12 8 (.next ⟨8,4,10⟩ (.branch 13 5 (.branch 13 2 (.branch 13 0 (.branch 13 6 (.type 13) (.path 2 13 5 4 8 6)) (.path 0 10 2 13 12 8)) (.branch 13 3 (.path 10 2 3 13 12 8) (.branch 13 1 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 1 2 3 4 5 13)))) (.branch 13 0 (.branch 13 2 (.path 8 4 5 0 13 2) (.path 2 10 0 13 12 8)) (.branch 13 3 (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)) (.branch 13 2 (.path 0 5 4 3 2 13) (.branch 13 1 (.path 3 4 5 0 1 13) (.branch 13 6 (.path 5 0 1 8 6 13) (.path 5 0 10 6 12 13)))))))) (.path 8 11 3 2 9 12)))) (.path 7 9 2 1 12 4))) (.path 1 12 6 10 4 5))) (.branch 12 2 (.branch 12 0 (.branch 12 4 (.path 7 11 1 2 12 4) (.type 12)) (.branch 12 5 (.branch 12 4 (.path 7 0 1 2 12 4) (.branch 12 8 (.branch 12 3 (.path 1 0 10 4 3 12) (.branch 12 9 (.next ⟨8,10,11⟩ (.branch 13 1 (.branch 13 4 (.branch 13 3 (.branch 13 6 (.type 13) (.path 10 6 8 1 13 3)) (.branch 13 0 (.path 0 13 12 8 11 3) (.path 0 10 11 8 12 13))) (.path 4 10 11 1 13 12)) (.branch 13 0 (.branch 13 3 (.branch 13 6 (.branch 13 2 (.type 13) (.branch 13 4 (.path 2 1 11 6 13 4) (.branch 13 5 (.path 8 1 2 3 13 5) (.branch 13 9 (.path 4 8 1 0 13 9) (.path 11 1 0 13 12 9))))) (.path 6 8 1 0 13 3)) (.path 3 11 1 0 13 12)) (.path 10 0 1 8 12 13)))) (.path 9 10 0 1 8 12))) (.path 2 12 5 0 7 8))) (.path 5 0 1 2 12 6))) (.branch 12 0 (.branch 12 3 (.branch 12 4 (.path 2 1 11 6 12 4) (.branch 12 5 (.path 1 2 10 4 5 12) (.branch 12 8 (.branch 12 9 (.next ⟨0,7,10⟩ (.branch 13 1 (.branch 13 5 (.branch 13 2 (.branch 13 4 (.branch 13 6 (.type 13) (.path 6 7 0 1 13 4)) (.path 1 13 5 4 10 7)) (.path 7 10 2 1 13 5)) (.branch 13 4 (.branch 13 2 (.path 2 13 4 5 0 7) (.path 7 10 2 1 13 12)) (.branch 13 3 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 3 4 5 0 1 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 4 (.path 7 0 1 2 13 4) (.path 7 10 4 5 13 12)) (.branch 13 4 (.path 7 0 1 2 13 4) (.path 4 5 0 1 2 13))) (.branch 13 5 (.branch 13 6 (.path 2 1 0 5 13 6) (.path 1 2 10 6 12 13)) (.branch 13 4 (.path 2 1 0 5 4 13) (.branch 13 6 (.path 2 1 0 7 6 13) (.path 1 2 10 6 12 13))))))) (.path 2 9 5 0 12 8)) (.branch 12 9 (.path 4 8 1 0 12 9) (.next ⟨0,7,10⟩ (.branch 13 1 (.branch 13 5 (.branch 13 2 (.branch 13 8 (.branch 13 4 (.branch 13 9 (.branch 13 6 (.type 13) (.path 6 7 0 1 13 4)) (.path 9 7 0 1 13 4)) (.path 1 13 5 4 10 7)) (.path 2 13 5 0 7 8)) (.path 7 10 2 1 13 5)) (.branch 13 4 (.branch 13 9 (.branch 13 2 (.path 2 13 4 5 0 7) (.path 7 10 2 1 13 12)) (.path 9 7 0 1 13 4)) (.branch 13 8 (.branch 13 2 (.path 0 5 4 8 13 2) (.path 2 10 0 12 13 8)) (.path 8 4 5 0 12 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 8 (.branch 13 4 (.path 7 0 1 2 13 4) (.path 7 10 4 5 13 12)) (.path 2 13 5 0 7 8)) (.branch 13 4 (.path 7 0 1 2 13 4) (.path 4 5 0 1 2 13))) (.branch 13 8 (.path 2 10 0 12 13 8) (.branch 13 4 (.path 2 1 0 12 13 4) (.path 4 8 1 0 12 13)))))))))) (.path 3 2 1 0 12 6)) (.path 2 1 0 7 6 12)))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert719 : Prohibits 719 :=
  certified 719 tree719 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree732 : Cert := (.path 0 7 3 2 9 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert732 : Prohibits 732 :=
  certified 732 tree732 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree733 : Cert := (.first 0 ⟨7,10,11⟩ (.branch 12 3 (.branch 12 0 (.branch 12 2 (.type 12) (.branch 12 1 (.type 12) (.branch 12 5 (.path 1 2 10 6 12 5) (.branch 12 9 (.path 11 7 0 12 9 2) (.path 5 9 10 7 3 12))))) (.branch 12 1 (.branch 12 5 (.branch 12 2 (.type 12) (.path 7 10 2 1 12 5)) (.path 3 12 6 10 0 5)) (.path 1 0 10 6 12 3))) (.branch 12 2 (.branch 12 5 (.branch 12 1 (.type 12) (.branch 12 0 (.type 12) (.branch 12 4 (.path 7 0 1 2 12 4) (.branch 12 8 (.branch 12 9 (.next ⟨0,9,5⟩ (.branch 13 1 (.branch 13 3 (.path 9 5 0 1 13 3) (.branch 13 4 (.branch 13 7 (.branch 13 2 (.branch 13 6 (.type 13) (.path 6 9 5 0 1 13)) (.path 2 9 5 0 7 13)) (.path 3 7 0 1 13 12)) (.path 3 4 5 0 1 13))) (.branch 13 3 (.path 1 0 5 12 13 3) (.branch 13 4 (.branch 13 2 (.branch 13 7 (.path 1 0 7 13 12 9) (.path 7 0 1 2 13 4)) (.path 0 1 2 3 4 13)) (.branch 13 2 (.path 4 5 0 1 2 13) (.branch 13 6 (.path 0 1 2 9 6 13) (.branch 13 7 (.path 9 2 1 0 7 13) (.path 7 0 1 2 12 13)))))))) (.path 3 7 10 9 5 12)) (.path 2 12 5 0 7 8))))) (.branch 12 4 (.path 2 12 4 5 11 7) (.path 5 4 3 2 12 6))) (.branch 12 1 (.branch 12 5 (.path 7 3 2 1 12 5) (.branch 12 4 (.branch 12 0 (.path 2 3 11 5 0 12) (.branch 12 9 (.path 3 7 0 1 12 9) (.branch 12 8 (.next ⟨8,4,10⟩ (.branch 13 3 (.branch 13 5 (.branch 13 1 (.branch 13 0 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.path 10 0 5 13 12 8)) (.branch 13 0 (.branch 13 2 (.branch 13 9 (.branch 13 6 (.type 13) (.path 6 8 1 0 13 3)) (.path 9 8 1 0 13 3)) (.path 2 10 0 13 12 8)) (.path 0 1 8 4 3 13))) (.branch 13 0 (.branch 13 9 (.branch 13 2 (.path 8 4 5 0 13 2) (.path 2 10 0 13 12 8)) (.path 0 13 3 4 8 9)) (.branch 13 9 (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)) (.path 0 5 9 8 12 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 7 (.branch 13 0 (.path 0 13 2 3 4 8) (.path 0 10 2 13 12 8)) (.path 8 7 3 2 13 5)) (.branch 13 0 (.path 0 13 2 3 4 8) (.path 0 5 4 3 2 13))) (.branch 13 5 (.branch 13 1 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 1 2 3 4 5 13)) (.branch 13 0 (.path 2 3 4 5 0 13) (.branch 13 9 (.branch 13 7 (.branch 13 1 (.path 3 4 5 0 1 13) (.branch 13 6 (.path 5 0 1 8 6 13) (.path 5 0 10 6 12 13))) (.path 0 7 3 2 9 13)) (.path 0 5 9 8 12 13))))))) (.next ⟨6,10,8⟩ (.branch 13 3 (.branch 13 0 (.path 8 6 10 0 13 3) (.path 0 10 6 12 13 3)) (.branch 13 2 (.path 3 2 13 12 6 8) (.path 3 2 10 6 12 13))))))) (.path 5 4 3 2 1 12))) (.path 1 2 3 7 6 12)))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert733 : Prohibits 733 :=
  certified 733 tree733 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree735 : Cert := (.first 0 ⟨7,10,11⟩ (.branch 12 1 (.branch 12 5 (.branch 12 3 (.branch 12 2 (.type 12) (.path 7 10 2 1 12 5)) (.type 12)) (.branch 12 4 (.branch 12 0 (.type 12) (.branch 12 2 (.path 2 12 4 5 0 7) (.branch 12 3 (.path 5 0 10 2 3 12) (.branch 12 9 (.branch 12 8 (.next ⟨8,4,10⟩ (.branch 13 3 (.branch 13 0 (.branch 13 2 (.branch 13 5 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.path 8 4 5 0 13 2)) (.path 2 10 0 13 12 8)) (.branch 13 5 (.path 10 0 5 13 12 8) (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 0 (.path 0 13 2 3 4 8) (.path 0 10 2 13 12 8)) (.branch 13 0 (.path 0 13 2 3 4 8) (.path 0 5 4 3 2 13))) (.branch 13 5 (.branch 13 1 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 1 2 3 4 5 13)) (.branch 13 0 (.path 2 3 4 5 0 13) (.branch 13 6 (.path 0 5 4 8 6 13) (.path 5 0 10 6 12 13))))))) (.next ⟨6,10,8⟩ (.branch 13 3 (.branch 13 0 (.path 8 6 10 0 13 3) (.path 0 10 6 12 13 3)) (.branch 13 2 (.path 3 2 13 12 6 8) (.path 3 2 10 6 12 13))))) (.path 9 7 0 1 12 4))))) (.path 1 12 6 10 4 5))) (.branch 12 2 (.branch 12 0 (.branch 12 4 (.path 7 11 1 2 12 4) (.type 12)) (.branch 12 5 (.branch 12 4 (.path 7 0 1 2 12 4) (.branch 12 3 (.path 1 0 10 4 3 12) (.branch 12 8 (.branch 12 9 (.next ⟨9,10,11⟩ (.branch 13 3 (.branch 13 0 (.branch 13 1 (.branch 13 4 (.branch 13 6 (.type 13) (.path 0 13 3 11 6 9)) (.path 1 13 3 4 10 9)) (.path 11 1 0 13 12 9)) (.path 0 10 9 12 13 3)) (.path 3 11 10 9 12 13))) (.next ⟨6,9,11⟩ (.branch 13 0 (.branch 13 3 (.path 0 13 3 11 6 9) (.path 0 13 12 6 11 3)) (.branch 13 1 (.path 0 1 13 12 6 9) (.path 0 1 11 6 12 13))))) (.path 2 12 5 0 7 8)))) (.path 5 0 1 2 12 6))) (.branch 12 0 (.branch 12 3 (.branch 12 4 (.path 2 1 11 6 12 4) (.branch 12 5 (.path 1 2 10 4 5 12) (.branch 12 8 (.branch 12 9 (.next ⟨0,7,10⟩ (.branch 13 1 (.branch 13 5 (.branch 13 2 (.branch 13 4 (.branch 13 6 (.type 13) (.path 6 7 0 1 13 4)) (.path 1 13 5 4 10 7)) (.path 7 10 2 1 13 5)) (.branch 13 4 (.branch 13 2 (.path 2 13 4 5 0 7) (.path 7 10 2 1 13 12)) (.branch 13 3 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 3 4 5 0 1 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 6 (.branch 13 4 (.path 7 0 1 2 13 4) (.path 7 10 4 5 13 12)) (.path 6 7 0 1 2 13)) (.branch 13 4 (.path 7 0 1 2 13 4) (.path 4 5 0 1 2 13))) (.branch 13 5 (.branch 13 6 (.path 2 1 0 5 13 6) (.path 1 2 10 6 12 13)) (.branch 13 4 (.path 2 1 0 5 4 13) (.branch 13 6 (.path 2 1 0 7 6 13) (.path 1 2 10 6 12 13))))))) (.next ⟨0,7,10⟩ (.branch 13 1 (.branch 13 5 (.branch 13 2 (.branch 13 4 (.branch 13 6 (.type 13) (.path 6 7 0 1 13 4)) (.path 1 13 5 4 10 7)) (.path 7 10 2 1 13 5)) (.branch 13 4 (.branch 13 9 (.branch 13 2 (.path 2 13 4 5 0 7) (.path 7 10 2 1 13 12)) (.path 9 7 0 1 13 4)) (.branch 13 3 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 3 4 5 0 1 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 4 (.path 7 0 1 2 13 4) (.path 7 10 4 5 13 12)) (.branch 13 4 (.path 7 0 1 2 13 4) (.path 4 5 0 1 2 13))) (.branch 13 5 (.branch 13 3 (.branch 13 6 (.path 0 1 2 3 13 6) (.path 3 13 5 0 10 6)) (.path 3 2 1 0 5 13)) (.branch 13 4 (.path 2 1 0 5 4 13) (.branch 13 6 (.path 2 1 0 7 6 13) (.path 1 2 10 6 12 13)))))))) (.branch 12 9 (.next ⟨0,7,10⟩ (.branch 13 1 (.branch 13 4 (.branch 13 2 (.branch 13 5 (.branch 13 8 (.branch 13 6 (.type 13) (.path 6 7 0 1 13 4)) (.path 0 7 8 4 13 2)) (.path 2 13 4 5 0 7)) (.path 7 10 2 1 13 12)) (.branch 13 5 (.path 1 13 5 4 10 7) (.branch 13 3 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 3 4 5 0 1 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 8 (.branch 13 4 (.path 7 0 1 2 13 4) (.path 7 10 4 5 13 12)) (.path 2 13 5 0 7 8)) (.branch 13 4 (.path 7 0 1 2 13 4) (.path 4 5 0 1 2 13))) (.branch 13 5 (.branch 13 3 (.branch 13 6 (.path 0 1 2 3 13 6) (.path 3 13 5 0 10 6)) (.path 3 2 1 0 5 13)) (.branch 13 4 (.path 2 1 0 5 4 13) (.branch 13 6 (.path 2 1 0 7 6 13) (.path 1 2 10 6 12 13))))))) (.path 9 8 1 0 12 3))))) (.path 3 2 1 0 12 6)) (.path 2 1 0 7 6 12)))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert735 : Prohibits 735 :=
  certified 735 tree735 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree748 : Cert := (.first 0 ⟨7,5,11⟩ (.branch 12 0 (.branch 12 2 (.branch 12 4 (.path 2 12 4 5 11 7) (.path 2 12 6 11 5 4)) (.branch 12 3 (.branch 12 9 (.path 11 7 0 12 9 2) (.branch 12 1 (.type 12) (.branch 12 4 (.path 9 2 1 0 12 4) (.branch 12 8 (.path 2 9 5 0 12 8) (.path 4 8 11 7 0 12))))) (.path 2 3 11 5 0 12))) (.branch 12 4 (.branch 12 1 (.branch 12 2 (.path 2 12 4 5 0 7) (.branch 12 3 (.type 12) (.branch 12 9 (.path 3 7 0 1 12 9) (.branch 12 8 (.path 9 2 3 11 8 12) (.path 0 7 11 8 4 12))))) (.path 1 0 5 4 12 6)) (.path 4 5 0 7 6 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert748 : Prohibits 748 :=
  certified 748 tree748 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree749 : Cert := (.path 2 9 5 0 7 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert749 : Prohibits 749 :=
  certified 749 tree749 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree750 : Cert := (.path 1 8 4 3 7 9)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert750 : Prohibits 750 :=
  certified 750 tree750 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree751 : Cert := (.first 1 ⟨8,0,10⟩ (.branch 12 1 (.branch 12 5 (.branch 12 3 (.path 3 12 5 0 10 8) (.type 12)) (.branch 12 4 (.branch 12 2 (.type 12) (.branch 12 3 (.path 5 0 10 2 3 12) (.branch 12 9 (.branch 12 11 (.branch 12 7 (.next ⟨4,10,8⟩ (.branch 13 3 (.branch 13 5 (.branch 13 1 (.branch 13 6 (.branch 13 2 (.type 13) (.path 8 10 2 3 13 5)) (.path 1 13 3 4 10 6)) (.path 3 13 12 1 8 10)) (.branch 13 0 (.branch 13 6 (.branch 13 1 (.path 1 13 6 10 4 5) (.path 3 13 12 1 8 10)) (.path 0 13 3 4 8 6)) (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 6 (.branch 13 1 (.path 1 13 6 10 4 3) (.path 5 13 12 1 8 10)) (.path 6 8 4 3 2 13)) (.branch 13 0 (.path 0 13 2 3 4 8) (.path 0 5 4 3 2 13))) (.branch 13 5 (.branch 13 1 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 1 2 3 4 5 13)) (.branch 13 6 (.path 2 3 4 8 6 13) (.path 3 2 10 6 12 13)))))) (.next ⟨4,10,8⟩ (.branch 13 3 (.branch 13 5 (.branch 13 1 (.branch 13 6 (.branch 13 2 (.type 13) (.path 8 10 2 3 13 5)) (.path 1 13 3 4 10 6)) (.path 3 13 12 1 8 10)) (.branch 13 0 (.branch 13 6 (.branch 13 1 (.path 1 13 6 10 4 5) (.path 3 13 12 1 8 10)) (.path 0 13 3 4 8 6)) (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 7 (.branch 13 6 (.branch 13 0 (.path 0 13 2 3 4 8) (.path 8 10 0 5 13 12)) (.path 6 8 4 3 2 13)) (.path 8 7 3 2 13 5)) (.branch 13 0 (.path 0 13 2 3 4 8) (.path 0 5 4 3 2 13))) (.branch 13 1 (.branch 13 5 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 5 4 3 2 1 13)) (.branch 13 5 (.path 1 2 3 4 5 13) (.branch 13 0 (.path 4 3 2 1 0 13) (.branch 13 6 (.path 5 0 1 8 6 13) (.path 5 0 10 6 12 13))))))))) (.path 8 11 3 2 9 12)) (.path 5 9 10 8 1 12)))) (.path 4 5 0 1 12 6))) (.branch 12 5 (.branch 12 2 (.branch 12 3 (.path 3 12 5 0 1 8) (.branch 12 4 (.type 12) (.branch 12 7 (.branch 12 9 (.branch 12 11 (.next ⟨4,5,9⟩ (.branch 13 3 (.branch 13 1 (.path 1 13 3 4 5 9) (.branch 13 0 (.branch 13 8 (.branch 13 2 (.branch 13 6 (.type 13) (.path 6 9 5 0 13 3)) (.path 2 9 5 0 13 8)) (.path 4 8 1 0 13 12)) (.path 1 0 5 4 3 13))) (.branch 13 1 (.path 1 13 12 5 4 3) (.branch 13 0 (.branch 13 2 (.branch 13 8 (.path 3 4 8 13 12 9) (.path 3 4 8 1 0 13)) (.path 4 3 2 1 0 13)) (.branch 13 2 (.path 4 5 0 1 2 13) (.branch 13 6 (.path 0 1 2 9 6 13) (.branch 13 8 (.path 9 5 0 1 8 13) (.path 8 1 0 5 12 13)))))))) (.next ⟨4,5,9⟩ (.branch 13 3 (.branch 13 1 (.path 1 13 3 4 5 9) (.branch 13 0 (.branch 13 8 (.branch 13 2 (.branch 13 6 (.type 13) (.path 6 9 5 0 13 3)) (.path 2 9 5 0 13 8)) (.path 4 8 1 0 13 12)) (.path 1 0 5 4 3 13))) (.branch 13 1 (.path 1 13 12 5 4 3) (.branch 13 0 (.branch 13 2 (.branch 13 8 (.path 3 4 8 13 12 9) (.path 3 4 8 1 0 13)) (.path 4 3 2 1 0 13)) (.branch 13 2 (.path 4 5 0 1 2 13) (.branch 13 8 (.path 9 5 0 1 8 13) (.path 8 1 0 5 12 13)))))))) (.path 1 8 10 9 5 12)) (.path 2 12 5 0 7 8)))) (.path 2 1 0 5 12 6)) (.path 5 0 1 8 6 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert751 : Prohibits 751 :=
  certified 751 tree751 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree766 : Cert := (.first 0 ⟨7,10,11⟩ (.branch 12 3 (.branch 12 0 (.branch 12 4 (.type 12) (.branch 12 5 (.type 12) (.branch 12 1 (.path 1 12 6 10 4 5) (.branch 12 2 (.path 4 5 11 1 2 12) (.branch 12 8 (.branch 12 9 (.next ⟨0,7,10⟩ (.branch 13 1 (.branch 13 5 (.branch 13 3 (.branch 13 4 (.branch 13 6 (.type 13) (.path 6 10 0 1 13 3)) (.path 1 13 5 4 10 7)) (.path 1 13 12 3 7 10)) (.branch 13 4 (.branch 13 6 (.branch 13 2 (.path 2 13 4 5 0 7) (.path 7 10 2 1 13 12)) (.path 6 7 0 1 13 4)) (.branch 13 3 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 3 4 5 0 1 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 6 (.branch 13 3 (.path 1 0 10 6 13 3) (.path 5 13 12 3 7 10)) (.path 6 7 0 1 2 13)) (.branch 13 4 (.path 7 0 1 2 13 4) (.path 4 5 0 1 2 13))) (.branch 13 5 (.branch 13 3 (.branch 13 6 (.path 0 1 2 3 13 6) (.path 3 13 5 0 10 6)) (.path 3 2 1 0 5 13)) (.branch 13 4 (.path 2 1 0 5 4 13) (.branch 13 3 (.path 5 0 1 2 3 13) (.branch 13 6 (.path 2 1 0 7 6 13) (.path 1 2 10 6 12 13)))))))) (.next ⟨0,7,10⟩ (.branch 13 1 (.branch 13 5 (.branch 13 3 (.branch 13 2 (.branch 13 6 (.type 13) (.path 6 10 0 1 13 3)) (.path 7 10 2 1 13 5)) (.path 1 13 12 3 7 10)) (.branch 13 4 (.branch 13 9 (.branch 13 6 (.branch 13 2 (.path 2 13 4 5 0 7) (.path 7 10 2 1 13 12)) (.path 6 7 0 1 13 4)) (.path 9 7 0 1 13 4)) (.branch 13 3 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 3 4 5 0 1 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 6 (.branch 13 3 (.path 1 0 10 6 13 3) (.path 5 13 12 3 7 10)) (.path 6 7 0 1 2 13)) (.branch 13 4 (.path 7 0 1 2 13 4) (.path 4 5 0 1 2 13))) (.branch 13 5 (.branch 13 3 (.branch 13 6 (.path 0 1 2 3 13 6) (.path 3 13 5 0 10 6)) (.path 3 2 1 0 5 13)) (.branch 13 4 (.path 2 1 0 5 4 13) (.branch 13 3 (.path 5 0 1 2 3 13) (.branch 13 6 (.path 2 1 0 7 6 13) (.path 1 2 10 6 12 13))))))))) (.path 4 8 11 7 0 12)))))) (.branch 12 1 (.branch 12 5 (.branch 12 4 (.type 12) (.path 1 12 5 4 10 7)) (.path 3 12 6 10 0 5)) (.path 1 0 10 6 12 3))) (.branch 12 4 (.branch 12 2 (.branch 12 0 (.branch 12 1 (.type 12) (.path 7 11 1 2 12 4)) (.type 12)) (.branch 12 1 (.branch 12 5 (.path 7 3 2 1 12 5) (.branch 12 0 (.path 2 3 11 5 0 12) (.branch 12 9 (.branch 12 8 (.next ⟨0,8,1⟩ (.branch 13 5 (.branch 13 3 (.path 3 13 5 0 1 8) (.branch 13 2 (.branch 13 7 (.branch 13 4 (.branch 13 6 (.type 13) (.path 6 8 1 0 5 13)) (.path 4 8 1 0 7 13)) (.path 3 7 0 1 12 13)) (.path 3 2 1 0 5 13))) (.branch 13 3 (.path 3 13 12 1 0 5) (.branch 13 2 (.branch 13 4 (.branch 13 7 (.path 5 0 7 13 12 8) (.path 7 0 1 2 13 4)) (.path 4 5 0 1 2 13)) (.branch 13 4 (.path 0 1 2 3 4 13) (.branch 13 6 (.path 5 0 1 8 6 13) (.branch 13 7 (.path 4 8 1 0 7 13) (.path 3 7 0 1 12 13)))))))) (.path 0 7 11 8 4 12)) (.path 9 7 0 1 12 4)))) (.path 1 2 3 4 12 6))) (.branch 12 2 (.branch 12 0 (.path 0 12 6 11 3 4) (.branch 12 5 (.branch 12 1 (.path 4 3 7 0 1 12) (.branch 12 8 (.path 3 7 0 1 8 12) (.branch 12 9 (.next ⟨9,10,11⟩ (.branch 13 1 (.branch 13 3 (.branch 13 0 (.branch 13 4 (.branch 13 6 (.type 13) (.path 0 13 3 11 6 9)) (.path 1 13 3 4 10 9)) (.path 9 10 0 1 13 3)) (.path 3 11 1 13 12 9)) (.path 1 11 10 9 12 13))) (.next ⟨6,9,11⟩ (.branch 13 1 (.branch 13 3 (.branch 13 0 (.path 0 13 3 11 6 9) (.path 0 1 13 12 6 9)) (.branch 13 4 (.path 9 6 11 1 13 4) (.path 4 3 11 1 13 12))) (.branch 13 0 (.path 9 6 11 1 0 13) (.path 0 1 11 6 12 13))))))) (.path 0 5 4 3 2 12))) (.type 12)))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert766 : Prohibits 766 :=
  certified 766 tree766 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree767 : Cert := (.first 2 ⟨11,7,1⟩ (.branch 12 0 (.branch 12 2 (.branch 12 4 (.path 7 11 1 2 12 4) (.type 12)) (.branch 12 3 (.branch 12 4 (.path 2 1 11 6 12 4) (.branch 12 5 (.type 12) (.branch 12 8 (.branch 12 9 (.branch 12 10 (.next ⟨3,7,11⟩ (.branch 13 4 (.branch 13 2 (.branch 13 0 (.branch 13 6 (.branch 13 1 (.type 13) (.path 7 11 1 2 13 4)) (.path 0 13 2 3 11 6)) (.path 2 13 12 0 7 11)) (.branch 13 1 (.branch 13 6 (.branch 13 5 (.path 7 3 2 1 13 5) (.path 7 11 5 4 13 12)) (.path 6 7 3 2 1 13)) (.branch 13 0 (.branch 13 6 (.path 3 2 1 0 13 6) (.path 6 11 1 0 13 4)) (.path 0 1 2 3 4 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 6 (.branch 13 1 (.path 1 13 5 4 3 7) (.path 7 11 1 2 13 12)) (.path 6 7 3 2 13 5)) (.branch 13 0 (.branch 13 6 (.path 3 4 5 0 13 6) (.path 0 13 2 3 11 6)) (.path 0 5 4 3 2 13))) (.branch 13 1 (.branch 13 5 (.path 7 3 2 1 13 5) (.path 5 4 3 2 1 13)) (.branch 13 6 (.path 1 2 3 7 6 13) (.path 2 1 11 6 12 13)))))) (.next ⟨3,7,11⟩ (.branch 13 4 (.branch 13 2 (.branch 13 1 (.branch 13 5 (.branch 13 6 (.type 13) (.path 1 13 4 3 7 6)) (.path 2 13 4 5 11 7)) (.path 7 11 1 2 13 4)) (.branch 13 1 (.branch 13 6 (.branch 13 5 (.path 7 3 2 1 13 5) (.path 7 11 5 4 13 12)) (.path 6 7 3 2 1 13)) (.branch 13 6 (.path 1 2 3 4 13 6) (.path 2 1 11 6 12 13)))) (.branch 13 5 (.branch 13 2 (.branch 13 1 (.path 1 13 5 4 3 7) (.path 7 11 1 2 13 12)) (.branch 13 1 (.path 7 3 2 1 13 5) (.path 1 2 3 4 5 13))) (.branch 13 2 (.branch 13 0 (.branch 13 6 (.path 3 4 5 0 13 6) (.path 0 13 2 3 11 6)) (.path 0 5 4 3 2 13)) (.branch 13 1 (.path 5 4 3 2 1 13) (.branch 13 6 (.path 1 2 3 7 6 13) (.path 2 1 11 6 12 13)))))))) (.branch 12 10 (.next ⟨3,7,11⟩ (.branch 13 2 (.branch 13 4 (.branch 13 1 (.branch 13 5 (.branch 13 9 (.branch 13 6 (.type 13) (.path 1 13 4 3 7 6)) (.path 1 13 4 3 7 9)) (.path 2 13 4 5 11 7)) (.path 7 11 1 2 13 4)) (.branch 13 5 (.branch 13 1 (.path 1 13 5 4 3 7) (.path 7 11 1 2 13 12)) (.branch 13 0 (.branch 13 6 (.path 3 4 5 0 13 6) (.path 0 13 2 3 11 6)) (.path 0 5 4 3 2 13)))) (.branch 13 1 (.branch 13 4 (.branch 13 9 (.branch 13 6 (.branch 13 5 (.path 7 3 2 1 13 5) (.path 7 11 5 4 13 12)) (.path 6 7 3 2 1 13)) (.path 7 9 2 1 13 4)) (.branch 13 5 (.path 7 3 2 1 13 5) (.path 5 4 3 2 1 13))) (.branch 13 4 (.branch 13 0 (.branch 13 6 (.path 3 2 1 0 13 6) (.path 6 11 1 0 13 4)) (.path 0 1 2 3 4 13)) (.branch 13 5 (.path 1 2 3 4 5 13) (.branch 13 6 (.path 1 2 3 7 6 13) (.path 2 1 11 6 12 13))))))) (.next ⟨3,7,11⟩ (.branch 13 2 (.branch 13 4 (.branch 13 1 (.branch 13 5 (.branch 13 9 (.branch 13 6 (.type 13) (.path 1 13 4 3 7 6)) (.path 1 13 4 3 7 9)) (.path 2 13 4 5 11 7)) (.path 7 11 1 2 13 4)) (.branch 13 5 (.branch 13 1 (.path 1 13 5 4 3 7) (.path 7 11 1 2 13 12)) (.branch 13 0 (.branch 13 6 (.path 3 4 5 0 13 6) (.path 0 13 2 3 11 6)) (.path 0 5 4 3 2 13)))) (.branch 13 1 (.branch 13 4 (.branch 13 9 (.branch 13 5 (.path 7 3 2 1 13 5) (.path 7 11 5 4 13 12)) (.path 7 9 2 1 13 4)) (.branch 13 5 (.path 7 3 2 1 13 5) (.path 5 4 3 2 1 13))) (.branch 13 4 (.branch 13 0 (.branch 13 9 (.path 3 11 1 0 13 9) (.path 9 2 1 0 13 4)) (.path 0 1 2 3 4 13)) (.branch 13 5 (.path 1 2 3 4 5 13) (.branch 13 6 (.path 1 2 3 7 6 13) (.path 2 1 11 6 12 13))))))))) (.branch 12 9 (.branch 12 10 (.next ⟨3,7,11⟩ (.branch 13 4 (.branch 13 1 (.branch 13 2 (.branch 13 0 (.branch 13 6 (.type 13) (.path 0 13 2 3 11 6)) (.path 2 13 12 0 7 11)) (.branch 13 6 (.branch 13 5 (.path 7 3 2 1 13 5) (.path 7 11 5 4 13 12)) (.path 6 7 3 2 1 13))) (.branch 13 2 (.path 7 11 1 2 13 4) (.branch 13 0 (.branch 13 6 (.path 3 2 1 0 13 6) (.path 6 11 1 0 13 4)) (.path 0 1 2 3 4 13)))) (.branch 13 5 (.branch 13 2 (.branch 13 1 (.path 1 13 5 4 3 7) (.path 7 11 1 2 13 12)) (.branch 13 1 (.path 7 3 2 1 13 5) (.path 1 2 3 4 5 13))) (.branch 13 2 (.branch 13 0 (.branch 13 6 (.path 3 4 5 0 13 6) (.path 0 13 2 3 11 6)) (.path 0 5 4 3 2 13)) (.branch 13 1 (.path 5 4 3 2 1 13) (.branch 13 6 (.path 1 2 3 7 6 13) (.path 2 1 11 6 12 13))))))) (.next ⟨3,7,11⟩ (.branch 13 4 (.branch 13 1 (.branch 13 2 (.branch 13 5 (.branch 13 6 (.type 13) (.path 1 13 4 3 7 6)) (.path 2 13 4 5 11 7)) (.branch 13 5 (.path 7 3 2 1 13 5) (.path 7 11 5 4 13 12))) (.branch 13 2 (.path 7 11 1 2 13 4) (.branch 13 6 (.path 1 2 3 4 13 6) (.path 2 1 11 6 12 13)))) (.branch 13 5 (.branch 13 1 (.path 1 13 5 4 3 7) (.branch 13 2 (.path 7 11 1 2 13 12) (.path 1 2 3 4 5 13))) (.branch 13 1 (.path 1 13 12 3 4 5) (.branch 13 2 (.path 4 5 11 1 2 13) (.branch 13 6 (.path 1 2 3 7 6 13) (.path 2 1 11 6 12 13)))))))) (.path 9 8 1 0 12 3))))) (.path 3 2 1 0 12 6))) (.branch 12 2 (.branch 12 5 (.branch 12 4 (.path 7 0 1 2 12 4) (.branch 12 3 (.type 12) (.branch 12 8 (.branch 12 9 (.branch 12 10 (.next ⟨5,9,11⟩ (.branch 13 0 (.branch 13 3 (.branch 13 1 (.branch 13 4 (.branch 13 6 (.type 13) (.path 6 9 5 0 13 3)) (.path 1 13 3 4 5 9)) (.path 11 1 0 13 12 9)) (.branch 13 4 (.path 11 3 4 13 12 9) (.branch 13 2 (.branch 13 6 (.path 3 4 5 0 13 6) (.path 0 13 2 3 11 6)) (.path 2 3 4 5 0 13)))) (.branch 13 1 (.branch 13 4 (.branch 13 7 (.branch 13 6 (.branch 13 3 (.path 9 5 0 1 13 3) (.path 3 11 1 13 12 9)) (.path 6 9 5 0 1 13)) (.path 9 7 0 1 13 4)) (.branch 13 3 (.path 9 5 0 1 13 3) (.path 3 4 5 0 1 13))) (.branch 13 4 (.branch 13 2 (.branch 13 6 (.path 5 0 1 2 13 6) (.path 0 1 11 6 12 13)) (.path 2 1 0 5 4 13)) (.branch 13 3 (.path 1 0 5 4 3 13) (.branch 13 6 (.path 1 0 5 9 6 13) (.path 0 1 11 6 12 13))))))) (.next ⟨5,9,11⟩ (.branch 13 0 (.branch 13 3 (.branch 13 1 (.branch 13 4 (.branch 13 6 (.type 13) (.path 6 9 5 0 13 3)) (.path 1 13 3 4 5 9)) (.path 11 1 0 13 12 9)) (.branch 13 4 (.path 11 3 4 13 12 9) (.branch 13 2 (.branch 13 6 (.path 3 4 5 0 13 6) (.path 0 13 2 3 11 6)) (.path 2 3 4 5 0 13)))) (.branch 13 1 (.branch 13 4 (.branch 13 3 (.path 9 5 0 1 13 3) (.path 3 11 1 13 12 9)) (.branch 13 3 (.path 9 5 0 1 13 3) (.path 3 4 5 0 1 13))) (.branch 13 4 (.branch 13 2 (.branch 13 6 (.path 5 0 1 2 13 6) (.path 0 1 11 6 12 13)) (.path 2 1 0 5 4 13)) (.branch 13 3 (.path 1 0 5 4 3 13) (.branch 13 6 (.path 1 0 5 9 6 13) (.path 0 1 11 6 12 13)))))))) (.next ⟨6,9,11⟩ (.branch 13 0 (.branch 13 3 (.path 0 13 3 11 6 9) (.path 0 13 12 6 11 3)) (.branch 13 1 (.path 0 1 13 12 6 9) (.path 0 1 11 6 12 13))))) (.path 2 12 5 0 7 8)))) (.path 5 0 1 2 12 6)) (.path 2 1 0 7 6 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert767 : Prohibits 767 :=
  certified 767 tree767 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree1004 : Cert := (.first 0 ⟨7,10,11⟩ (.branch 12 0 (.branch 12 3 (.branch 12 1 (.type 12) (.branch 12 2 (.type 12) (.branch 12 4 (.path 2 1 11 6 12 4) (.branch 12 5 (.path 1 2 10 4 5 12) (.branch 12 8 (.branch 12 9 (.next ⟨0,7,10⟩ (.branch 13 1 (.branch 13 5 (.branch 13 3 (.branch 13 6 (.branch 13 2 (.type 13) (.path 7 10 2 1 13 5)) (.path 6 10 0 1 13 3)) (.path 1 13 12 3 7 10)) (.branch 13 4 (.branch 13 6 (.branch 13 3 (.path 3 13 6 10 0 5) (.path 1 13 12 3 7 10)) (.path 6 7 0 1 13 4)) (.branch 13 3 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 3 4 5 0 1 13)))) (.branch 13 5 (.branch 13 2 (.branch 13 6 (.branch 13 3 (.path 1 0 10 6 13 3) (.path 5 13 12 3 7 10)) (.path 6 7 0 1 2 13)) (.branch 13 3 (.branch 13 6 (.path 0 1 2 3 13 6) (.path 3 13 5 0 10 6)) (.path 3 2 1 0 5 13))) (.branch 13 2 (.branch 13 4 (.path 7 0 1 2 13 4) (.path 4 5 0 1 2 13)) (.branch 13 4 (.path 2 1 0 5 4 13) (.branch 13 3 (.path 5 0 1 2 3 13) (.branch 13 6 (.path 2 1 0 7 6 13) (.path 1 2 10 6 12 13)))))))) (.path 2 9 5 0 12 8)) (.path 4 8 11 7 0 12)))))) (.branch 12 2 (.branch 12 4 (.branch 12 8 (.branch 12 5 (.path 3 7 10 8 12 5) (.path 2 12 4 5 11 7)) (.path 0 12 2 3 11 8)) (.path 0 12 6 11 3 4)) (.path 0 12 6 11 3 2))) (.branch 12 1 (.branch 12 5 (.branch 12 3 (.branch 12 8 (.branch 12 2 (.path 0 7 11 8 12 2) (.path 7 10 2 1 12 5)) (.path 3 12 5 0 10 8)) (.type 12)) (.branch 12 3 (.path 3 12 6 10 0 5) (.branch 12 4 (.branch 12 2 (.path 5 0 7 3 2 12) (.branch 12 9 (.path 3 7 0 1 12 9) (.branch 12 8 (.next ⟨0,8,1⟩ (.branch 13 5 (.branch 13 2 (.branch 13 7 (.branch 13 6 (.branch 13 4 (.type 13) (.path 4 8 1 0 7 13)) (.path 6 8 1 0 5 13)) (.path 7 0 5 13 12 8)) (.branch 13 3 (.path 3 13 5 0 1 8) (.path 3 2 1 0 5 13))) (.branch 13 2 (.branch 13 7 (.path 5 0 7 13 12 8) (.branch 13 6 (.path 5 0 1 2 13 6) (.path 6 7 0 1 2 13))) (.branch 13 9 (.path 8 1 0 5 9 13) (.path 9 5 0 1 12 13))))) (.path 0 7 11 8 4 12)))) (.path 3 4 5 0 1 12)))) (.branch 12 2 (.branch 12 5 (.branch 12 3 (.path 1 0 10 6 12 3) (.branch 12 4 (.path 7 0 1 2 12 4) (.branch 12 8 (.path 3 7 0 1 8 12) (.branch 12 9 (.next ⟨0,9,5⟩ (.branch 13 1 (.branch 13 4 (.branch 13 7 (.branch 13 6 (.branch 13 2 (.type 13) (.path 2 9 5 0 7 13)) (.path 6 9 5 0 1 13)) (.path 7 0 1 13 12 9)) (.branch 13 3 (.path 9 5 0 1 13 3) (.path 3 4 5 0 1 13))) (.branch 13 4 (.branch 13 7 (.path 1 0 7 13 12 9) (.branch 13 6 (.path 1 0 5 4 13 6) (.path 1 0 7 6 12 13))) (.branch 13 8 (.path 9 5 0 1 8 13) (.path 8 1 0 5 12 13))))) (.path 0 7 11 9 2 12))))) (.path 5 0 1 2 12 6)) (.path 2 1 0 7 6 12)))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert1004 : Prohibits 1004 :=
  certified 1004 tree1004 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree1005 : Cert := (.path 2 9 5 0 7 8)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert1005 : Prohibits 1005 :=
  certified 1005 tree1005 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree1007 : Cert := (.first 1 ⟨8,0,10⟩ (.branch 12 1 (.branch 12 5 (.branch 12 3 (.path 3 12 5 0 10 8) (.type 12)) (.branch 12 4 (.branch 12 3 (.path 3 12 6 10 0 5) (.branch 12 2 (.type 12) (.branch 12 9 (.branch 12 7 (.branch 12 11 (.next ⟨4,10,8⟩ (.branch 13 5 (.branch 13 3 (.branch 13 1 (.branch 13 6 (.branch 13 2 (.type 13) (.path 8 10 2 3 13 5)) (.path 1 13 3 4 10 6)) (.path 3 13 12 1 8 10)) (.branch 13 2 (.branch 13 6 (.branch 13 1 (.path 1 13 6 10 4 3) (.path 5 13 12 1 8 10)) (.path 6 8 4 3 2 13)) (.branch 13 1 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 1 2 3 4 5 13)))) (.branch 13 3 (.branch 13 0 (.branch 13 6 (.branch 13 1 (.path 1 13 6 10 4 5) (.path 3 13 12 1 8 10)) (.path 0 13 3 4 8 6)) (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13))) (.branch 13 2 (.branch 13 0 (.path 0 13 2 3 4 8) (.path 0 5 4 3 2 13)) (.branch 13 6 (.path 2 3 4 8 6 13) (.path 3 2 10 6 12 13)))))) (.next ⟨4,10,8⟩ (.branch 13 5 (.branch 13 3 (.branch 13 1 (.branch 13 6 (.branch 13 2 (.type 13) (.path 8 10 2 3 13 5)) (.path 1 13 3 4 10 6)) (.path 3 13 12 1 8 10)) (.branch 13 2 (.branch 13 6 (.branch 13 0 (.path 0 13 2 3 4 8) (.path 8 10 0 5 13 12)) (.path 6 8 4 3 2 13)) (.branch 13 1 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 1 2 3 4 5 13)))) (.branch 13 0 (.branch 13 3 (.branch 13 6 (.branch 13 1 (.path 1 13 6 10 4 5) (.path 3 13 12 1 8 10)) (.path 0 13 3 4 8 6)) (.branch 13 2 (.path 0 13 2 3 4 8) (.path 2 3 4 5 0 13))) (.branch 13 3 (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)) (.branch 13 2 (.path 0 5 4 3 2 13) (.branch 13 1 (.path 3 4 5 0 1 13) (.branch 13 6 (.path 5 0 1 8 6 13) (.path 5 0 10 6 12 13))))))))) (.branch 12 11 (.next ⟨4,10,8⟩ (.branch 13 3 (.branch 13 5 (.branch 13 1 (.branch 13 6 (.branch 13 0 (.type 13) (.path 3 13 5 0 10 8)) (.path 1 13 3 4 10 6)) (.path 3 13 12 1 8 10)) (.branch 13 0 (.branch 13 6 (.branch 13 1 (.path 1 13 6 10 4 5) (.path 3 13 12 1 8 10)) (.path 0 13 3 4 8 6)) (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 7 (.branch 13 6 (.branch 13 0 (.path 0 13 2 3 4 8) (.path 8 10 0 5 13 12)) (.path 6 8 4 3 2 13)) (.path 8 7 3 2 13 5)) (.branch 13 0 (.path 0 13 2 3 4 8) (.path 0 5 4 3 2 13))) (.branch 13 1 (.branch 13 5 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 5 4 3 2 1 13)) (.branch 13 5 (.path 1 2 3 4 5 13) (.branch 13 0 (.path 4 3 2 1 0 13) (.branch 13 6 (.path 5 0 1 8 6 13) (.path 5 0 10 6 12 13)))))))) (.next ⟨4,10,8⟩ (.branch 13 3 (.branch 13 5 (.branch 13 1 (.branch 13 0 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.path 3 13 5 0 10 8)) (.path 3 13 12 1 8 10)) (.branch 13 0 (.branch 13 6 (.branch 13 1 (.path 1 13 6 10 4 5) (.path 3 13 12 1 8 10)) (.path 0 13 3 4 8 6)) (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 0 (.path 0 13 2 3 4 8) (.path 8 10 0 5 13 12)) (.branch 13 0 (.path 0 13 2 3 4 8) (.path 0 5 4 3 2 13))) (.branch 13 5 (.branch 13 1 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 1 2 3 4 5 13)) (.branch 13 0 (.path 2 3 4 5 0 13) (.branch 13 1 (.path 3 4 5 0 1 13) (.branch 13 6 (.path 5 0 1 8 6 13) (.path 5 0 10 6 12 13)))))))))) (.path 5 9 10 8 1 12)))) (.path 4 5 0 1 12 6))) (.branch 12 5 (.branch 12 2 (.branch 12 3 (.path 3 12 5 0 1 8) (.branch 12 4 (.type 12) (.branch 12 7 (.branch 12 9 (.next ⟨4,5,9⟩ (.branch 13 3 (.branch 13 1 (.path 1 13 3 4 5 9) (.branch 13 0 (.branch 13 8 (.branch 13 2 (.branch 13 6 (.type 13) (.path 6 9 5 0 13 3)) (.path 2 9 5 0 13 8)) (.path 4 8 1 0 13 12)) (.path 1 0 5 4 3 13))) (.branch 13 1 (.path 1 13 12 5 4 3) (.branch 13 0 (.branch 13 2 (.branch 13 8 (.path 3 4 8 13 12 9) (.path 3 4 8 1 0 13)) (.path 4 3 2 1 0 13)) (.branch 13 2 (.path 4 5 0 1 2 13) (.branch 13 6 (.path 0 1 2 9 6 13) (.branch 13 8 (.path 9 5 0 1 8 13) (.path 8 1 0 5 12 13)))))))) (.path 1 8 10 9 5 12)) (.path 2 12 5 0 7 8)))) (.path 2 1 0 5 12 6)) (.path 5 0 1 8 6 12))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert1007 : Prohibits 1007 :=
  certified 1007 tree1007 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

def tree1023 : Cert := (.first 3 ⟨7,8,10⟩ (.branch 12 1 (.branch 12 4 (.branch 12 5 (.type 12) (.branch 12 0 (.type 12) (.branch 12 2 (.path 2 12 4 5 0 7) (.branch 12 3 (.path 5 0 10 2 3 12) (.branch 12 9 (.branch 12 11 (.next ⟨8,4,10⟩ (.branch 13 3 (.branch 13 5 (.branch 13 1 (.branch 13 0 (.branch 13 2 (.branch 13 6 (.type 13) (.path 0 13 3 4 8 6)) (.path 8 10 2 3 13 5)) (.path 3 13 5 0 10 8)) (.path 3 13 12 1 8 10)) (.branch 13 0 (.branch 13 6 (.branch 13 2 (.path 8 4 5 0 13 2) (.path 8 10 2 3 13 12)) (.path 0 13 3 4 8 6)) (.branch 13 1 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 1 0 5 4 3 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 7 (.branch 13 6 (.branch 13 0 (.path 0 13 2 3 4 8) (.path 8 10 0 5 13 12)) (.path 6 8 4 3 2 13)) (.path 8 7 3 2 13 5)) (.branch 13 0 (.path 0 13 2 3 4 8) (.path 0 5 4 3 2 13))) (.branch 13 5 (.branch 13 1 (.branch 13 6 (.path 4 3 2 1 13 6) (.path 6 10 2 1 13 5)) (.path 1 2 3 4 5 13)) (.branch 13 0 (.path 2 3 4 5 0 13) (.branch 13 6 (.path 0 5 4 8 6 13) (.path 5 0 10 6 12 13))))))) (.next ⟨8,1,11⟩ (.branch 13 0 (.branch 13 2 (.branch 13 4 (.branch 13 3 (.branch 13 5 (.branch 13 6 (.type 13) (.path 6 8 1 0 13 3)) (.path 8 11 5 0 13 2)) (.path 0 13 2 3 11 8)) (.path 0 13 12 4 8 11)) (.branch 13 3 (.branch 13 5 (.path 8 1 2 3 13 5) (.path 8 11 5 0 13 12)) (.branch 13 4 (.branch 13 6 (.path 3 2 1 0 13 6) (.path 6 11 1 0 13 4)) (.path 4 3 2 1 0 13)))) (.branch 13 5 (.branch 13 2 (.branch 13 3 (.path 3 13 5 0 1 8) (.path 8 11 3 2 13 12)) (.branch 13 3 (.path 3 13 5 0 1 8) (.path 3 2 1 0 5 13))) (.branch 13 2 (.branch 13 4 (.branch 13 6 (.path 5 0 1 2 13 6) (.path 0 5 11 6 12 13)) (.path 4 5 0 1 2 13)) (.branch 13 3 (.path 5 0 1 2 3 13) (.branch 13 6 (.path 5 0 1 8 6 13) (.path 0 5 11 6 12 13)))))))) (.path 9 7 0 1 12 4)))))) (.branch 12 3 (.branch 12 5 (.path 1 12 5 4 10 7) (.path 1 12 6 10 4 5)) (.path 1 12 6 7 3 4))) (.branch 12 0 (.branch 12 2 (.branch 12 4 (.branch 12 5 (.path 7 8 1 2 12 5) (.branch 12 11 (.branch 12 3 (.type 12) (.branch 12 9 (.first 0 ⟨7,12,11⟩ (.branch 13 3 (.branch 13 0 (.branch 13 1 (.type 13) (.branch 13 2 (.type 13) (.branch 13 5 (.path 1 2 12 6 13 5) (.branch 13 4 (.path 2 1 11 5 4 13) (.branch 13 8 (.branch 13 9 (.branch 13 10 (.next ⟨3,11,7⟩ (.branch 14 2 (.branch 14 4 (.branch 14 0 (.branch 14 1 (.branch 14 6 (.type 14) (.path 0 14 2 3 11 6)) (.path 7 11 1 2 14 4)) (.path 2 14 13 0 7 11)) (.branch 14 5 (.branch 14 1 (.path 1 14 5 4 3 7) (.path 7 11 1 2 14 13)) (.branch 14 0 (.branch 14 6 (.path 3 4 5 0 14 6) (.path 0 14 2 3 11 6)) (.path 0 5 4 3 2 14)))) (.branch 14 1 (.branch 14 4 (.branch 14 6 (.branch 14 5 (.path 7 3 2 1 14 5) (.path 7 11 5 4 14 13)) (.path 6 7 3 2 1 14)) (.branch 14 5 (.path 7 3 2 1 14 5) (.path 5 4 3 2 1 14))) (.branch 14 4 (.branch 14 0 (.branch 14 6 (.path 3 2 1 0 14 6) (.path 6 11 1 0 14 4)) (.path 0 1 2 3 4 14)) (.branch 14 5 (.path 1 2 3 4 5 14) (.branch 14 6 (.path 1 2 3 7 6 14) (.path 2 1 11 6 13 14))))))) (.next ⟨3,11,7⟩ (.branch 14 2 (.branch 14 4 (.branch 14 1 (.branch 14 5 (.branch 14 6 (.type 14) (.path 1 14 4 3 7 6)) (.path 2 14 4 5 11 7)) (.path 7 11 1 2 14 4)) (.branch 14 5 (.branch 14 1 (.path 1 14 5 4 3 7) (.path 7 11 1 2 14 13)) (.branch 14 0 (.branch 14 6 (.path 3 4 5 0 14 6) (.path 0 14 2 3 11 6)) (.path 0 5 4 3 2 14)))) (.branch 14 1 (.branch 14 4 (.branch 14 5 (.path 7 3 2 1 14 5) (.path 7 11 5 4 14 13)) (.branch 14 5 (.path 7 3 2 1 14 5) (.path 5 4 3 2 1 14))) (.branch 14 4 (.branch 14 6 (.path 1 2 3 4 14 6) (.path 2 1 11 6 13 14)) (.branch 14 5 (.path 1 2 3 4 5 14) (.branch 14 6 (.path 1 2 3 7 6 14) (.path 2 1 11 6 13 14)))))))) (.branch 13 10 (.next ⟨3,11,7⟩ (.branch 14 2 (.branch 14 4 (.branch 14 0 (.branch 14 5 (.branch 14 1 (.branch 14 6 (.type 14) (.path 0 14 2 3 11 6)) (.path 7 11 1 2 14 4)) (.path 2 14 4 5 11 7)) (.path 2 14 13 0 7 11)) (.branch 14 5 (.branch 14 1 (.path 1 14 5 4 3 7) (.path 7 11 1 2 14 13)) (.branch 14 0 (.branch 14 6 (.path 3 4 5 0 14 6) (.path 0 14 2 3 11 6)) (.path 0 5 4 3 2 14)))) (.branch 14 1 (.branch 14 4 (.branch 14 5 (.path 7 3 2 1 14 5) (.path 7 11 5 4 14 13)) (.branch 14 5 (.path 7 3 2 1 14 5) (.path 5 4 3 2 1 14))) (.branch 14 5 (.path 1 2 3 13 14 5) (.branch 14 4 (.path 2 1 11 5 4 14) (.branch 14 6 (.path 1 2 3 7 6 14) (.path 2 1 11 6 13 14))))))) (.next ⟨3,11,7⟩ (.branch 14 2 (.branch 14 4 (.branch 14 5 (.branch 14 1 (.branch 14 6 (.type 14) (.path 1 14 4 3 7 6)) (.path 7 11 1 2 14 4)) (.path 2 14 4 5 11 7)) (.branch 14 5 (.branch 14 1 (.path 1 14 5 4 3 7) (.path 7 11 1 2 14 13)) (.branch 14 0 (.branch 14 6 (.path 3 4 5 0 14 6) (.path 0 14 2 3 11 6)) (.path 0 5 4 3 2 14)))) (.branch 14 1 (.branch 14 4 (.branch 14 5 (.path 7 3 2 1 14 5) (.path 7 11 5 4 14 13)) (.branch 14 5 (.path 7 3 2 1 14 5) (.path 5 4 3 2 1 14))) (.branch 14 5 (.path 1 2 3 13 14 5) (.branch 14 4 (.path 2 1 11 5 4 14) (.branch 14 6 (.path 1 2 3 7 6 14) (.path 2 1 11 6 13 14))))))))) (.branch 13 9 (.branch 13 10 (.next ⟨3,11,7⟩ (.branch 14 2 (.branch 14 4 (.branch 14 0 (.branch 14 1 (.branch 14 6 (.type 14) (.path 0 14 2 3 11 6)) (.path 7 11 1 2 14 4)) (.path 2 14 13 0 7 11)) (.branch 14 5 (.branch 14 8 (.branch 14 1 (.path 1 14 5 4 3 7) (.path 7 11 1 2 14 13)) (.path 8 7 3 2 14 5)) (.branch 14 0 (.branch 14 6 (.path 3 4 5 0 14 6) (.path 0 14 2 3 11 6)) (.path 0 5 4 3 2 14)))) (.branch 14 1 (.branch 14 4 (.branch 14 5 (.path 7 3 2 1 14 5) (.path 7 11 5 4 14 13)) (.branch 14 5 (.path 7 3 2 1 14 5) (.path 5 4 3 2 1 14))) (.branch 14 4 (.branch 14 0 (.branch 14 6 (.path 3 2 1 0 14 6) (.path 6 11 1 0 14 4)) (.path 0 1 2 3 4 14)) (.branch 14 5 (.path 1 2 3 4 5 14) (.branch 14 6 (.path 1 2 3 7 6 14) (.path 2 1 11 6 13 14))))))) (.next ⟨3,11,7⟩ (.branch 14 2 (.branch 14 4 (.branch 14 1 (.branch 14 5 (.branch 14 6 (.type 14) (.path 1 14 4 3 7 6)) (.path 2 14 4 5 11 7)) (.path 7 11 1 2 14 4)) (.branch 14 5 (.branch 14 1 (.path 1 14 5 4 3 7) (.path 7 11 1 2 14 13)) (.branch 14 0 (.branch 14 6 (.path 3 4 5 0 14 6) (.path 0 14 2 3 11 6)) (.path 0 5 4 3 2 14)))) (.branch 14 1 (.branch 14 4 (.branch 14 5 (.path 7 3 2 1 14 5) (.path 7 11 5 4 14 13)) (.branch 14 5 (.path 7 3 2 1 14 5) (.path 5 4 3 2 1 14))) (.branch 14 4 (.branch 14 0 (.branch 14 6 (.path 3 2 1 0 14 6) (.path 6 11 1 0 14 4)) (.path 0 1 2 3 4 14)) (.branch 14 5 (.path 1 2 3 4 5 14) (.branch 14 6 (.path 1 2 3 7 6 14) (.path 2 1 11 6 13 14)))))))) (.path 9 8 1 0 13 3))))))) (.branch 13 1 (.branch 13 5 (.branch 13 2 (.type 13) (.branch 13 8 (.path 0 12 2 3 13 8) (.branch 13 9 (.branch 13 10 (.branch 13 4 (.type 13) (.next ⟨9,2,12⟩ (.branch 14 1 (.branch 14 3 (.branch 14 5 (.branch 14 6 (.branch 14 0 (.type 14) (.path 9 12 0 1 14 3)) (.path 6 12 2 1 14 5)) (.branch 14 0 (.branch 14 4 (.branch 14 6 (.type 14) (.path 0 14 3 2 9 6)) (.path 4 5 9 2 1 14)) (.path 9 5 0 1 14 3))) (.branch 14 4 (.branch 14 0 (.path 0 14 4 3 2 9) (.path 0 12 2 3 13 14)) (.branch 14 5 (.branch 14 6 (.path 4 3 2 1 14 6) (.path 6 12 2 1 14 5)) (.path 5 4 3 2 1 14)))) (.branch 14 0 (.branch 14 4 (.path 9 2 1 0 14 4) (.path 4 12 2 1 13 14)) (.branch 14 5 (.branch 14 3 (.branch 14 6 (.path 0 1 2 3 14 6) (.path 3 14 5 0 12 6)) (.path 3 2 1 0 5 14)) (.path 2 12 0 5 13 14)))))) (.path 3 13 5 0 10 8)) (.path 9 12 0 1 13 3)))) (.path 3 13 6 12 0 5)) (.path 1 0 12 6 13 3))) (.branch 13 2 (.branch 13 4 (.branch 13 0 (.branch 13 1 (.type 13) (.path 7 11 1 2 13 4)) (.type 13)) (.branch 13 5 (.branch 13 1 (.path 1 13 5 4 3 7) (.branch 13 0 (.path 4 3 11 1 0 13) (.branch 13 8 (.branch 13 9 (.branch 13 10 (.next ⟨8,11,12⟩ (.branch 14 0 (.branch 14 4 (.branch 14 3 (.branch 14 1 (.branch 14 6 (.type 14) (.path 8 6 12 0 14 3)) (.path 1 11 12 4 14 13)) (.path 0 14 13 8 11 3)) (.branch 14 3 (.branch 14 1 (.path 4 12 11 1 14 13) (.branch 14 2 (.branch 14 5 (.branch 14 6 (.type 14) (.path 6 8 1 0 14 3)) (.path 8 4 5 0 14 2)) (.branch 14 5 (.path 8 1 2 3 14 5) (.branch 14 6 (.branch 14 7 (.path 12 2 1 8 7 14) (.path 11 7 0 14 13 2)) (.path 6 8 1 0 14 3))))) (.path 0 14 13 8 4 3))) (.path 0 12 11 8 13 14))) (.next ⟨8,11,12⟩ (.branch 14 0 (.branch 14 4 (.branch 14 3 (.branch 14 1 (.branch 14 6 (.type 14) (.path 8 6 12 0 14 3)) (.path 1 11 12 4 14 13)) (.path 0 14 13 8 11 3)) (.branch 14 3 (.branch 14 1 (.path 4 12 11 1 14 13) (.branch 14 2 (.branch 14 5 (.branch 14 6 (.type 14) (.path 6 8 1 0 14 3)) (.path 8 4 5 0 14 2)) (.branch 14 5 (.path 8 1 2 3 14 5) (.branch 14 7 (.path 12 2 1 8 7 14) (.path 11 7 0 14 13 2))))) (.path 0 14 13 8 4 3))) (.path 0 12 11 8 13 14)))) (.branch 13 10 (.next ⟨8,11,12⟩ (.branch 14 0 (.branch 14 3 (.branch 14 4 (.branch 14 1 (.branch 14 9 (.branch 14 6 (.type 14) (.path 8 6 12 0 14 3)) (.path 8 9 12 0 14 3)) (.path 1 11 12 4 14 13)) (.branch 14 1 (.path 4 12 11 1 14 13) (.branch 14 2 (.branch 14 5 (.branch 14 6 (.type 14) (.path 6 8 1 0 14 3)) (.path 8 4 5 0 14 2)) (.branch 14 5 (.path 8 1 2 3 14 5) (.branch 14 9 (.branch 14 7 (.path 12 2 1 8 7 14) (.path 11 7 0 14 13 2)) (.path 9 8 1 0 14 3)))))) (.path 0 14 13 8 11 3)) (.path 0 12 11 8 13 14))) (.next ⟨8,11,12⟩ (.branch 14 0 (.branch 14 4 (.branch 14 3 (.branch 14 1 (.branch 14 6 (.type 14) (.path 8 6 12 0 14 3)) (.path 1 11 12 4 14 13)) (.path 0 14 13 8 11 3)) (.branch 14 3 (.branch 14 1 (.path 4 12 11 1 14 13) (.branch 14 2 (.branch 14 5 (.branch 14 6 (.type 14) (.path 6 8 1 0 14 3)) (.path 8 4 5 0 14 2)) (.branch 14 5 (.path 8 1 2 3 14 5) (.branch 14 9 (.branch 14 7 (.path 12 2 1 8 7 14) (.path 11 7 0 14 13 2)) (.path 9 8 1 0 14 3))))) (.path 0 14 13 8 4 3))) (.path 0 12 11 8 13 14))))) (.path 2 13 5 0 7 8)))) (.path 5 4 3 2 13 6))) (.branch 13 1 (.branch 13 4 (.branch 13 5 (.path 7 3 2 1 13 5) (.branch 13 0 (.path 2 3 11 5 0 13) (.branch 13 9 (.branch 13 8 (.path 2 12 0 7 8 13) (.next ⟨6,12,8⟩ (.branch 14 2 (.branch 14 0 (.branch 14 3 (.path 8 6 12 0 14 3) (.path 3 2 14 13 6 8)) (.branch 14 5 (.path 8 6 12 0 5 14) (.path 5 0 12 2 14 13))) (.branch 14 3 (.path 8 6 12 2 3 14) (.path 3 2 12 6 13 14))))) (.path 9 7 0 1 13 4)))) (.path 4 3 2 1 13 6)) (.path 1 2 3 7 6 13))))) (.first 1 ⟨10,11,12⟩ (.branch 13 0 (.branch 13 2 (.branch 13 4 (.branch 13 1 (.type 13) (.branch 13 3 (.type 13) (.branch 13 5 (.type 13) (.branch 13 7 (.branch 13 8 (.branch 13 9 (.next ⟨7,3,11⟩ (.branch 14 2 (.branch 14 4 (.branch 14 0 (.branch 14 6 (.branch 14 1 (.type 14) (.path 7 11 1 2 14 4)) (.path 0 14 2 3 11 6)) (.branch 14 1 (.branch 14 5 (.branch 14 6 (.type 14) (.path 6 7 0 1 14 4)) (.path 5 0 7 3 2 14)) (.path 7 0 1 2 14 4))) (.branch 14 5 (.branch 14 1 (.path 1 14 5 4 3 7) (.path 1 11 3 4 13 14)) (.branch 14 0 (.branch 14 6 (.path 3 4 5 0 14 6) (.path 0 14 2 3 11 6)) (.path 0 5 4 3 2 14)))) (.branch 14 1 (.branch 14 4 (.branch 14 5 (.path 7 3 2 1 14 5) (.path 5 11 3 2 13 14)) (.branch 14 5 (.path 7 3 2 1 14 5) (.path 5 4 3 2 1 14))) (.branch 14 0 (.branch 14 4 (.branch 14 6 (.path 3 2 1 0 14 6) (.path 6 11 1 0 14 4)) (.path 4 3 2 1 0 14)) (.path 3 11 1 0 13 14))))) (.path 9 11 1 0 13 4)) (.path 0 13 2 3 11 8)) (.path 7 11 1 2 13 4))))) (.type 13)) (.branch 13 3 (.branch 13 1 (.type 13) (.branch 13 5 (.path 1 2 10 6 13 5) (.branch 13 4 (.path 2 1 11 5 4 13) (.branch 13 8 (.branch 13 7 (.branch 13 9 (.next ⟨0,7,12⟩ (.branch 14 2 (.branch 14 4 (.branch 14 1 (.branch 14 5 (.branch 14 6 (.type 14) (.path 6 7 0 1 14 4)) (.path 2 14 4 5 0 7)) (.path 7 0 1 2 14 4)) (.path 4 12 2 14 13 7)) (.branch 14 1 (.path 12 2 1 14 13 7) (.branch 14 5 (.branch 14 6 (.path 2 1 0 5 14 6) (.path 1 2 12 6 13 14)) (.branch 14 4 (.path 2 1 0 5 4 14) (.branch 14 6 (.path 2 1 0 7 6 14) (.path 1 2 12 6 13 14))))))) (.path 4 12 2 9 7 13)) (.branch 13 9 (.next ⟨6,7,12⟩ (.branch 14 2 (.branch 14 4 (.branch 14 0 (.branch 14 11 (.branch 14 1 (.path 1 14 4 12 6 7) (.path 1 2 14 13 6 7)) (.path 7 11 12 2 14 13)) (.branch 14 1 (.path 6 7 0 1 14 4) (.path 7 0 1 2 14 4))) (.branch 14 5 (.path 7 6 12 2 14 5) (.path 5 4 12 2 14 13))) (.branch 14 1 (.path 7 6 12 2 1 14) (.path 1 2 12 6 13 14)))) (.next ⟨6,7,12⟩ (.branch 14 2 (.branch 14 4 (.branch 14 5 (.path 7 6 12 2 14 5) (.path 5 4 14 13 6 7)) (.branch 14 5 (.path 7 6 12 2 14 5) (.path 5 4 12 2 14 13))) (.branch 14 1 (.path 7 6 12 2 1 14) (.path 1 2 12 6 13 14)))))) (.branch 13 9 (.branch 13 7 (.path 12 2 1 8 7 13) (.next ⟨6,7,12⟩ (.branch 14 4 (.branch 14 2 (.branch 14 1 (.path 1 14 4 12 6 7) (.path 1 2 14 13 6 7)) (.branch 14 1 (.path 7 6 12 2 1 14) (.path 1 2 12 4 14 13))) (.branch 14 5 (.path 7 6 12 4 5 14) (.path 5 4 12 6 13 14))))) (.path 9 8 1 0 13 3)))))) (.path 0 13 6 11 3 2))) (.branch 13 1 (.branch 13 5 (.branch 13 3 (.branch 13 2 (.type 13) (.branch 13 4 (.type 13) (.branch 13 7 (.path 4 12 2 1 13 7) (.path 7 10 2 1 13 5)))) (.type 13)) (.branch 13 4 (.branch 13 3 (.path 3 13 6 10 0 5) (.branch 13 2 (.path 0 5 11 3 2 13) (.branch 13 7 (.branch 13 8 (.branch 13 9 (.next ⟨4,8,12⟩ (.branch 14 0 (.branch 14 2 (.branch 14 3 (.branch 14 5 (.branch 14 6 (.type 14) (.path 0 14 3 4 8 6)) (.path 8 4 5 0 14 2)) (.path 0 14 2 3 4 8)) (.path 2 12 0 14 13 8)) (.branch 14 5 (.path 12 0 5 14 13 8) (.branch 14 3 (.branch 14 6 (.path 0 5 4 3 14 6) (.path 0 12 6 13 14 3)) (.branch 14 2 (.path 0 5 4 3 2 14) (.branch 14 6 (.path 0 5 4 8 6 14) (.path 5 0 12 6 13 14))))))) (.path 0 12 2 9 8 13)) (.branch 13 9 (.next ⟨6,8,12⟩ (.branch 14 0 (.branch 14 2 (.branch 14 3 (.path 8 6 12 0 14 3) (.path 3 2 14 13 6 8)) (.branch 14 3 (.path 8 6 12 0 14 3) (.path 3 2 12 0 14 13))) (.branch 14 5 (.path 8 6 12 0 5 14) (.path 5 0 12 6 13 14)))) (.next ⟨6,8,12⟩ (.branch 14 2 (.branch 14 0 (.branch 14 5 (.path 8 6 12 2 14 5) (.path 5 0 14 13 6 8)) (.branch 14 5 (.path 8 6 12 0 5 14) (.path 5 0 12 2 14 13))) (.branch 14 3 (.path 8 6 12 2 3 14) (.path 3 2 12 6 13 14)))))) (.branch 13 9 (.branch 13 8 (.path 2 12 0 7 8 13) (.next ⟨6,8,12⟩ (.branch 14 0 (.branch 14 2 (.branch 14 3 (.path 8 6 12 0 14 3) (.path 3 2 14 13 6 8)) (.branch 14 3 (.path 8 6 12 0 14 3) (.path 3 2 12 0 14 13))) (.branch 14 5 (.path 8 6 12 0 5 14) (.path 5 0 12 6 13 14))))) (.path 9 7 0 1 13 4))))) (.path 4 5 0 1 13 6))) (.branch 13 2 (.branch 13 5 (.branch 13 3 (.path 1 0 10 6 13 3) (.branch 13 4 (.path 0 1 11 3 4 13) (.branch 13 7 (.branch 13 8 (.branch 13 9 (.next ⟨2,9,12⟩ (.branch 14 0 (.branch 14 4 (.branch 14 1 (.branch 14 3 (.branch 14 6 (.type 14) (.path 0 14 3 2 9 6)) (.path 0 14 4 3 2 9)) (.path 9 2 1 0 14 4)) (.path 4 12 0 14 13 9)) (.branch 14 1 (.path 12 0 1 14 13 9) (.branch 14 3 (.branch 14 6 (.path 0 1 2 3 14 6) (.path 1 0 12 6 13 14)) (.branch 14 4 (.path 0 1 2 3 4 14) (.branch 14 6 (.path 0 1 2 9 6 14) (.path 1 0 12 6 13 14))))))) (.next ⟨6,9,12⟩ (.branch 14 0 (.branch 14 4 (.branch 14 1 (.path 1 14 4 12 6 9) (.path 1 0 14 13 6 9)) (.branch 14 3 (.path 9 6 12 0 14 3) (.path 3 4 12 0 14 13))) (.branch 14 1 (.path 9 6 12 0 1 14) (.path 1 0 12 6 13 14))))) (.branch 13 9 (.path 12 0 1 8 9 13) (.next ⟨6,9,12⟩ (.branch 14 4 (.branch 14 0 (.branch 14 1 (.path 1 14 4 12 6 9) (.path 1 0 14 13 6 9)) (.branch 14 1 (.path 9 6 12 0 1 14) (.path 1 0 12 4 14 13))) (.branch 14 3 (.path 9 6 12 4 3 14) (.path 3 4 12 6 13 14)))))) (.branch 13 8 (.branch 13 9 (.path 4 12 0 7 9 13) (.next ⟨6,9,12⟩ (.branch 14 0 (.branch 14 4 (.branch 14 3 (.path 9 6 12 0 14 3) (.path 3 4 14 13 6 9)) (.branch 14 3 (.path 9 6 12 0 14 3) (.path 3 4 12 0 14 13))) (.branch 14 1 (.path 9 6 12 0 1 14) (.path 1 0 12 6 13 14))))) (.path 2 13 5 0 7 8))))) (.path 5 0 1 2 13 6)) (.type 13))))))) (.path 8 11 5 0 12 2))) (.path 4 8 7 0 12 2)) (.branch 12 3 (.branch 12 5 (.path 8 1 2 3 12 5) (.branch 12 4 (.type 12) (.branch 12 9 (.branch 12 11 (.next ⟨0,7,10⟩ (.branch 13 1 (.branch 13 5 (.branch 13 3 (.branch 13 4 (.branch 13 2 (.branch 13 6 (.type 13) (.path 6 10 0 1 13 3)) (.path 7 10 2 1 13 5)) (.path 1 13 5 4 10 7)) (.path 1 13 12 3 7 10)) (.branch 13 4 (.branch 13 6 (.branch 13 2 (.path 2 13 4 5 0 7) (.path 7 10 2 1 13 12)) (.path 6 7 0 1 13 4)) (.branch 13 3 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 3 4 5 0 1 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 8 (.branch 13 6 (.branch 13 4 (.path 7 0 1 2 13 4) (.path 7 10 4 5 13 12)) (.path 6 7 0 1 2 13)) (.path 2 13 5 0 7 8)) (.branch 13 4 (.path 7 0 1 2 13 4) (.path 4 5 0 1 2 13))) (.branch 13 5 (.branch 13 3 (.branch 13 6 (.path 0 1 2 3 13 6) (.path 3 13 5 0 10 6)) (.path 3 2 1 0 5 13)) (.branch 13 4 (.path 2 1 0 5 4 13) (.branch 13 6 (.path 2 1 0 7 6 13) (.path 1 2 10 6 12 13))))))) (.next ⟨0,7,10⟩ (.branch 13 1 (.branch 13 5 (.branch 13 3 (.branch 13 4 (.branch 13 2 (.branch 13 6 (.type 13) (.path 6 10 0 1 13 3)) (.path 7 10 2 1 13 5)) (.path 1 13 5 4 10 7)) (.path 1 13 12 3 7 10)) (.branch 13 4 (.branch 13 2 (.path 2 13 4 5 0 7) (.path 7 10 2 1 13 12)) (.branch 13 3 (.branch 13 6 (.path 4 5 0 1 13 6) (.path 6 10 0 1 13 3)) (.path 3 4 5 0 1 13)))) (.branch 13 2 (.branch 13 5 (.branch 13 4 (.path 7 0 1 2 13 4) (.path 7 10 4 5 13 12)) (.branch 13 4 (.path 7 0 1 2 13 4) (.path 4 5 0 1 2 13))) (.branch 13 5 (.branch 13 3 (.branch 13 6 (.path 0 1 2 3 13 6) (.path 3 13 5 0 10 6)) (.path 3 2 1 0 5 13)) (.branch 13 4 (.path 2 1 0 5 4 13) (.branch 13 6 (.path 2 1 0 7 6 13) (.path 1 2 10 6 12 13)))))))) (.path 9 8 1 0 12 3)))) (.path 3 2 1 0 12 6))) (.branch 12 5 (.branch 12 2 (.path 2 12 5 0 7 8) (.path 2 1 0 5 12 6)) (.path 5 0 1 8 6 12)))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem cert1023 : Prohibits 1023 :=
  certified 1023 tree1023 (by decide +kernel)

end Op606Tableau


namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group0 (i : Fin 32) : Prohibits (0+i.val) := by
  fin_cases i
  · exact cert0
  · exact cert1
  · exact certified 2 (.path 1 8 4 3 7 9) (by decide)
  · exact cert3
  · exact cert4
  · exact cert5
  · exact certified 6 (.path 1 8 4 3 7 9) (by decide)
  · exact cert7
  · exact certified 8 (.path 2 10 4 5 11 7) (by decide)
  · exact certified 9 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 10 (.path 1 8 4 3 7 9) (by decide)
  · exact certified 11 (.path 2 10 4 5 11 7) (by decide)
  · exact cert12
  · exact cert13
  · exact certified 14 (.path 1 8 4 3 7 9) (by decide)
  · exact cert15
  · exact certified 16 (.path 0 7 3 2 9 8) (by decide)
  · exact via 17 3 1 (by decide) cert3
  · exact via 18 3 2 (by decide) cert3
  · exact cert19
  · exact cert20
  · exact cert21
  · exact certified 22 (.path 1 11 5 4 10 7) (by decide)
  · exact cert23
  · exact certified 24 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 25 (.path 2 10 4 5 11 7) (by decide)
  · exact certified 26 (.path 2 10 4 5 11 7) (by decide)
  · exact certified 27 (.path 2 10 4 5 11 7) (by decide)
  · exact cert28
  · exact cert29
  · exact via 30 29 6 (by decide) cert29
  · exact cert31

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group1 (i : Fin 32) : Prohibits (32+i.val) := by
  fin_cases i
  · exact certified 32 (.path 3 11 5 0 10 8) (by decide)
  · exact certified 33 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 34 (.path 1 8 4 3 7 9) (by decide)
  · exact certified 35 (.path 3 11 5 0 10 8) (by decide)
  · exact cert36
  · exact cert37
  · exact cert38
  · exact cert39
  · exact cert40
  · exact cert41
  · exact cert42
  · exact cert43
  · exact cert44
  · exact cert45
  · exact cert46
  · exact cert47
  · exact certified 48 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 49 (.path 3 11 5 0 10 8) (by decide)
  · exact certified 50 (.path 3 11 5 0 10 8) (by decide)
  · exact certified 51 (.path 3 11 5 0 10 8) (by decide)
  · exact certified 52 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 53 (.path 1 11 5 4 10 7) (by decide)
  · exact cert54
  · exact cert55
  · exact certified 56 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 57 (.path 2 10 4 5 11 7) (by decide)
  · exact cert58
  · exact cert59
  · exact cert60
  · exact cert61
  · exact cert62
  · exact cert63

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group2 (i : Fin 32) : Prohibits (64+i.val) := by
  fin_cases i
  · exact certified 64 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 65 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 66 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 67 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 68 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 69 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 70 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 71 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 72 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 73 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 74 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 75 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 76 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 77 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 78 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 79 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 80 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 81 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 82 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 83 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 84 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 85 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 86 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 87 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 88 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 89 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 90 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 91 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 92 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 93 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 94 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 95 (.path 0 10 2 3 11 8) (by decide)

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group3 (i : Fin 32) : Prohibits (96+i.val) := by
  fin_cases i
  · exact via 96 12 1 (by decide) cert12
  · exact certified 97 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 98 (.path 1 8 4 3 7 9) (by decide)
  · exact via 99 29 7 (by decide) cert29
  · exact certified 100 (.path 1 11 5 4 10 7) (by decide)
  · exact certified 101 (.path 1 11 5 4 10 7) (by decide)
  · exact certified 102 (.path 1 8 4 3 7 9) (by decide)
  · exact certified 103 (.path 1 11 5 4 10 7) (by decide)
  · exact certified 104 (.path 2 10 4 5 11 7) (by decide)
  · exact certified 105 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 106 (.path 1 8 4 3 7 9) (by decide)
  · exact certified 107 (.path 2 10 4 5 11 7) (by decide)
  · exact cert108
  · exact cert109
  · exact cert110
  · exact cert111
  · exact certified 112 (.path 0 7 3 2 9 8) (by decide)
  · exact via 113 15 1 (by decide) cert15
  · exact via 114 29 1 (by decide) cert29
  · exact via 115 31 1 (by decide) cert31
  · exact certified 116 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 117 (.path 1 11 5 4 10 7) (by decide)
  · exact certified 118 (.path 1 11 5 4 10 7) (by decide)
  · exact certified 119 (.path 1 11 5 4 10 7) (by decide)
  · exact certified 120 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 121 (.path 2 10 4 5 11 7) (by decide)
  · exact certified 122 (.path 2 10 4 5 11 7) (by decide)
  · exact certified 123 (.path 2 10 4 5 11 7) (by decide)
  · exact certified 124 (.path 0 7 3 2 9 8) (by decide)
  · exact via 125 111 7 (by decide) cert111
  · exact cert126
  · exact cert127

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group4 (i : Fin 32) : Prohibits (128+i.val) := by
  fin_cases i
  · exact certified 128 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 129 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 130 (.path 1 8 4 3 7 9) (by decide)
  · exact certified 131 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 132 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 133 (.path 1 8 7 10 9 5) (by decide)
  · exact certified 134 (.path 1 8 4 3 7 9) (by decide)
  · exact certified 135 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 136 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 137 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 138 (.path 1 8 4 3 7 9) (by decide)
  · exact certified 139 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 140 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 141 (.path 1 8 7 10 9 5) (by decide)
  · exact certified 142 (.path 1 8 4 3 7 9) (by decide)
  · exact certified 143 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 144 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 145 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 146 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 147 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 148 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 149 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 150 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 151 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 152 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 153 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 154 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 155 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 156 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 157 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 158 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 159 (.path 1 11 3 4 10 9) (by decide)

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group5 (i : Fin 32) : Prohibits (160+i.val) := by
  fin_cases i
  · exact certified 160 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 161 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 162 (.path 1 8 4 3 7 9) (by decide)
  · exact certified 163 (.path 1 11 3 4 10 9) (by decide)
  · exact cert164
  · exact cert165
  · exact certified 166 (.path 1 8 4 3 7 9) (by decide)
  · exact cert167
  · exact cert168
  · exact cert169
  · exact certified 170 (.path 1 8 4 3 7 9) (by decide)
  · exact cert171
  · exact cert172
  · exact cert173
  · exact certified 174 (.path 1 8 4 3 7 9) (by decide)
  · exact cert175
  · exact certified 176 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 177 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 178 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 179 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 180 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 181 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 182 (.path 1 11 3 4 10 9) (by decide)
  · exact cert183
  · exact cert184
  · exact cert185
  · exact certified 186 (.path 1 11 3 4 10 9) (by decide)
  · exact cert187
  · exact cert188
  · exact cert189
  · exact certified 190 (.path 1 11 3 4 10 9) (by decide)
  · exact cert191

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group6 (i : Fin 32) : Prohibits (192+i.val) := by
  fin_cases i
  · exact certified 192 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 193 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 194 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 195 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 196 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 197 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 198 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 199 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 200 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 201 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 202 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 203 (.path 0 10 2 3 11 8) (by decide)
  · exact cert204
  · exact cert205
  · exact certified 206 (.path 0 10 2 3 11 8) (by decide)
  · exact cert207
  · exact certified 208 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 209 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 210 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 211 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 212 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 213 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 214 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 215 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 216 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 217 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 218 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 219 (.path 0 10 2 3 11 8) (by decide)
  · exact cert220
  · exact cert221
  · exact certified 222 (.path 0 10 2 3 11 8) (by decide)
  · exact cert223

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group7 (i : Fin 32) : Prohibits (224+i.val) := by
  fin_cases i
  · exact certified 224 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 225 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 226 (.path 1 8 4 3 7 9) (by decide)
  · exact certified 227 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 228 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 229 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 230 (.path 1 8 4 3 7 9) (by decide)
  · exact certified 231 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 232 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 233 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 234 (.path 1 8 4 3 7 9) (by decide)
  · exact certified 235 (.path 1 11 3 4 10 9) (by decide)
  · exact cert236
  · exact cert237
  · exact cert238
  · exact cert239
  · exact certified 240 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 241 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 242 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 243 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 244 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 245 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 246 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 247 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 248 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 249 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 250 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 251 (.path 1 11 3 4 10 9) (by decide)
  · exact certified 252 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 253 (.path 1 11 3 4 10 9) (by decide)
  · exact cert254
  · exact cert255

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group8 (i : Fin 32) : Prohibits (256+i.val) := by
  fin_cases i
  · exact certified 256 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 257 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 258 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 259 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 260 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 261 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 262 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 263 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 264 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 265 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 266 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 267 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 268 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 269 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 270 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 271 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 272 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 273 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 274 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 275 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 276 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 277 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 278 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 279 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 280 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 281 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 282 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 283 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 284 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 285 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 286 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 287 (.path 0 10 4 3 11 9) (by decide)

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group9 (i : Fin 32) : Prohibits (288+i.val) := by
  fin_cases i
  · exact certified 288 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 289 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 290 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 291 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 292 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 293 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 294 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 295 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 296 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 297 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 298 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 299 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 300 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 301 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 302 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 303 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 304 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 305 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 306 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 307 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 308 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 309 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 310 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 311 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 312 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 313 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 314 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 315 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 316 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 317 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 318 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 319 (.path 0 10 4 3 11 9) (by decide)

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group10 (i : Fin 32) : Prohibits (320+i.val) := by
  fin_cases i
  · exact certified 320 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 321 (.path 0 7 8 11 9 2) (by decide)
  · exact certified 322 (.path 0 7 9 11 8 4) (by decide)
  · exact certified 323 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 324 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 325 (.path 0 7 8 11 9 2) (by decide)
  · exact certified 326 (.path 0 7 9 11 8 4) (by decide)
  · exact certified 327 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 328 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 329 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 330 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 331 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 332 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 333 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 334 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 335 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 336 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 337 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 338 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 339 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 340 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 341 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 342 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 343 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 344 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 345 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 346 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 347 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 348 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 349 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 350 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 351 (.path 0 10 2 3 11 8) (by decide)

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group11 (i : Fin 32) : Prohibits (352+i.val) := by
  fin_cases i
  · exact certified 352 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 353 (.path 0 7 8 11 9 2) (by decide)
  · exact certified 354 (.path 0 7 9 11 8 4) (by decide)
  · exact certified 355 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 356 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 357 (.path 0 7 8 11 9 2) (by decide)
  · exact certified 358 (.path 0 7 9 11 8 4) (by decide)
  · exact certified 359 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 360 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 361 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 362 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 363 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 364 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 365 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 366 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 367 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 368 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 369 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 370 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 371 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 372 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 373 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 374 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 375 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 376 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 377 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 378 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 379 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 380 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 381 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 382 (.path 0 10 4 3 11 9) (by decide)
  · exact certified 383 (.path 0 10 4 3 11 9) (by decide)

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group12 (i : Fin 32) : Prohibits (384+i.val) := by
  fin_cases i
  · exact via 384 12 2 (by decide) cert12
  · exact certified 385 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 386 (.path 1 8 4 3 7 9) (by decide)
  · exact via 387 29 2 (by decide) cert29
  · exact certified 388 (.path 1 11 5 4 10 7) (by decide)
  · exact certified 389 (.path 1 8 7 10 9 5) (by decide)
  · exact certified 390 (.path 1 8 4 3 7 9) (by decide)
  · exact certified 391 (.path 1 11 5 4 10 7) (by decide)
  · exact certified 392 (.path 2 10 4 5 11 7) (by decide)
  · exact certified 393 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 394 (.path 1 8 4 3 7 9) (by decide)
  · exact certified 395 (.path 2 10 4 5 11 7) (by decide)
  · exact via 396 108 2 (by decide) cert108
  · exact certified 397 (.path 1 8 7 10 9 5) (by decide)
  · exact certified 398 (.path 1 8 4 3 7 9) (by decide)
  · exact via 399 111 6 (by decide) cert111
  · exact certified 400 (.path 0 7 3 2 9 8) (by decide)
  · exact via 401 29 8 (by decide) cert29
  · exact via 402 15 2 (by decide) cert15
  · exact via 403 31 2 (by decide) cert31
  · exact certified 404 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 405 (.path 1 11 5 4 10 7) (by decide)
  · exact certified 406 (.path 1 11 5 4 10 7) (by decide)
  · exact certified 407 (.path 1 11 5 4 10 7) (by decide)
  · exact certified 408 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 409 (.path 2 10 4 5 11 7) (by decide)
  · exact certified 410 (.path 2 10 4 5 11 7) (by decide)
  · exact certified 411 (.path 2 10 4 5 11 7) (by decide)
  · exact certified 412 (.path 0 7 3 2 9 8) (by decide)
  · exact via 413 126 2 (by decide) cert126
  · exact via 414 111 2 (by decide) cert111
  · exact via 415 127 2 (by decide) cert127

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group13 (i : Fin 32) : Prohibits (416+i.val) := by
  fin_cases i
  · exact certified 416 (.path 3 11 5 0 10 8) (by decide)
  · exact certified 417 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 418 (.path 1 8 4 3 7 9) (by decide)
  · exact certified 419 (.path 3 11 5 0 10 8) (by decide)
  · exact certified 420 (.path 1 11 5 4 10 7) (by decide)
  · exact certified 421 (.path 1 11 5 4 10 7) (by decide)
  · exact certified 422 (.path 1 8 4 3 7 9) (by decide)
  · exact certified 423 (.path 1 11 5 4 10 7) (by decide)
  · exact certified 424 (.path 2 10 4 5 11 7) (by decide)
  · exact certified 425 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 426 (.path 1 8 4 3 7 9) (by decide)
  · exact certified 427 (.path 2 10 4 5 11 7) (by decide)
  · exact certified 428 (.path 3 11 5 0 10 8) (by decide)
  · exact certified 429 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 430 (.path 1 8 4 3 7 9) (by decide)
  · exact certified 431 (.path 3 11 5 0 10 8) (by decide)
  · exact certified 432 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 433 (.path 3 11 5 0 10 8) (by decide)
  · exact certified 434 (.path 3 11 5 0 10 8) (by decide)
  · exact certified 435 (.path 3 11 5 0 10 8) (by decide)
  · exact certified 436 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 437 (.path 1 11 5 4 10 7) (by decide)
  · exact certified 438 (.path 1 11 5 4 10 7) (by decide)
  · exact certified 439 (.path 1 11 5 4 10 7) (by decide)
  · exact certified 440 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 441 (.path 2 10 4 5 11 7) (by decide)
  · exact certified 442 (.path 2 10 4 5 11 7) (by decide)
  · exact certified 443 (.path 2 10 4 5 11 7) (by decide)
  · exact certified 444 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 445 (.path 3 11 5 0 10 8) (by decide)
  · exact certified 446 (.path 3 11 5 0 10 8) (by decide)
  · exact certified 447 (.path 3 11 5 0 10 8) (by decide)

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group14 (i : Fin 32) : Prohibits (448+i.val) := by
  fin_cases i
  · exact certified 448 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 449 (.path 0 7 8 11 9 2) (by decide)
  · exact certified 450 (.path 0 7 9 11 8 4) (by decide)
  · exact certified 451 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 452 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 453 (.path 0 7 8 11 9 2) (by decide)
  · exact certified 454 (.path 0 7 9 11 8 4) (by decide)
  · exact certified 455 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 456 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 457 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 458 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 459 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 460 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 461 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 462 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 463 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 464 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 465 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 466 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 467 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 468 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 469 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 470 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 471 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 472 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 473 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 474 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 475 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 476 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 477 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 478 (.path 0 10 2 3 11 8) (by decide)
  · exact certified 479 (.path 0 10 2 3 11 8) (by decide)

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group15 (i : Fin 32) : Prohibits (480+i.val) := by
  fin_cases i
  · exact via 480 108 1 (by decide) cert108
  · exact certified 481 (.path 0 7 8 11 9 2) (by decide)
  · exact certified 482 (.path 0 7 9 11 8 4) (by decide)
  · exact via 483 126 1 (by decide) cert126
  · exact certified 484 (.path 1 11 5 4 10 7) (by decide)
  · exact certified 485 (.path 0 7 8 11 9 2) (by decide)
  · exact certified 486 (.path 0 7 9 11 8 4) (by decide)
  · exact certified 487 (.path 1 11 5 4 10 7) (by decide)
  · exact certified 488 (.path 2 10 4 5 11 7) (by decide)
  · exact certified 489 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 490 (.path 1 8 4 3 7 9) (by decide)
  · exact certified 491 (.path 2 10 4 5 11 7) (by decide)
  · exact cert492
  · exact cert493
  · exact certified 494 (.path 1 8 4 3 7 9) (by decide)
  · exact cert495
  · exact certified 496 (.path 0 7 3 2 9 8) (by decide)
  · exact via 497 111 1 (by decide) cert111
  · exact via 498 111 8 (by decide) cert111
  · exact via 499 127 1 (by decide) cert127
  · exact certified 500 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 501 (.path 1 11 5 4 10 7) (by decide)
  · exact certified 502 (.path 1 11 5 4 10 7) (by decide)
  · exact certified 503 (.path 1 11 5 4 10 7) (by decide)
  · exact certified 504 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 505 (.path 2 10 4 5 11 7) (by decide)
  · exact certified 506 (.path 2 10 4 5 11 7) (by decide)
  · exact certified 507 (.path 2 10 4 5 11 7) (by decide)
  · exact certified 508 (.path 0 7 3 2 9 8) (by decide)
  · exact via 509 495 1 (by decide) cert495
  · exact via 510 495 2 (by decide) cert495
  · exact cert511

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group16 (i : Fin 32) : Prohibits (512+i.val) := by
  fin_cases i
  · exact cert512
  · exact cert513
  · exact certified 514 (.path 1 8 4 3 7 9) (by decide)
  · exact cert515
  · exact cert516
  · exact cert517
  · exact certified 518 (.path 1 8 4 3 7 9) (by decide)
  · exact cert519
  · exact via 520 516 3 (by decide) cert516
  · exact certified 521 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 522 (.path 1 8 4 3 7 9) (by decide)
  · exact via 523 519 3 (by decide) cert519
  · exact cert524
  · exact cert525
  · exact certified 526 (.path 1 8 4 3 7 9) (by decide)
  · exact cert527
  · exact certified 528 (.path 0 7 3 2 9 8) (by decide)
  · exact certified 529 (.path 7 8 9 2 10 11) (by decide)
  · exact certified 530 (.path 7 9 8 1 11 10) (by decide)
  · exact cert531
  · exact cert532
  · exact cert533
  · exact via 534 533 6 (by decide) cert533
  · exact cert535
  · exact certified 536 (.path 0 7 3 2 9 8) (by decide)
  · exact via 537 533 3 (by decide) cert533
  · exact via 538 533 9 (by decide) cert533
  · exact via 539 535 3 (by decide) cert535
  · exact cert540
  · exact cert541
  · exact via 542 541 6 (by decide) cert541
  · exact cert543

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group17 (i : Fin 32) : Prohibits (544+i.val) := by
  fin_cases i
  · exact via 544 516 4 (by decide) cert516
  · exact certified 545 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 546 (.path 1 8 4 3 7 9) (by decide)
  · exact via 547 533 10 (by decide) cert533
  · exact cert548
  · exact cert549
  · exact cert550
  · exact cert551
  · exact cert552
  · exact cert553
  · exact cert554
  · exact cert555
  · exact cert556
  · exact cert557
  · exact cert558
  · exact cert559
  · exact certified 560 (.path 0 7 3 2 9 8) (by decide)
  · exact via 561 519 4 (by decide) cert519
  · exact via 562 533 4 (by decide) cert533
  · exact via 563 535 4 (by decide) cert535
  · exact certified 564 (.path 0 7 3 2 9 8) (by decide)
  · exact via 565 551 10 (by decide) cert551
  · exact cert566
  · exact cert567
  · exact certified 568 (.path 0 7 3 2 9 8) (by decide)
  · exact via 569 555 7 (by decide) cert555
  · exact cert570
  · exact cert571
  · exact cert572
  · exact cert573
  · exact cert574
  · exact cert575

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group18 (i : Fin 32) : Prohibits (576+i.val) := by
  fin_cases i
  · exact via 576 516 1 (by decide) cert516
  · exact certified 577 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 578 (.path 1 8 4 3 7 9) (by decide)
  · exact via 579 533 7 (by decide) cert533
  · exact via 580 552 3 (by decide) cert552
  · exact certified 581 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 582 (.path 1 8 4 3 7 9) (by decide)
  · exact via 583 555 3 (by decide) cert555
  · exact via 584 548 3 (by decide) cert548
  · exact certified 585 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 586 (.path 1 8 4 3 7 9) (by decide)
  · exact via 587 551 3 (by decide) cert551
  · exact via 588 556 3 (by decide) cert556
  · exact certified 589 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 590 (.path 1 8 4 3 7 9) (by decide)
  · exact via 591 559 3 (by decide) cert559
  · exact certified 592 (.path 0 7 3 2 9 8) (by decide)
  · exact via 593 519 1 (by decide) cert519
  · exact via 594 533 1 (by decide) cert533
  · exact via 595 535 1 (by decide) cert535
  · exact certified 596 (.path 0 7 3 2 9 8) (by decide)
  · exact via 597 555 10 (by decide) cert555
  · exact via 598 570 3 (by decide) cert570
  · exact via 599 571 3 (by decide) cert571
  · exact certified 600 (.path 0 7 3 2 9 8) (by decide)
  · exact via 601 551 7 (by decide) cert551
  · exact via 602 566 3 (by decide) cert566
  · exact via 603 567 3 (by decide) cert567
  · exact certified 604 (.path 0 7 3 2 9 8) (by decide)
  · exact via 605 573 3 (by decide) cert573
  · exact via 606 574 3 (by decide) cert574
  · exact via 607 575 3 (by decide) cert575

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group19 (i : Fin 32) : Prohibits (608+i.val) := by
  fin_cases i
  · exact via 608 524 1 (by decide) cert524
  · exact certified 609 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 610 (.path 1 8 4 3 7 9) (by decide)
  · exact via 611 541 7 (by decide) cert541
  · exact via 612 556 10 (by decide) cert556
  · exact certified 613 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 614 (.path 1 8 4 3 7 9) (by decide)
  · exact via 615 573 10 (by decide) cert573
  · exact via 616 556 7 (by decide) cert556
  · exact certified 617 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 618 (.path 1 8 4 3 7 9) (by decide)
  · exact via 619 573 7 (by decide) cert573
  · exact cert620
  · exact cert621
  · exact cert622
  · exact cert623
  · exact certified 624 (.path 0 7 3 2 9 8) (by decide)
  · exact via 625 527 1 (by decide) cert527
  · exact via 626 541 1 (by decide) cert541
  · exact via 627 543 1 (by decide) cert543
  · exact certified 628 (.path 0 7 3 2 9 8) (by decide)
  · exact via 629 559 10 (by decide) cert559
  · exact via 630 574 10 (by decide) cert574
  · exact via 631 575 10 (by decide) cert575
  · exact certified 632 (.path 0 7 3 2 9 8) (by decide)
  · exact via 633 559 7 (by decide) cert559
  · exact via 634 574 7 (by decide) cert574
  · exact via 635 575 7 (by decide) cert575
  · exact certified 636 (.path 0 7 3 2 9 8) (by decide)
  · exact via 637 623 7 (by decide) cert623
  · exact cert638
  · exact cert639

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group20 (i : Fin 32) : Prohibits (640+i.val) := by
  fin_cases i
  · exact via 640 516 2 (by decide) cert516
  · exact certified 641 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 642 (.path 1 8 4 3 7 9) (by decide)
  · exact via 643 533 2 (by decide) cert533
  · exact via 644 548 2 (by decide) cert548
  · exact certified 645 (.path 1 8 7 10 9 5) (by decide)
  · exact certified 646 (.path 1 8 4 3 7 9) (by decide)
  · exact via 647 551 6 (by decide) cert551
  · exact via 648 552 5 (by decide) cert552
  · exact certified 649 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 650 (.path 1 8 4 3 7 9) (by decide)
  · exact via 651 555 6 (by decide) cert555
  · exact via 652 556 6 (by decide) cert556
  · exact certified 653 (.path 1 8 7 10 9 5) (by decide)
  · exact certified 654 (.path 1 8 4 3 7 9) (by decide)
  · exact via 655 559 6 (by decide) cert559
  · exact certified 656 (.path 0 7 3 2 9 8) (by decide)
  · exact via 657 533 8 (by decide) cert533
  · exact via 658 519 2 (by decide) cert519
  · exact via 659 535 2 (by decide) cert535
  · exact certified 660 (.path 0 7 3 2 9 8) (by decide)
  · exact via 661 566 2 (by decide) cert566
  · exact via 662 551 2 (by decide) cert551
  · exact via 663 567 2 (by decide) cert567
  · exact certified 664 (.path 0 7 3 2 9 8) (by decide)
  · exact via 665 570 5 (by decide) cert570
  · exact via 666 555 5 (by decide) cert555
  · exact via 667 571 5 (by decide) cert571
  · exact certified 668 (.path 0 7 3 2 9 8) (by decide)
  · exact via 669 574 6 (by decide) cert574
  · exact via 670 573 6 (by decide) cert573
  · exact via 671 575 6 (by decide) cert575

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group21 (i : Fin 32) : Prohibits (672+i.val) := by
  fin_cases i
  · exact via 672 548 4 (by decide) cert548
  · exact certified 673 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 674 (.path 1 8 4 3 7 9) (by decide)
  · exact via 675 566 4 (by decide) cert566
  · exact cert676
  · exact cert677
  · exact certified 678 (.path 1 8 4 3 7 9) (by decide)
  · exact cert679
  · exact cert680
  · exact cert681
  · exact certified 682 (.path 1 8 4 3 7 9) (by decide)
  · exact cert683
  · exact cert684
  · exact cert685
  · exact certified 686 (.path 1 8 4 3 7 9) (by decide)
  · exact cert687
  · exact certified 688 (.path 0 7 3 2 9 8) (by decide)
  · exact via 689 551 4 (by decide) cert551
  · exact via 690 551 8 (by decide) cert551
  · exact via 691 567 4 (by decide) cert567
  · exact certified 692 (.path 0 7 3 2 9 8) (by decide)
  · exact via 693 679 4 (by decide) cert679
  · exact via 694 679 2 (by decide) cert679
  · exact cert695
  · exact cert696
  · exact cert697
  · exact via 698 697 6 (by decide) cert697
  · exact cert699
  · exact cert700
  · exact cert701
  · exact via 702 701 6 (by decide) cert701
  · exact cert703

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group22 (i : Fin 32) : Prohibits (704+i.val) := by
  fin_cases i
  · exact via 704 552 4 (by decide) cert552
  · exact certified 705 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 706 (.path 1 8 4 3 7 9) (by decide)
  · exact via 707 570 4 (by decide) cert570
  · exact via 708 680 4 (by decide) cert680
  · exact certified 709 (.path 1 8 7 10 9 5) (by decide)
  · exact certified 710 (.path 1 8 4 3 7 9) (by decide)
  · exact via 711 697 10 (by decide) cert697
  · exact via 712 680 5 (by decide) cert680
  · exact certified 713 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 714 (.path 1 8 4 3 7 9) (by decide)
  · exact via 715 697 5 (by decide) cert697
  · exact cert716
  · exact cert717
  · exact certified 718 (.path 1 8 4 3 7 9) (by decide)
  · exact cert719
  · exact certified 720 (.path 0 7 3 2 9 8) (by decide)
  · exact via 721 555 4 (by decide) cert555
  · exact via 722 555 11 (by decide) cert555
  · exact via 723 571 4 (by decide) cert571
  · exact certified 724 (.path 0 7 3 2 9 8) (by decide)
  · exact via 725 683 4 (by decide) cert683
  · exact via 726 697 4 (by decide) cert697
  · exact via 727 699 4 (by decide) cert699
  · exact certified 728 (.path 0 7 3 2 9 8) (by decide)
  · exact via 729 697 11 (by decide) cert697
  · exact via 730 683 5 (by decide) cert683
  · exact via 731 699 5 (by decide) cert699
  · exact cert732
  · exact cert733
  · exact via 734 733 9 (by decide) cert733
  · exact cert735

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group23 (i : Fin 32) : Prohibits (736+i.val) := by
  fin_cases i
  · exact via 736 556 4 (by decide) cert556
  · exact certified 737 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 738 (.path 1 8 4 3 7 9) (by decide)
  · exact via 739 574 4 (by decide) cert574
  · exact via 740 684 4 (by decide) cert684
  · exact certified 741 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 742 (.path 1 8 4 3 7 9) (by decide)
  · exact via 743 701 10 (by decide) cert701
  · exact via 744 716 1 (by decide) cert716
  · exact certified 745 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 746 (.path 1 8 4 3 7 9) (by decide)
  · exact via 747 733 10 (by decide) cert733
  · exact cert748
  · exact cert749
  · exact cert750
  · exact cert751
  · exact certified 752 (.path 0 7 3 2 9 8) (by decide)
  · exact via 753 559 4 (by decide) cert559
  · exact via 754 573 4 (by decide) cert573
  · exact via 755 575 4 (by decide) cert575
  · exact certified 756 (.path 0 7 3 2 9 8) (by decide)
  · exact via 757 687 4 (by decide) cert687
  · exact via 758 701 4 (by decide) cert701
  · exact via 759 703 4 (by decide) cert703
  · exact certified 760 (.path 0 7 3 2 9 8) (by decide)
  · exact via 761 719 1 (by decide) cert719
  · exact via 762 733 1 (by decide) cert733
  · exact via 763 735 1 (by decide) cert735
  · exact certified 764 (.path 0 7 3 2 9 8) (by decide)
  · exact via 765 751 10 (by decide) cert751
  · exact cert766
  · exact cert767

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group24 (i : Fin 32) : Prohibits (768+i.val) := by
  fin_cases i
  · exact via 768 516 5 (by decide) cert516
  · exact certified 769 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 770 (.path 1 8 4 3 7 9) (by decide)
  · exact via 771 533 5 (by decide) cert533
  · exact via 772 552 2 (by decide) cert552
  · exact certified 773 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 774 (.path 1 8 4 3 7 9) (by decide)
  · exact via 775 555 9 (by decide) cert555
  · exact via 776 548 5 (by decide) cert548
  · exact certified 777 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 778 (.path 1 8 4 3 7 9) (by decide)
  · exact via 779 551 9 (by decide) cert551
  · exact via 780 556 9 (by decide) cert556
  · exact certified 781 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 782 (.path 1 8 4 3 7 9) (by decide)
  · exact via 783 559 9 (by decide) cert559
  · exact certified 784 (.path 0 7 3 2 9 8) (by decide)
  · exact via 785 533 11 (by decide) cert533
  · exact via 786 519 5 (by decide) cert519
  · exact via 787 535 5 (by decide) cert535
  · exact certified 788 (.path 0 7 3 2 9 8) (by decide)
  · exact via 789 570 2 (by decide) cert570
  · exact via 790 555 2 (by decide) cert555
  · exact via 791 571 2 (by decide) cert571
  · exact certified 792 (.path 0 7 3 2 9 8) (by decide)
  · exact via 793 566 5 (by decide) cert566
  · exact via 794 551 5 (by decide) cert551
  · exact via 795 567 5 (by decide) cert567
  · exact certified 796 (.path 0 7 3 2 9 8) (by decide)
  · exact via 797 574 9 (by decide) cert574
  · exact via 798 573 9 (by decide) cert573
  · exact via 799 575 9 (by decide) cert575

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group25 (i : Fin 32) : Prohibits (800+i.val) := by
  fin_cases i
  · exact via 800 552 1 (by decide) cert552
  · exact certified 801 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 802 (.path 1 8 4 3 7 9) (by decide)
  · exact via 803 570 1 (by decide) cert570
  · exact via 804 680 2 (by decide) cert680
  · exact certified 805 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 806 (.path 1 8 4 3 7 9) (by decide)
  · exact via 807 697 2 (by decide) cert697
  · exact via 808 680 1 (by decide) cert680
  · exact certified 809 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 810 (.path 1 8 4 3 7 9) (by decide)
  · exact via 811 697 7 (by decide) cert697
  · exact via 812 716 3 (by decide) cert716
  · exact certified 813 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 814 (.path 1 8 4 3 7 9) (by decide)
  · exact via 815 719 3 (by decide) cert719
  · exact certified 816 (.path 0 7 3 2 9 8) (by decide)
  · exact via 817 555 1 (by decide) cert555
  · exact via 818 555 8 (by decide) cert555
  · exact via 819 571 1 (by decide) cert571
  · exact certified 820 (.path 0 7 3 2 9 8) (by decide)
  · exact via 821 697 8 (by decide) cert697
  · exact via 822 683 2 (by decide) cert683
  · exact via 823 699 2 (by decide) cert699
  · exact certified 824 (.path 0 7 3 2 9 8) (by decide)
  · exact via 825 683 1 (by decide) cert683
  · exact via 826 697 1 (by decide) cert697
  · exact via 827 699 1 (by decide) cert699
  · exact certified 828 (.path 0 7 3 2 9 8) (by decide)
  · exact via 829 733 3 (by decide) cert733
  · exact via 830 733 6 (by decide) cert733
  · exact via 831 735 3 (by decide) cert735

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group26 (i : Fin 32) : Prohibits (832+i.val) := by
  fin_cases i
  · exact via 832 548 1 (by decide) cert548
  · exact certified 833 (.path 0 7 8 11 9 2) (by decide)
  · exact certified 834 (.path 0 7 9 11 8 4) (by decide)
  · exact via 835 566 1 (by decide) cert566
  · exact via 836 680 3 (by decide) cert680
  · exact certified 837 (.path 0 7 8 11 9 2) (by decide)
  · exact certified 838 (.path 0 7 9 11 8 4) (by decide)
  · exact via 839 683 3 (by decide) cert683
  · exact via 840 676 1 (by decide) cert676
  · exact certified 841 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 842 (.path 1 8 4 3 7 9) (by decide)
  · exact via 843 679 3 (by decide) cert679
  · exact via 844 684 3 (by decide) cert684
  · exact certified 845 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 846 (.path 1 8 4 3 7 9) (by decide)
  · exact via 847 687 3 (by decide) cert687
  · exact certified 848 (.path 0 7 3 2 9 8) (by decide)
  · exact via 849 551 1 (by decide) cert551
  · exact via 850 551 11 (by decide) cert551
  · exact via 851 567 1 (by decide) cert567
  · exact certified 852 (.path 0 7 3 2 9 8) (by decide)
  · exact via 853 697 3 (by decide) cert697
  · exact via 854 697 9 (by decide) cert697
  · exact via 855 699 3 (by decide) cert699
  · exact certified 856 (.path 0 7 3 2 9 8) (by decide)
  · exact via 857 679 1 (by decide) cert679
  · exact via 858 679 5 (by decide) cert679
  · exact via 859 695 1 (by decide) cert695
  · exact certified 860 (.path 0 7 3 2 9 8) (by decide)
  · exact via 861 701 3 (by decide) cert701
  · exact via 862 701 9 (by decide) cert701
  · exact via 863 703 3 (by decide) cert703

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group27 (i : Fin 32) : Prohibits (864+i.val) := by
  fin_cases i
  · exact via 864 556 1 (by decide) cert556
  · exact certified 865 (.path 0 7 8 11 9 2) (by decide)
  · exact certified 866 (.path 0 7 9 11 8 4) (by decide)
  · exact via 867 574 1 (by decide) cert574
  · exact via 868 716 4 (by decide) cert716
  · exact certified 869 (.path 0 7 8 11 9 2) (by decide)
  · exact certified 870 (.path 0 7 9 11 8 4) (by decide)
  · exact via 871 733 7 (by decide) cert733
  · exact via 872 684 1 (by decide) cert684
  · exact certified 873 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 874 (.path 1 8 4 3 7 9) (by decide)
  · exact via 875 701 7 (by decide) cert701
  · exact via 876 748 3 (by decide) cert748
  · exact certified 877 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 878 (.path 1 8 4 3 7 9) (by decide)
  · exact via 879 751 3 (by decide) cert751
  · exact certified 880 (.path 0 7 3 2 9 8) (by decide)
  · exact via 881 559 1 (by decide) cert559
  · exact via 882 573 1 (by decide) cert573
  · exact via 883 575 1 (by decide) cert575
  · exact certified 884 (.path 0 7 3 2 9 8) (by decide)
  · exact via 885 719 4 (by decide) cert719
  · exact via 886 733 4 (by decide) cert733
  · exact via 887 735 4 (by decide) cert735
  · exact certified 888 (.path 0 7 3 2 9 8) (by decide)
  · exact via 889 687 1 (by decide) cert687
  · exact via 890 701 1 (by decide) cert701
  · exact via 891 703 1 (by decide) cert703
  · exact certified 892 (.path 0 7 3 2 9 8) (by decide)
  · exact via 893 751 7 (by decide) cert751
  · exact via 894 766 3 (by decide) cert766
  · exact via 895 767 3 (by decide) cert767

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group28 (i : Fin 32) : Prohibits (896+i.val) := by
  fin_cases i
  · exact via 896 524 2 (by decide) cert524
  · exact certified 897 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 898 (.path 1 8 4 3 7 9) (by decide)
  · exact via 899 541 2 (by decide) cert541
  · exact via 900 556 2 (by decide) cert556
  · exact certified 901 (.path 1 8 7 10 9 5) (by decide)
  · exact certified 902 (.path 1 8 4 3 7 9) (by decide)
  · exact via 903 573 2 (by decide) cert573
  · exact via 904 556 5 (by decide) cert556
  · exact certified 905 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 906 (.path 1 8 4 3 7 9) (by decide)
  · exact via 907 573 5 (by decide) cert573
  · exact via 908 620 2 (by decide) cert620
  · exact certified 909 (.path 1 8 7 10 9 5) (by decide)
  · exact certified 910 (.path 1 8 4 3 7 9) (by decide)
  · exact via 911 623 6 (by decide) cert623
  · exact certified 912 (.path 0 7 3 2 9 8) (by decide)
  · exact via 913 541 8 (by decide) cert541
  · exact via 914 527 2 (by decide) cert527
  · exact via 915 543 2 (by decide) cert543
  · exact certified 916 (.path 0 7 3 2 9 8) (by decide)
  · exact via 917 574 2 (by decide) cert574
  · exact via 918 559 2 (by decide) cert559
  · exact via 919 575 2 (by decide) cert575
  · exact certified 920 (.path 0 7 3 2 9 8) (by decide)
  · exact via 921 574 5 (by decide) cert574
  · exact via 922 559 5 (by decide) cert559
  · exact via 923 575 5 (by decide) cert575
  · exact certified 924 (.path 0 7 3 2 9 8) (by decide)
  · exact via 925 638 2 (by decide) cert638
  · exact via 926 623 2 (by decide) cert623
  · exact via 927 639 2 (by decide) cert639

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group29 (i : Fin 32) : Prohibits (928+i.val) := by
  fin_cases i
  · exact via 928 556 8 (by decide) cert556
  · exact certified 929 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 930 (.path 1 8 4 3 7 9) (by decide)
  · exact via 931 574 8 (by decide) cert574
  · exact via 932 684 2 (by decide) cert684
  · exact certified 933 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 934 (.path 1 8 4 3 7 9) (by decide)
  · exact via 935 701 2 (by decide) cert701
  · exact via 936 716 2 (by decide) cert716
  · exact certified 937 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 938 (.path 1 8 4 3 7 9) (by decide)
  · exact via 939 733 2 (by decide) cert733
  · exact via 940 748 2 (by decide) cert748
  · exact certified 941 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 942 (.path 1 8 4 3 7 9) (by decide)
  · exact via 943 751 6 (by decide) cert751
  · exact certified 944 (.path 0 7 3 2 9 8) (by decide)
  · exact via 945 573 8 (by decide) cert573
  · exact via 946 559 8 (by decide) cert559
  · exact via 947 575 8 (by decide) cert575
  · exact certified 948 (.path 0 7 3 2 9 8) (by decide)
  · exact via 949 701 8 (by decide) cert701
  · exact via 950 687 2 (by decide) cert687
  · exact via 951 703 2 (by decide) cert703
  · exact certified 952 (.path 0 7 3 2 9 8) (by decide)
  · exact via 953 733 11 (by decide) cert733
  · exact via 954 719 2 (by decide) cert719
  · exact via 955 735 2 (by decide) cert735
  · exact certified 956 (.path 0 7 3 2 9 8) (by decide)
  · exact via 957 766 2 (by decide) cert766
  · exact via 958 751 2 (by decide) cert751
  · exact via 959 767 2 (by decide) cert767

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group30 (i : Fin 32) : Prohibits (960+i.val) := by
  fin_cases i
  · exact via 960 556 11 (by decide) cert556
  · exact certified 961 (.path 0 7 8 11 9 2) (by decide)
  · exact certified 962 (.path 0 7 9 11 8 4) (by decide)
  · exact via 963 574 11 (by decide) cert574
  · exact via 964 716 5 (by decide) cert716
  · exact certified 965 (.path 0 7 8 11 9 2) (by decide)
  · exact certified 966 (.path 0 7 9 11 8 4) (by decide)
  · exact via 967 733 5 (by decide) cert733
  · exact via 968 684 5 (by decide) cert684
  · exact certified 969 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 970 (.path 1 8 4 3 7 9) (by decide)
  · exact via 971 701 5 (by decide) cert701
  · exact via 972 748 5 (by decide) cert748
  · exact certified 973 (.path 1 8 7 10 9 5) (by decide)
  · exact certified 974 (.path 1 8 4 3 7 9) (by decide)
  · exact via 975 751 9 (by decide) cert751
  · exact certified 976 (.path 0 7 3 2 9 8) (by decide)
  · exact via 977 573 11 (by decide) cert573
  · exact via 978 559 11 (by decide) cert559
  · exact via 979 575 11 (by decide) cert575
  · exact certified 980 (.path 0 7 3 2 9 8) (by decide)
  · exact via 981 733 8 (by decide) cert733
  · exact via 982 719 5 (by decide) cert719
  · exact via 983 735 5 (by decide) cert735
  · exact certified 984 (.path 0 7 3 2 9 8) (by decide)
  · exact via 985 701 11 (by decide) cert701
  · exact via 986 687 5 (by decide) cert687
  · exact via 987 703 5 (by decide) cert703
  · exact certified 988 (.path 0 7 3 2 9 8) (by decide)
  · exact via 989 766 5 (by decide) cert766
  · exact via 990 751 5 (by decide) cert751
  · exact via 991 767 5 (by decide) cert767

end Op606Tableau

namespace Op606Tableau

set_option maxHeartbeats 5000000 in
theorem group31 (i : Fin 32) : Prohibits (992+i.val) := by
  fin_cases i
  · exact via 992 620 1 (by decide) cert620
  · exact certified 993 (.path 0 7 8 11 9 2) (by decide)
  · exact certified 994 (.path 0 7 9 11 8 4) (by decide)
  · exact via 995 638 1 (by decide) cert638
  · exact via 996 748 4 (by decide) cert748
  · exact certified 997 (.path 0 7 8 11 9 2) (by decide)
  · exact certified 998 (.path 0 7 9 11 8 4) (by decide)
  · exact via 999 766 4 (by decide) cert766
  · exact via 1000 748 1 (by decide) cert748
  · exact certified 1001 (.path 2 9 5 0 7 8) (by decide)
  · exact certified 1002 (.path 1 8 4 3 7 9) (by decide)
  · exact via 1003 766 1 (by decide) cert766
  · exact cert1004
  · exact cert1005
  · exact certified 1006 (.path 1 8 4 3 7 9) (by decide)
  · exact cert1007
  · exact certified 1008 (.path 0 7 3 2 9 8) (by decide)
  · exact via 1009 623 1 (by decide) cert623
  · exact via 1010 623 8 (by decide) cert623
  · exact via 1011 639 1 (by decide) cert639
  · exact certified 1012 (.path 0 7 3 2 9 8) (by decide)
  · exact via 1013 751 4 (by decide) cert751
  · exact via 1014 751 8 (by decide) cert751
  · exact via 1015 767 4 (by decide) cert767
  · exact certified 1016 (.path 0 7 3 2 9 8) (by decide)
  · exact via 1017 751 1 (by decide) cert751
  · exact via 1018 751 11 (by decide) cert751
  · exact via 1019 767 1 (by decide) cert767
  · exact certified 1020 (.path 0 7 3 2 9 8) (by decide)
  · exact via 1021 1007 1 (by decide) cert1007
  · exact via 1022 1007 2 (by decide) cert1007
  · exact cert1023

end Op606Tableau

namespace Op606Tableau
theorem all_diagrams (code : Fin 1024) : Prohibits code.val := by
  let hi : Fin 32 := ⟨code.val/32,by have:=code.isLt; omega⟩
  let lo : Fin 32 := ⟨code.val%32,Nat.mod_lt _ (by decide)⟩
  have all (a b : Fin 32) : Prohibits (32*a.val+b.val) := by
    fin_cases a
    · exact group0 b
    · exact group1 b
    · exact group2 b
    · exact group3 b
    · exact group4 b
    · exact group5 b
    · exact group6 b
    · exact group7 b
    · exact group8 b
    · exact group9 b
    · exact group10 b
    · exact group11 b
    · exact group12 b
    · exact group13 b
    · exact group14 b
    · exact group15 b
    · exact group16 b
    · exact group17 b
    · exact group18 b
    · exact group19 b
    · exact group20 b
    · exact group21 b
    · exact group22 b
    · exact group23 b
    · exact group24 b
    · exact group25 b
    · exact group26 b
    · exact group27 b
    · exact group28 b
    · exact group29 b
    · exact group30 b
    · exact group31 b
  have eq : 32*hi.val+lo.val=code.val := by change 32*(code.val/32)+code.val%32=code.val; omega
  intro V G x arena real
  apply @all hi lo V G x arena
  rwa [eq]
end Op606Tableau

theorem pk_free_six_hole_singleton_deep_robber_of_antipodal_or_alternating_exits {V : Type*}
    (G : SimpleGraph V) (hc : G.Connected) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (r : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (types : ∀ z, G.Adj r z → (∃ a : Fin 3, Op606Pure.signature f a z) ∨
      ∃ e : Fin 2, ∀ i : Fin 6, G.Adj z (f i) ↔ i.val%2=e.val) :
    CopsCanWinFrom G 3 (Op606Rotation.block f) r := by
  exact Op606Tableau.of_diagrams G hc hp f r far types Op606Tableau.all_diagrams
