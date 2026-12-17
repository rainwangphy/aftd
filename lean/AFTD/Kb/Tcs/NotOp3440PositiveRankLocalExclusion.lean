import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440ComponentSignatureObstruction
import AFTD.Kb.Tcs.Op3440IncidentParitySpace
import AFTD.Kb.Tcs.Op3440BlueTwinReduction
import AFTD.Kb.Tcs.Op3440CommonTrackModel
import AFTD.Kb.Tcs.Op3440LinkSignatureExchange
import AFTD.Kb.Tcs.Op3440SwitchingIncidenceTest
import AFTD.Kb.Tcs.Op3440PinnedTourParity
import AFTD.Kb.Tcs.Op3440MatchingSupport
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.V

/-!
# not_op3440_positive_rank_local_exclusion

Topic: graphs   Node: c79d1ad94675

Provenance: helper lemma. OP-3440, arXiv:2612.14683 Conjecture 1. Campaign session 7, localizing the positive-rank component problem. Stronger test suggested by experiments 64498, 64503 and 64504. The local obstruction lemma implies the earlier positive rank component target from a positive answer.

The sites have two cyclic orders with distinct tracks even for parallel steps. At a reference track take the binary matrix of op3440_incident_parity_space. Require positive rank and a graph F on tracks that admits no nonempty matching of simultaneous switches as in op3440_blue_twin_matching. A valid coloring partitions the tracks into two Hamilton cycles, encoded by some incident pins. A split at one of three tracks is a valid coloring giving it one color and both other tracks the other color. For some n≥2 on Fin n, a component of F contains two tracks differently colored in every valid coloring or three tracks admitting all three splits, possibly with different colorings.
-/

set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
namespace OP3440.Check11
open Finset Shade Trace Cord

abbrev V := Fin 11
abbrev E := Bool × V
abbrev Col := E → Bool
def s : Bool → V → V
  | false => ![1,2,3,4,5,6,7,8,9,10,0]
  | true => ![1,3,4,6,0,7,8,10,9,5,2]
def dst (e : E) := s e.1 e.2
def root : V := 1
def pins (d : Bool) : E := (false,if d then 1 else 0)

lemma orders : Orders s := by
  have single : ∀ d : Bool, ∀ i j, s d i=s d j → i=j := by decide +kernel
  have reach : ∀ d : Bool, ∀ i j : V, ∃ k : Fin 11, (s d)^[k.val] i=j := by decide +kernel
  refine ⟨by decide +kernel,fun d i j => single d i j,?_⟩
  intro d f b eq v
  obtain ⟨k,hk⟩ := reach d v b
  suffices ∀ l : ℕ, (s d)^[l] v=b → f v=f b from this _ hk
  clear hk k
  intro l
  induction l generalizing v with
  | zero => intro h;exact congrArg f h
  | succ l ih =>
    intro h
    by_cases e : v=b
    · rw [e]
    rw [Function.iterate_succ_apply] at h
    exact (eq v e).trans (ih (s d v) h)

lemma pins_mem (d : Bool) : pins d ∈ stars s root := by
  cases d
  · exact second s 0 false
  · exact first s 1 false

def color (k : ℕ) (e : E) : Bool := k.testBit (if e.1 then e.2.val+11 else e.2.val)
def side (k : ℕ) (v : V) : Bool := k.testBit v.val
def cross (k : ℕ) (e : E) := side k e.2 ≠ side k (dst e)
instance (k : ℕ) (e : E) : Decidable (cross k e) := by unfold cross;infer_instance

def plain : Col := fun _ => false
def two (x y : E) : Col := fun e => decide (e=x ∨ e=y)
def face (m A : Col) (v : V) (e : E) :=
  if m e = true ∧ v≠e.2 then !(A e) else A e
def full (m A : Col) : Prop :=
  ∀ v d, (atColor (stars s) (face m A v) v d).card=2
def port (A : Col) (d : Bool) (e : E) := if A e=d then e.2 else dst e
def cuts (m A : Col) (ex : ℕ → Bool → Prop) : Prop :=
  ∀ (k : ℕ) (v w : V), side k v ≠ side k w → ∀ d, ex k d ∨
    ∃ e, m e=false ∧ cross k e ∧ A e=d

lemma three {m A : Col} (h : full m A) (v : V) (d : Bool) (x y z : E)
    (ok : x≠y ∧ x≠z ∧ y≠z ∧ (x.2=v ∨ dst x=v) ∧ (y.2=v ∨ dst y=v) ∧ (z.2=v ∨ dst z=v))
    (a : face m A v x=d) (b : face m A v y=d) (c : face m A v z=d) : False := by
  obtain ⟨xy,xz,yz,i,j,k⟩ := ok
  have sub : ({x,y,z} : Finset E) ⊆ atColor (stars s) (face m A v) v d := by
    rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_filter.mpr ⟨(inc v x).mpr i,a⟩,mem_filter.mpr ⟨(inc v y).mpr j,b⟩,
      mem_filter.mpr ⟨(inc v z).mpr k,c⟩⟩
  have t := card_le_card sub
  rw [h,card_insert_of_notMem (by simp [xy,xz]),card_pair yz] at t
  omega

lemma block {m A : Col} {ex : ℕ → Bool → Prop} (h : cuts m A ex)
    (k : ℕ) (v w : V) (neq : side k v ≠ side k w) (d : Bool) (no : ¬ex k d) (L : List E)
    (all : ∀ e, m e=false → cross k e → e∈L)
    (bad : ∀ e ∈ L, A e ≠ d) : False := by
  obtain ⟨e,he,cr,c⟩ := (h k v w neq d).resolve_left no
  exact bad _ (all e he cr) c

lemma pair_cuts {A : Col} (h : Shade.pair (stars s) root pins A) :
    cuts plain A (fun _ _ => False) := by
  intro k v w ne d
  right
  by_contra! bad
  let b (i : V) : ZMod 2 := if side k i then 1 else 0
  let B (e : E) := if A e=d then b e.2 else 0
  have atSite (i : V) (e : E) (he : e ∈ stars s i) (ae : A e=d) : B e = b i := by
    have c : side k e.2=side k (dst e) :=
      Classical.byContradiction fun u => bad e rfl u ae
    unfold B;rw [if_pos ae]
    rcases (inc _ _).mp he with u|u
    · rw [u]
    · change dst e=i at u
      rw [←u];unfold b;rw [c]
  have same := (tied_iff h.1).mp h.2 B (by
    intro i _ e he f hf eq
    by_cases q : A f=d
    · exact (atSite i e he (eq.trans q)).trans (atSite i f hf q).symm
    simp [B,eq,q])
  have eq (i : V) : b i = B (pins d) := by
    obtain ⟨e,he⟩ := card_pos.mp (show 0<(atColor (stars s) A i d).card by rw [h.1.2];decide)
    obtain ⟨hi,hd⟩ := mem_filter.mp he
    rw [←atSite i e hi hd,same e,hd]
  have t := (eq v).trans (eq w).symm
  unfold b at t
  apply ne
  cases h1 : side k v <;> cases h2 : side k w <;> simp [h1,h2] at t ⊢

def word (i : Fin 9) := color (![4094,200542,1445214,94122,1338794,1535242,2214826,3459498,3655946] i)

def par : Fin 9 → E → E :=
  ![(fun e : E => if e.1 then ![(false,10),(true,3),(true,4),(true,6),(false,0),(true,7),(true,8),(true,10),(true,9),(true,5),(true,2)] e.2 else ![(false,0),(false,1),(false,1),(false,2),(false,3),(false,4),(false,5),(false,6),(false,7),(false,8),(false,9)] e.2),
    (fun e : E => if e.1 then ![(false,10),(true,3),(true,4),(false,5),(false,0),(false,4),(false,6),(true,10),(false,7),(true,8),(true,2)] e.2 else ![(false,0),(false,1),(false,1),(false,2),(false,3),(true,9),(true,5),(true,7),(true,6),(false,8),(false,9)] e.2),
    (fun e : E => if e.1 then ![(false,10),(true,3),(true,4),(false,5),(false,0),(false,7),(false,8),(false,6),(false,9),(false,4),(true,2)] e.2 else ![(false,0),(false,1),(false,1),(false,2),(false,3),(true,5),(true,6),(true,8),(true,9),(true,10),(true,7)] e.2),
    (fun e : E => if e.1 then ![(false,10),(false,2),(false,1),(false,3),(false,0),(false,5),(true,8),(false,6),(true,9),(false,4),(true,7)] e.2 else ![(false,0),(false,1),(true,10),(true,2),(true,4),(true,3),(true,6),(true,5),(false,7),(false,8),(false,9)] e.2),
    (fun e : E => if e.1 then ![(false,10),(false,2),(false,1),(false,3),(false,0),(false,4),(false,6),(false,7),(true,6),(false,5),(false,9)] e.2 else ![(false,0),(false,1),(true,10),(true,2),(true,4),(true,3),(true,5),(false,8),(true,9),(true,8),(true,7)] e.2),
    (fun e : E => if e.1 then ![(false,10),(false,2),(false,1),(false,3),(false,0),(true,9),(true,3),(true,5),(false,7),(false,8),(false,9)] e.2 else ![(false,0),(false,1),(true,10),(true,2),(true,4),(false,4),(false,5),(false,6),(true,6),(true,8),(true,7)] e.2),
    (fun e : E => if e.1 then ![(true,4),(false,2),(false,4),(false,5),(false,3),(false,7),(false,6),(false,10),(true,6),(true,8),(false,1)] e.2 else ![(false,0),(false,1),(true,2),(true,3),(true,9),(true,5),(true,7),(false,8),(false,9),(true,10),(false,0)] e.2),
    (fun e : E => if e.1 then ![(true,4),(false,2),(false,4),(false,5),(false,3),(false,6),(true,8),(true,10),(false,9),(false,8),(false,1)] e.2 else ![(false,0),(false,1),(true,2),(true,3),(true,5),(true,9),(true,6),(true,7),(false,7),(false,10),(false,0)] e.2),
    (fun e : E => if e.1 then ![(true,4),(false,2),(false,4),(true,6),(false,3),(true,7),(false,8),(true,10),(false,9),(true,5),(false,1)] e.2 else ![(false,0),(false,1),(true,2),(true,3),(false,5),(false,6),(false,7),(true,8),(true,9),(false,10),(false,0)] e.2)]

def site : Fin 9 → E → V :=
  ![(fun e : E => if e.1 then ![0,3,4,6,0,7,8,10,9,5,2] e.2 else ![1,1,2,3,4,5,6,7,8,9,10] e.2),
    (fun e : E => if e.1 then ![0,3,4,6,0,5,6,10,8,9,2] e.2 else ![1,1,2,3,4,5,7,7,8,9,10] e.2),
    (fun e : E => if e.1 then ![0,3,4,6,0,7,8,7,9,5,2] e.2 else ![1,1,2,3,4,5,6,8,9,10,10] e.2),
    (fun e : E => if e.1 then ![0,3,2,3,0,5,8,7,9,5,10] e.2 else ![1,1,2,4,4,6,6,7,8,9,10] e.2),
    (fun e : E => if e.1 then ![0,3,2,3,0,5,6,7,8,5,10] e.2 else ![1,1,2,4,4,6,7,8,9,9,10] e.2),
    (fun e : E => if e.1 then ![0,3,2,3,0,5,6,7,8,9,10] e.2 else ![1,1,2,4,4,5,6,7,8,9,10] e.2),
    (fun e : E => if e.1 then ![0,3,4,6,4,7,6,10,8,9,2] e.2 else ![1,1,2,3,5,5,7,8,9,10,0] e.2),
    (fun e : E => if e.1 then ![0,3,4,6,4,7,8,10,9,9,2] e.2 else ![1,1,2,3,5,5,6,7,8,10,0] e.2),
    (fun e : E => if e.1 then ![0,3,4,6,4,7,8,10,9,5,2] e.2 else ![1,1,2,3,5,6,7,8,9,10,0] e.2)]

def ht : Fin 9 → E → ℕ :=
  ![(fun e : E => if e.1 then ![10,10,2,9,1,5,8,4,7,6,3] e.2 else ![0,0,1,2,3,4,5,6,7,8,9] e.2),
    (fun e : E => if e.1 then ![10,10,2,9,1,4,6,4,6,7,3] e.2 else ![0,0,1,2,3,8,5,5,7,8,9] e.2),
    (fun e : E => if e.1 then ![10,10,2,9,1,7,6,8,5,4,3] e.2 else ![0,0,1,2,3,8,7,6,5,4,9] e.2),
    (fun e : E => if e.1 then ![10,10,1,3,1,5,5,7,4,3,8] e.2 else ![0,0,9,2,2,4,6,6,7,8,9] e.2),
    (fun e : E => if e.1 then ![10,10,1,3,1,3,5,8,6,5,8] e.2 else ![0,0,9,2,2,4,4,7,6,7,9] e.2),
    (fun e : E => if e.1 then ![10,10,1,3,1,7,4,8,6,6,8] e.2 else ![0,0,9,2,2,3,4,5,5,7,9] e.2),
    (fun e : E => if e.1 then ![10,10,8,7,9,5,4,2,5,6,1] e.2 else ![0,0,9,8,7,6,3,4,3,2,1] e.2),
    (fun e : E => if e.1 then ![10,10,8,7,9,6,4,2,3,5,1] e.2 else ![0,0,9,8,7,6,5,3,4,2,1] e.2),
    (fun e : E => if e.1 then ![10,10,8,7,9,3,6,2,3,4,1] e.2 else ![0,0,9,8,7,6,5,4,5,2,1] e.2)]


lemma rows : ∀ i : Fin 9, ∀ v d, (atColor (stars s) (word i) v d).card=2 := by
  decide +kernel

lemma chains : ∀ i : Fin 9, ∀ e, e = pins (word i e) ∨
    (site i e ≠ root ∧ (e.2=site i e ∨ dst e=site i e) ∧
     ((par i e).2=site i e ∨ dst (par i e)=site i e) ∧
     word i e=word i (par i e) ∧ ht i (par i e)<ht i e) := by decide +kernel

lemma good (i : Fin 9) : Shade.pair (stars s) root pins (word i) := by
  have bal : balanced (stars s) pins (word i) :=
    ⟨(show ∀ j d, word j (pins d)=d by decide +kernel) i,rows i⟩
  refine ⟨bal,(tied_iff bal).mpr ?_⟩
  intro B he e
  suffices ∀ n, ∀ x, ht i x < n → B x=B (pins (word i x)) from this _ e (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro x hx;omega
  | succ n ih =>
    intro x hx
    rcases chains i x with h|⟨nr,ax,ay,eq,lt⟩
    · exact congrArg B h
    rw [he _ nr _ ((inc _ _).mpr ax) _ ((inc _ _).mpr ay) eq,ih _ (by omega),eq]

lemma inj : Function.Injective word := by
  have sep : ∀ i j : Fin 9, i≠j → ∃ e, word i e ≠ word j e := by decide +kernel
  intro i j h
  by_contra ne
  obtain ⟨e,he⟩ := sep i j ne
  exact he (congrFun h e)


lemma exhaust {A : Col} (row : full plain A) (conn : cuts plain A (fun _ _ => False))
    (p0 : A (false,0)=false) (p1 : A (false,1)=true) (p8 : A (false,8)=true)
    (out : ∀ j, A ≠ word j) : False := by
  have h0 (z0 : A (false,0)=true) : False := by
    exact Bool.false_ne_true (p0.symm.trans z0)
  have h1 (z0 : A (false,1)=false) : False := by
    exact (Ne.symm Bool.false_ne_true) (p1.symm.trans z0)
  have h2 (z0 : A (false,8)=false) : False := by
    exact (Ne.symm Bool.false_ne_true) (p8.symm.trans z0)
  have h4 (z0 : A (false,0)=false) (z1 : A (false,10)=false) (z2 : A (true,0)=false) : False := by
    exact three row 0 false (false,0) (false,10) (true,0) (by decide) z0 z1 z2
  have h6 (z0 : A (false,0)=false) (z1 : A (false,10)=false) (z2 : A (true,4)=false) : False := by
    exact three row 0 false (false,0) (false,10) (true,4) (by decide) z0 z1 z2
  have h8 (z0 : A (false,0)=false) (z1 : A (true,0)=false) (z2 : A (true,4)=false) : False := by
    exact three row 0 false (false,0) (true,0) (true,4) (by decide) z0 z1 z2
  have h9 (z0 : A (false,10)=true) (z1 : A (true,0)=true) (z2 : A (true,4)=true) : False := by
    exact three row 0 true (false,10) (true,0) (true,4) (by decide) z0 z1 z2
  have h16 (z0 : A (false,0)=false) (z1 : A (true,0)=false) (z2 : A (true,1)=false) : False := by
    exact three row 1 false (false,0) (true,0) (true,1) (by decide) z0 z1 z2
  have h17 (z0 : A (false,1)=true) (z1 : A (true,0)=true) (z2 : A (true,1)=true) : False := by
    exact three row 1 true (false,1) (true,0) (true,1) (by decide) z0 z1 z2
  have h19 (z0 : A (false,1)=true) (z1 : A (false,2)=true) (z2 : A (true,2)=true) : False := by
    exact three row 2 true (false,1) (false,2) (true,2) (by decide) z0 z1 z2
  have h21 (z0 : A (false,1)=true) (z1 : A (false,2)=true) (z2 : A (true,10)=true) : False := by
    exact three row 2 true (false,1) (false,2) (true,10) (by decide) z0 z1 z2
  have h23 (z0 : A (false,1)=true) (z1 : A (true,2)=true) (z2 : A (true,10)=true) : False := by
    exact three row 2 true (false,1) (true,2) (true,10) (by decide) z0 z1 z2
  have h28 (z0 : A (false,2)=false) (z1 : A (false,3)=false) (z2 : A (true,1)=false) : False := by
    exact three row 3 false (false,2) (false,3) (true,1) (by decide) z0 z1 z2
  have h32 (z0 : A (false,2)=false) (z1 : A (true,1)=false) (z2 : A (true,3)=false) : False := by
    exact three row 3 false (false,2) (true,1) (true,3) (by decide) z0 z1 z2
  have h34 (z0 : A (false,3)=false) (z1 : A (true,1)=false) (z2 : A (true,3)=false) : False := by
    exact three row 3 false (false,3) (true,1) (true,3) (by decide) z0 z1 z2
  have h35 (z0 : A (false,3)=true) (z1 : A (false,4)=true) (z2 : A (true,2)=true) : False := by
    exact three row 4 true (false,3) (false,4) (true,2) (by decide) z0 z1 z2
  have h37 (z0 : A (false,3)=true) (z1 : A (false,4)=true) (z2 : A (true,4)=true) : False := by
    exact three row 4 true (false,3) (false,4) (true,4) (by decide) z0 z1 z2
  have h38 (z0 : A (false,3)=false) (z1 : A (false,4)=false) (z2 : A (true,4)=false) : False := by
    exact three row 4 false (false,3) (false,4) (true,4) (by decide) z0 z1 z2
  have h42 (z0 : A (false,4)=false) (z1 : A (true,2)=false) (z2 : A (true,4)=false) : False := by
    exact three row 4 false (false,4) (true,2) (true,4) (by decide) z0 z1 z2
  have h43 (z0 : A (false,4)=true) (z1 : A (false,5)=true) (z2 : A (true,5)=true) : False := by
    exact three row 5 true (false,4) (false,5) (true,5) (by decide) z0 z1 z2
  have h44 (z0 : A (false,4)=false) (z1 : A (false,5)=false) (z2 : A (true,5)=false) : False := by
    exact three row 5 false (false,4) (false,5) (true,5) (by decide) z0 z1 z2
  have h45 (z0 : A (false,4)=true) (z1 : A (false,5)=true) (z2 : A (true,9)=true) : False := by
    exact three row 5 true (false,4) (false,5) (true,9) (by decide) z0 z1 z2
  have h46 (z0 : A (false,4)=false) (z1 : A (false,5)=false) (z2 : A (true,9)=false) : False := by
    exact three row 5 false (false,4) (false,5) (true,9) (by decide) z0 z1 z2
  have h47 (z0 : A (false,4)=true) (z1 : A (true,5)=true) (z2 : A (true,9)=true) : False := by
    exact three row 5 true (false,4) (true,5) (true,9) (by decide) z0 z1 z2
  have h48 (z0 : A (false,4)=false) (z1 : A (true,5)=false) (z2 : A (true,9)=false) : False := by
    exact three row 5 false (false,4) (true,5) (true,9) (by decide) z0 z1 z2
  have h50 (z0 : A (false,5)=false) (z1 : A (true,5)=false) (z2 : A (true,9)=false) : False := by
    exact three row 5 false (false,5) (true,5) (true,9) (by decide) z0 z1 z2
  have h51 (z0 : A (false,5)=true) (z1 : A (false,6)=true) (z2 : A (true,3)=true) : False := by
    exact three row 6 true (false,5) (false,6) (true,3) (by decide) z0 z1 z2
  have h52 (z0 : A (false,5)=false) (z1 : A (false,6)=false) (z2 : A (true,3)=false) : False := by
    exact three row 6 false (false,5) (false,6) (true,3) (by decide) z0 z1 z2
  have h54 (z0 : A (false,5)=false) (z1 : A (false,6)=false) (z2 : A (true,6)=false) : False := by
    exact three row 6 false (false,5) (false,6) (true,6) (by decide) z0 z1 z2
  have h55 (z0 : A (false,5)=true) (z1 : A (true,3)=true) (z2 : A (true,6)=true) : False := by
    exact three row 6 true (false,5) (true,3) (true,6) (by decide) z0 z1 z2
  have h56 (z0 : A (false,5)=false) (z1 : A (true,3)=false) (z2 : A (true,6)=false) : False := by
    exact three row 6 false (false,5) (true,3) (true,6) (by decide) z0 z1 z2
  have h57 (z0 : A (false,6)=true) (z1 : A (true,3)=true) (z2 : A (true,6)=true) : False := by
    exact three row 6 true (false,6) (true,3) (true,6) (by decide) z0 z1 z2
  have h58 (z0 : A (false,6)=false) (z1 : A (true,3)=false) (z2 : A (true,6)=false) : False := by
    exact three row 6 false (false,6) (true,3) (true,6) (by decide) z0 z1 z2
  have h59 (z0 : A (false,6)=true) (z1 : A (false,7)=true) (z2 : A (true,5)=true) : False := by
    exact three row 7 true (false,6) (false,7) (true,5) (by decide) z0 z1 z2
  have h60 (z0 : A (false,6)=false) (z1 : A (false,7)=false) (z2 : A (true,5)=false) : False := by
    exact three row 7 false (false,6) (false,7) (true,5) (by decide) z0 z1 z2
  have h61 (z0 : A (false,6)=true) (z1 : A (false,7)=true) (z2 : A (true,7)=true) : False := by
    exact three row 7 true (false,6) (false,7) (true,7) (by decide) z0 z1 z2
  have h62 (z0 : A (false,6)=false) (z1 : A (false,7)=false) (z2 : A (true,7)=false) : False := by
    exact three row 7 false (false,6) (false,7) (true,7) (by decide) z0 z1 z2
  have h64 (z0 : A (false,6)=false) (z1 : A (true,5)=false) (z2 : A (true,7)=false) : False := by
    exact three row 7 false (false,6) (true,5) (true,7) (by decide) z0 z1 z2
  have h65 (z0 : A (false,7)=true) (z1 : A (true,5)=true) (z2 : A (true,7)=true) : False := by
    exact three row 7 true (false,7) (true,5) (true,7) (by decide) z0 z1 z2
  have h66 (z0 : A (false,7)=false) (z1 : A (true,5)=false) (z2 : A (true,7)=false) : False := by
    exact three row 7 false (false,7) (true,5) (true,7) (by decide) z0 z1 z2
  have h67 (z0 : A (false,7)=true) (z1 : A (false,8)=true) (z2 : A (true,6)=true) : False := by
    exact three row 8 true (false,7) (false,8) (true,6) (by decide) z0 z1 z2
  have h69 (z0 : A (false,7)=true) (z1 : A (false,8)=true) (z2 : A (true,8)=true) : False := by
    exact three row 8 true (false,7) (false,8) (true,8) (by decide) z0 z1 z2
  have h72 (z0 : A (false,7)=false) (z1 : A (true,6)=false) (z2 : A (true,8)=false) : False := by
    exact three row 8 false (false,7) (true,6) (true,8) (by decide) z0 z1 z2
  have h73 (z0 : A (false,8)=true) (z1 : A (true,6)=true) (z2 : A (true,8)=true) : False := by
    exact three row 8 true (false,8) (true,6) (true,8) (by decide) z0 z1 z2
  have h75 (z0 : A (false,8)=true) (z1 : A (false,9)=true) (z2 : A (true,8)=true) : False := by
    exact three row 9 true (false,8) (false,9) (true,8) (by decide) z0 z1 z2
  have h77 (z0 : A (false,8)=true) (z1 : A (false,9)=true) (z2 : A (true,9)=true) : False := by
    exact three row 9 true (false,8) (false,9) (true,9) (by decide) z0 z1 z2
  have h79 (z0 : A (false,8)=true) (z1 : A (true,8)=true) (z2 : A (true,9)=true) : False := by
    exact three row 9 true (false,8) (true,8) (true,9) (by decide) z0 z1 z2
  have h82 (z0 : A (false,9)=false) (z1 : A (true,8)=false) (z2 : A (true,9)=false) : False := by
    exact three row 9 false (false,9) (true,8) (true,9) (by decide) z0 z1 z2
  have h83 (z0 : A (false,9)=true) (z1 : A (false,10)=true) (z2 : A (true,7)=true) : False := by
    exact three row 10 true (false,9) (false,10) (true,7) (by decide) z0 z1 z2
  have h84 (z0 : A (false,9)=false) (z1 : A (false,10)=false) (z2 : A (true,7)=false) : False := by
    exact three row 10 false (false,9) (false,10) (true,7) (by decide) z0 z1 z2
  have h85 (z0 : A (false,9)=true) (z1 : A (false,10)=true) (z2 : A (true,10)=true) : False := by
    exact three row 10 true (false,9) (false,10) (true,10) (by decide) z0 z1 z2
  have h86 (z0 : A (false,9)=false) (z1 : A (false,10)=false) (z2 : A (true,10)=false) : False := by
    exact three row 10 false (false,9) (false,10) (true,10) (by decide) z0 z1 z2
  have h87 (z0 : A (false,9)=true) (z1 : A (true,7)=true) (z2 : A (true,10)=true) : False := by
    exact three row 10 true (false,9) (true,7) (true,10) (by decide) z0 z1 z2
  have h88 (z0 : A (false,9)=false) (z1 : A (true,7)=false) (z2 : A (true,10)=false) : False := by
    exact three row 10 false (false,9) (true,7) (true,10) (by decide) z0 z1 z2
  have h89 (z0 : A (false,10)=true) (z1 : A (true,7)=true) (z2 : A (true,10)=true) : False := by
    exact three row 10 true (false,10) (true,7) (true,10) (by decide) z0 z1 z2
  have h90 (z0 : A (false,10)=false) (z1 : A (true,7)=false) (z2 : A (true,10)=false) : False := by
    exact three row 10 false (false,10) (true,7) (true,10) (by decide) z0 z1 z2
  have h91 (z0 : A (false,1)=true) (z1 : A (false,10)=true) (z2 : A (true,1)=true) (z3 : A (true,4)=true) : False := by
    refine block conn 3 0 2 (by decide) false id
      [(false,1),(false,10),(true,1),(true,4)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
    · rw [z3];decide
  have h94 (z0 : A (false,7)=false) (z1 : A (false,9)=false) (z2 : A (true,6)=false) (z3 : A (true,9)=false) : False := by
    refine block conn 768 8 0 (by decide) true id
      [(false,7),(false,9),(true,6),(true,9)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
    · rw [z3];decide
  have h95 (z0 : A (false,4)=true) (z1 : A (false,10)=true) (z2 : A (true,3)=true) (z3 : A (true,10)=true) : False := by
    refine block conn 31 0 5 (by decide) false id
      [(false,4),(false,10),(true,3),(true,10)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
    · rw [z3];decide
  have h96 (z0 : A (false,4)=false) (z1 : A (false,10)=false) (z2 : A (true,3)=false) (z3 : A (true,10)=false) : False := by
    refine block conn 31 0 5 (by decide) true id
      [(false,4),(false,10),(true,3),(true,10)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
    · rw [z3];decide
  have h97 (z0 : A (false,4)=true) (z1 : A (false,9)=true) (z2 : A (true,3)=true) (z3 : A (true,7)=true) : False := by
    refine block conn 992 5 0 (by decide) false id
      [(false,4),(false,9),(true,3),(true,7)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
    · rw [z3];decide
  have h99 (z0 : A (false,0)=false) (z1 : A (false,1)=true) (z2 : A (false,2)=true) (z3 : A (false,3)=true) (z4 : A (false,4)=true) (z5 : A (false,5)=true) (z6 : A (false,6)=true) (z7 : A (false,7)=true) (z8 : A (false,8)=true) (z9 : A (false,9)=true) (z10 : A (false,10)=true) (z11 : A (true,0)=true) (z12 : A (true,1)=false) (z13 : A (true,2)=false) (z14 : A (true,3)=false) (z15 : A (true,4)=false) (z16 : A (true,5)=false) (z17 : A (true,6)=false) (z18 : A (true,7)=false) (z19 : A (true,8)=false) (z20 : A (true,9)=false) (z21 : A (true,10)=false) : False := by
    apply out 0
    funext ⟨b,j⟩
    cases b <;> fin_cases j
    · exact z0
    · exact z1
    · exact z2
    · exact z3
    · exact z4
    · exact z5
    · exact z6
    · exact z7
    · exact z8
    · exact z9
    · exact z10
    · exact z11
    · exact z12
    · exact z13
    · exact z14
    · exact z15
    · exact z16
    · exact z17
    · exact z18
    · exact z19
    · exact z20
    · exact z21
  have h100 (z0 : A (false,0)=false) (z1 : A (false,1)=true) (z2 : A (false,2)=true) (z3 : A (false,3)=true) (z4 : A (false,4)=true) (z5 : A (false,5)=false) (z6 : A (false,6)=true) (z7 : A (false,7)=false) (z8 : A (false,8)=true) (z9 : A (false,9)=true) (z10 : A (false,10)=true) (z11 : A (true,0)=true) (z12 : A (true,1)=false) (z13 : A (true,2)=false) (z14 : A (true,3)=false) (z15 : A (true,4)=false) (z16 : A (true,5)=true) (z17 : A (true,6)=true) (z18 : A (true,7)=false) (z19 : A (true,8)=false) (z20 : A (true,9)=false) (z21 : A (true,10)=false) : False := by
    apply out 1
    funext ⟨b,j⟩
    cases b <;> fin_cases j
    · exact z0
    · exact z1
    · exact z2
    · exact z3
    · exact z4
    · exact z5
    · exact z6
    · exact z7
    · exact z8
    · exact z9
    · exact z10
    · exact z11
    · exact z12
    · exact z13
    · exact z14
    · exact z15
    · exact z16
    · exact z17
    · exact z18
    · exact z19
    · exact z20
    · exact z21
  have h101 (z0 : A (false,0)=false) (z1 : A (false,1)=true) (z2 : A (false,2)=true) (z3 : A (false,3)=true) (z4 : A (false,4)=true) (z5 : A (false,5)=false) (z6 : A (false,6)=true) (z7 : A (false,7)=false) (z8 : A (false,8)=true) (z9 : A (false,9)=false) (z10 : A (false,10)=true) (z11 : A (true,0)=true) (z12 : A (true,1)=false) (z13 : A (true,2)=false) (z14 : A (true,3)=false) (z15 : A (true,4)=false) (z16 : A (true,5)=false) (z17 : A (true,6)=true) (z18 : A (true,7)=true) (z19 : A (true,8)=false) (z20 : A (true,9)=true) (z21 : A (true,10)=false) : False := by
    apply out 2
    funext ⟨b,j⟩
    cases b <;> fin_cases j
    · exact z0
    · exact z1
    · exact z2
    · exact z3
    · exact z4
    · exact z5
    · exact z6
    · exact z7
    · exact z8
    · exact z9
    · exact z10
    · exact z11
    · exact z12
    · exact z13
    · exact z14
    · exact z15
    · exact z16
    · exact z17
    · exact z18
    · exact z19
    · exact z20
    · exact z21
  have h102 (z0 : A (false,0)=false) (z1 : A (false,1)=true) (z2 : A (false,2)=false) (z3 : A (false,3)=true) (z4 : A (false,4)=false) (z5 : A (false,5)=true) (z6 : A (false,6)=false) (z7 : A (false,7)=true) (z8 : A (false,8)=true) (z9 : A (false,9)=true) (z10 : A (false,10)=true) (z11 : A (true,0)=true) (z12 : A (true,1)=false) (z13 : A (true,2)=true) (z14 : A (true,3)=true) (z15 : A (true,4)=false) (z16 : A (true,5)=true) (z17 : A (true,6)=false) (z18 : A (true,7)=false) (z19 : A (true,8)=false) (z20 : A (true,9)=false) (z21 : A (true,10)=false) : False := by
    apply out 3
    funext ⟨b,j⟩
    cases b <;> fin_cases j
    · exact z0
    · exact z1
    · exact z2
    · exact z3
    · exact z4
    · exact z5
    · exact z6
    · exact z7
    · exact z8
    · exact z9
    · exact z10
    · exact z11
    · exact z12
    · exact z13
    · exact z14
    · exact z15
    · exact z16
    · exact z17
    · exact z18
    · exact z19
    · exact z20
    · exact z21
  have h103 (z0 : A (false,0)=false) (z1 : A (false,1)=true) (z2 : A (false,2)=false) (z3 : A (false,3)=true) (z4 : A (false,4)=false) (z5 : A (false,5)=true) (z6 : A (false,6)=false) (z7 : A (false,7)=true) (z8 : A (false,8)=true) (z9 : A (false,9)=false) (z10 : A (false,10)=true) (z11 : A (true,0)=true) (z12 : A (true,1)=false) (z13 : A (true,2)=true) (z14 : A (true,3)=true) (z15 : A (true,4)=false) (z16 : A (true,5)=false) (z17 : A (true,6)=false) (z18 : A (true,7)=true) (z19 : A (true,8)=false) (z20 : A (true,9)=true) (z21 : A (true,10)=false) : False := by
    apply out 4
    funext ⟨b,j⟩
    cases b <;> fin_cases j
    · exact z0
    · exact z1
    · exact z2
    · exact z3
    · exact z4
    · exact z5
    · exact z6
    · exact z7
    · exact z8
    · exact z9
    · exact z10
    · exact z11
    · exact z12
    · exact z13
    · exact z14
    · exact z15
    · exact z16
    · exact z17
    · exact z18
    · exact z19
    · exact z20
    · exact z21
  have h104 (z0 : A (false,0)=false) (z1 : A (false,1)=true) (z2 : A (false,2)=false) (z3 : A (false,3)=true) (z4 : A (false,4)=false) (z5 : A (false,5)=false) (z6 : A (false,6)=false) (z7 : A (false,7)=false) (z8 : A (false,8)=true) (z9 : A (false,9)=false) (z10 : A (false,10)=true) (z11 : A (true,0)=true) (z12 : A (true,1)=false) (z13 : A (true,2)=true) (z14 : A (true,3)=true) (z15 : A (true,4)=false) (z16 : A (true,5)=true) (z17 : A (true,6)=true) (z18 : A (true,7)=true) (z19 : A (true,8)=false) (z20 : A (true,9)=true) (z21 : A (true,10)=false) : False := by
    apply out 5
    funext ⟨b,j⟩
    cases b <;> fin_cases j
    · exact z0
    · exact z1
    · exact z2
    · exact z3
    · exact z4
    · exact z5
    · exact z6
    · exact z7
    · exact z8
    · exact z9
    · exact z10
    · exact z11
    · exact z12
    · exact z13
    · exact z14
    · exact z15
    · exact z16
    · exact z17
    · exact z18
    · exact z19
    · exact z20
    · exact z21
  have h105 (z0 : A (false,0)=false) (z1 : A (false,1)=true) (z2 : A (false,2)=false) (z3 : A (false,3)=true) (z4 : A (false,4)=false) (z5 : A (false,5)=true) (z6 : A (false,6)=false) (z7 : A (false,7)=true) (z8 : A (false,8)=true) (z9 : A (false,9)=true) (z10 : A (false,10)=false) (z11 : A (true,0)=true) (z12 : A (true,1)=false) (z13 : A (true,2)=false) (z14 : A (true,3)=true) (z15 : A (true,4)=true) (z16 : A (true,5)=true) (z17 : A (true,6)=false) (z18 : A (true,7)=false) (z19 : A (true,8)=false) (z20 : A (true,9)=false) (z21 : A (true,10)=true) : False := by
    apply out 6
    funext ⟨b,j⟩
    cases b <;> fin_cases j
    · exact z0
    · exact z1
    · exact z2
    · exact z3
    · exact z4
    · exact z5
    · exact z6
    · exact z7
    · exact z8
    · exact z9
    · exact z10
    · exact z11
    · exact z12
    · exact z13
    · exact z14
    · exact z15
    · exact z16
    · exact z17
    · exact z18
    · exact z19
    · exact z20
    · exact z21
  have h106 (z0 : A (false,0)=false) (z1 : A (false,1)=true) (z2 : A (false,2)=false) (z3 : A (false,3)=true) (z4 : A (false,4)=false) (z5 : A (false,5)=true) (z6 : A (false,6)=false) (z7 : A (false,7)=true) (z8 : A (false,8)=true) (z9 : A (false,9)=false) (z10 : A (false,10)=false) (z11 : A (true,0)=true) (z12 : A (true,1)=false) (z13 : A (true,2)=false) (z14 : A (true,3)=true) (z15 : A (true,4)=true) (z16 : A (true,5)=false) (z17 : A (true,6)=false) (z18 : A (true,7)=true) (z19 : A (true,8)=false) (z20 : A (true,9)=true) (z21 : A (true,10)=true) : False := by
    apply out 7
    funext ⟨b,j⟩
    cases b <;> fin_cases j
    · exact z0
    · exact z1
    · exact z2
    · exact z3
    · exact z4
    · exact z5
    · exact z6
    · exact z7
    · exact z8
    · exact z9
    · exact z10
    · exact z11
    · exact z12
    · exact z13
    · exact z14
    · exact z15
    · exact z16
    · exact z17
    · exact z18
    · exact z19
    · exact z20
    · exact z21
  have h107 (z0 : A (false,0)=false) (z1 : A (false,1)=true) (z2 : A (false,2)=false) (z3 : A (false,3)=true) (z4 : A (false,4)=false) (z5 : A (false,5)=false) (z6 : A (false,6)=false) (z7 : A (false,7)=false) (z8 : A (false,8)=true) (z9 : A (false,9)=false) (z10 : A (false,10)=false) (z11 : A (true,0)=true) (z12 : A (true,1)=false) (z13 : A (true,2)=false) (z14 : A (true,3)=true) (z15 : A (true,4)=true) (z16 : A (true,5)=true) (z17 : A (true,6)=true) (z18 : A (true,7)=true) (z19 : A (true,8)=false) (z20 : A (true,9)=true) (z21 : A (true,10)=true) : False := by
    apply out 8
    funext ⟨b,j⟩
    cases b <;> fin_cases j
    · exact z0
    · exact z1
    · exact z2
    · exact z3
    · exact z4
    · exact z5
    · exact z6
    · exact z7
    · exact z8
    · exact z9
    · exact z10
    · exact z11
    · exact z12
    · exact z13
    · exact z14
    · exact z15
    · exact z16
    · exact z17
    · exact z18
    · exact z19
    · exact z20
    · exact z21
  have h108 (z0 : A (true,4)=false) (z1 : A (true,5)=false) (z2 : A (true,6)=false) (z3 : A (true,7)=false) (z4 : A (true,8)=false) (z5 : A (true,9)=false) (z6 : A (true,10)=false) : False := by
    have b0 : A (false,0)=false := Bool.eq_false_of_not_eq_true (fun t => h0 t)
    have b1 : A (false,1)=true := Bool.eq_true_of_not_eq_false (fun t => h1 t)
    have b2 : A (true,0)=true := Bool.eq_true_of_not_eq_false (fun t => h8 b0 t z0)
    have b3 : A (true,1)=false := Bool.eq_false_of_not_eq_true (fun t => h17 b1 b2 t)
    have b4 : A (false,5)=true := Bool.eq_true_of_not_eq_false (fun t => h50 t z1 z5)
    have b5 : A (false,6)=true := Bool.eq_true_of_not_eq_false (fun t => h64 t z1 z3)
    have b6 : A (true,3)=false := Bool.eq_false_of_not_eq_true (fun t => h51 b4 b5 t)
    have b7 : A (false,2)=true := Bool.eq_true_of_not_eq_false (fun t => h32 t b3 b6)
    have b8 : A (false,3)=true := Bool.eq_true_of_not_eq_false (fun t => h34 t b3 b6)
    have b9 : A (false,4)=true := Bool.eq_true_of_not_eq_false (fun t => h48 t z1 z5)
    have b10 : A (false,7)=true := Bool.eq_true_of_not_eq_false (fun t => h66 t z1 z3)
    have b11 : A (false,8)=true := Bool.eq_true_of_not_eq_false (fun t => h2 t)
    have b12 : A (false,9)=true := Bool.eq_true_of_not_eq_false (fun t => h82 t z4 z5)
    have b13 : A (false,10)=true := Bool.eq_true_of_not_eq_false (fun t => h6 b0 t z0)
    have b14 : A (true,2)=false := Bool.eq_false_of_not_eq_true (fun t => h35 b8 b9 t)
    exact h99 b0 b1 b7 b8 b9 b4 b5 b10 b11 b12 b13 b2 b3 b14 b6 z0 z1 z2 z3 z4 z5 z6
  have h109 (z0 : A (true,4)=true) (z1 : A (false,10)=true) : False := by
    have b0 : A (false,1)=true := Bool.eq_true_of_not_eq_false (fun t => h1 t)
    have b1 : A (false,0)=false := Bool.eq_false_of_not_eq_true (fun t => h0 t)
    have b2 : A (true,0)=false := Bool.eq_false_of_not_eq_true (fun t => h9 z1 t z0)
    have b3 : A (true,1)=true := Bool.eq_true_of_not_eq_false (fun t => h16 b1 b2 t)
    exact h91 b0 z1 b3 z0
  have h110 (z0 : A (false,5)=true) (z1 : A (false,4)=true) (z2 : A (true,8)=false) (z3 : A (true,9)=false) (z4 : A (true,10)=false) (z5 : A (true,7)=false) : False := by
    have b0 : A (true,5)=false := Bool.eq_false_of_not_eq_true (fun t => h43 z1 z0 t)
    have b1 : A (false,7)=true := Bool.eq_true_of_not_eq_false (fun t => h66 t b0 z5)
    have b2 : A (false,8)=true := Bool.eq_true_of_not_eq_false (fun t => h2 t)
    have b3 : A (true,6)=false := Bool.eq_false_of_not_eq_true (fun t => h67 b1 b2 t)
    have b4 : A (true,4)=true := Bool.eq_true_of_not_eq_false (fun t => h108 t b0 b3 z5 z2 z3 z4)
    have b5 : A (false,10)=true := Bool.eq_true_of_not_eq_false (fun t => h90 t z5 z4)
    exact h109 b4 b5
  have h111 (z0 : A (true,3)=false) (z1 : A (true,7)=false) (z2 : A (true,8)=false) (z3 : A (true,9)=false) (z4 : A (true,10)=false) : False := by
    have b0 : A (false,0)=false := Bool.eq_false_of_not_eq_true (fun t => h0 t)
    have b1 : A (false,1)=true := Bool.eq_true_of_not_eq_false (fun t => h1 t)
    have b2 : A (false,10)=true := Bool.eq_true_of_not_eq_false (fun t => h90 t z1 z4)
    have b3 : A (true,4)=false := Bool.eq_false_of_not_eq_true (fun t => h109 t b2)
    have b4 : A (true,0)=true := Bool.eq_true_of_not_eq_false (fun t => h8 b0 t b3)
    have b5 : A (true,1)=false := Bool.eq_false_of_not_eq_true (fun t => h17 b1 b4 t)
    have b6 : A (false,2)=true := Bool.eq_true_of_not_eq_false (fun t => h32 t b5 z0)
    have b7 : A (false,3)=true := Bool.eq_true_of_not_eq_false (fun t => h34 t b5 z0)
    have b8 : A (true,2)=false := Bool.eq_false_of_not_eq_true (fun t => h19 b1 b6 t)
    have b9 : A (false,4)=true := Bool.eq_true_of_not_eq_false (fun t => h42 t b8 b3)
    have b10 : A (false,5)=false := Bool.eq_false_of_not_eq_true (fun t => h110 t b9 z2 z3 z4 z1)
    have b11 : A (false,6)=true := Bool.eq_true_of_not_eq_false (fun t => h52 b10 t z0)
    have b12 : A (true,5)=true := Bool.eq_true_of_not_eq_false (fun t => h50 b10 t z3)
    have b13 : A (false,7)=false := Bool.eq_false_of_not_eq_true (fun t => h59 b11 t b12)
    have b14 : A (false,8)=true := Bool.eq_true_of_not_eq_false (fun t => h2 t)
    have b15 : A (false,9)=true := Bool.eq_true_of_not_eq_false (fun t => h82 t z2 z3)
    have b16 : A (true,6)=true := Bool.eq_true_of_not_eq_false (fun t => h56 b10 z0 t)
    exact h100 b0 b1 b6 b7 b9 b10 b11 b13 b14 b15 b2 b4 b5 b8 z0 b3 b12 b16 z1 z2 z3 z4
  have h112 (z0 : A (true,6)=true) (z1 : A (true,7)=false) (z2 : A (true,3)=true) : False := by
    have b0 : A (false,6)=false := Bool.eq_false_of_not_eq_true (fun t => h57 t z2 z0)
    have b1 : A (false,7)=true := Bool.eq_true_of_not_eq_false (fun t => h62 b0 t z1)
    have b2 : A (false,8)=true := Bool.eq_true_of_not_eq_false (fun t => h2 t)
    exact h67 b1 b2 z0
  have h113 (z0 : A (true,7)=false) (z1 : A (true,8)=false) (z2 : A (true,9)=false) (z3 : A (true,10)=false) : False := by
    have b0 : A (false,1)=true := Bool.eq_true_of_not_eq_false (fun t => h1 t)
    have b1 : A (false,0)=false := Bool.eq_false_of_not_eq_true (fun t => h0 t)
    have b2 : A (true,3)=true := Bool.eq_true_of_not_eq_false (fun t => h111 t z0 z1 z2 z3)
    have b3 : A (true,6)=false := Bool.eq_false_of_not_eq_true (fun t => h112 t z0 b2)
    have b4 : A (false,7)=true := Bool.eq_true_of_not_eq_false (fun t => h72 t b3 z1)
    have b5 : A (false,10)=true := Bool.eq_true_of_not_eq_false (fun t => h90 t z0 z3)
    have b6 : A (true,4)=false := Bool.eq_false_of_not_eq_true (fun t => h109 t b5)
    have b7 : A (true,5)=true := Bool.eq_true_of_not_eq_false (fun t => h108 b6 t b3 z0 z1 z2 z3)
    have b8 : A (false,6)=false := Bool.eq_false_of_not_eq_true (fun t => h59 t b4 b7)
    have b9 : A (false,5)=true := Bool.eq_true_of_not_eq_false (fun t => h54 t b8 b3)
    have b10 : A (false,4)=false := Bool.eq_false_of_not_eq_true (fun t => h110 b9 t z1 z2 z3 z0)
    have b11 : A (false,3)=true := Bool.eq_true_of_not_eq_false (fun t => h38 t b10 b6)
    have b12 : A (false,8)=true := Bool.eq_true_of_not_eq_false (fun t => h2 t)
    have b13 : A (false,9)=true := Bool.eq_true_of_not_eq_false (fun t => h82 t z1 z2)
    have b14 : A (true,0)=true := Bool.eq_true_of_not_eq_false (fun t => h8 b1 t b6)
    have b15 : A (true,1)=false := Bool.eq_false_of_not_eq_true (fun t => h17 b0 b14 t)
    have b16 : A (true,2)=true := Bool.eq_true_of_not_eq_false (fun t => h42 b10 t b6)
    have b17 : A (false,2)=true := Bool.eq_true_of_not_eq_false (fun t => h102 b1 b0 t b11 b10 b9 b8 b4 b12 b13 b5 b14 b15 b16 b2 b6 b7 b3 z0 z1 z2 z3)
    exact h19 b0 b17 b16
  have h114 (z0 : A (true,6)=false) (z1 : A (true,7)=true) (z2 : A (true,9)=false) (z3 : A (true,8)=false) : False := by
    have b0 : A (false,7)=true := Bool.eq_true_of_not_eq_false (fun t => h72 t z0 z3)
    have b1 : A (true,5)=false := Bool.eq_false_of_not_eq_true (fun t => h65 b0 t z1)
    have b2 : A (false,4)=true := Bool.eq_true_of_not_eq_false (fun t => h48 t b1 z2)
    have b3 : A (false,9)=true := Bool.eq_true_of_not_eq_false (fun t => h82 t z3 z2)
    have b4 : A (false,6)=false := Bool.eq_false_of_not_eq_true (fun t => h61 t b0 z1)
    have b5 : A (true,3)=true := Bool.eq_true_of_not_eq_false (fun t => h58 b4 t z0)
    exact h97 b2 b3 b5 z1
  have h115 (z0 : A (true,3)=true) (z1 : A (true,6)=true) (z2 : A (true,9)=false) (z3 : A (false,9)=true) (z4 : A (true,7)=true) : False := by
    have b0 : A (false,4)=false := Bool.eq_false_of_not_eq_true (fun t => h97 t z3 z0 z4)
    have b1 : A (false,5)=false := Bool.eq_false_of_not_eq_true (fun t => h55 t z0 z1)
    exact h46 b0 b1 z2
  have h116 (z0 : A (true,8)=false) (z1 : A (true,9)=false) (z2 : A (true,10)=false) : False := by
    have b0 : A (false,1)=true := Bool.eq_true_of_not_eq_false (fun t => h1 t)
    have b1 : A (false,0)=false := Bool.eq_false_of_not_eq_true (fun t => h0 t)
    have b2 : A (false,9)=true := Bool.eq_true_of_not_eq_false (fun t => h82 t z0 z1)
    have b3 : A (true,7)=true := Bool.eq_true_of_not_eq_false (fun t => h113 t z0 z1 z2)
    have b4 : A (false,10)=false := Bool.eq_false_of_not_eq_true (fun t => h83 b2 t b3)
    have b5 : A (true,0)=true := Bool.eq_true_of_not_eq_false (fun t => h4 b1 b4 t)
    have b6 : A (true,1)=false := Bool.eq_false_of_not_eq_true (fun t => h17 b0 b5 t)
    have b7 : A (true,6)=true := Bool.eq_true_of_not_eq_false (fun t => h114 t b3 z1 z0)
    have b8 : A (true,3)=false := Bool.eq_false_of_not_eq_true (fun t => h115 t b7 z1 b2 b3)
    have b9 : A (false,3)=true := Bool.eq_true_of_not_eq_false (fun t => h34 t b6 b8)
    have b10 : A (false,4)=true := Bool.eq_true_of_not_eq_false (fun t => h96 t b4 b8 z2)
    have b11 : A (true,4)=true := Bool.eq_true_of_not_eq_false (fun t => h6 b1 b4 t)
    exact h37 b9 b10 b11
  have h117 (z0 : A (true,9)=false) (z1 : A (true,10)=false) : False := by
    have b0 : A (false,8)=true := Bool.eq_true_of_not_eq_false (fun t => h2 t)
    have b1 : A (true,8)=true := Bool.eq_true_of_not_eq_false (fun t => h116 t z0 z1)
    have b2 : A (false,7)=false := Bool.eq_false_of_not_eq_true (fun t => h69 t b0 b1)
    have b3 : A (false,9)=false := Bool.eq_false_of_not_eq_true (fun t => h75 b0 t b1)
    have b4 : A (true,6)=false := Bool.eq_false_of_not_eq_true (fun t => h73 b0 t b1)
    exact h94 b2 b3 b4 z0
  have h118 (z0 : A (true,6)=false) (z1 : A (true,10)=false) : False := by
    have b0 : A (false,1)=true := Bool.eq_true_of_not_eq_false (fun t => h1 t)
    have b1 : A (false,0)=false := Bool.eq_false_of_not_eq_true (fun t => h0 t)
    have b2 : A (false,8)=true := Bool.eq_true_of_not_eq_false (fun t => h2 t)
    have b3 : A (true,9)=true := Bool.eq_true_of_not_eq_false (fun t => h117 t z1)
    have b4 : A (true,8)=false := Bool.eq_false_of_not_eq_true (fun t => h79 b2 t b3)
    have b5 : A (false,7)=true := Bool.eq_true_of_not_eq_false (fun t => h72 t z0 b4)
    have b6 : A (false,9)=false := Bool.eq_false_of_not_eq_true (fun t => h77 b2 t b3)
    have b7 : A (true,7)=true := Bool.eq_true_of_not_eq_false (fun t => h88 b6 t z1)
    have b8 : A (false,6)=false := Bool.eq_false_of_not_eq_true (fun t => h61 t b5 b7)
    have b9 : A (false,5)=true := Bool.eq_true_of_not_eq_false (fun t => h54 t b8 z0)
    have b10 : A (false,4)=false := Bool.eq_false_of_not_eq_true (fun t => h45 t b9 b3)
    have b11 : A (false,10)=true := Bool.eq_true_of_not_eq_false (fun t => h86 b6 t z1)
    have b12 : A (true,4)=false := Bool.eq_false_of_not_eq_true (fun t => h109 t b11)
    have b13 : A (false,3)=true := Bool.eq_true_of_not_eq_false (fun t => h38 t b10 b12)
    have b14 : A (true,0)=true := Bool.eq_true_of_not_eq_false (fun t => h8 b1 t b12)
    have b15 : A (true,1)=false := Bool.eq_false_of_not_eq_true (fun t => h17 b0 b14 t)
    have b16 : A (true,2)=true := Bool.eq_true_of_not_eq_false (fun t => h42 b10 t b12)
    have b17 : A (true,3)=true := Bool.eq_true_of_not_eq_false (fun t => h58 b8 t z0)
    have b18 : A (true,5)=false := Bool.eq_false_of_not_eq_true (fun t => h65 b5 t b7)
    have b19 : A (false,2)=true := Bool.eq_true_of_not_eq_false (fun t => h103 b1 b0 t b13 b10 b9 b8 b5 b2 b6 b11 b14 b15 b16 b17 b12 b18 z0 b7 b4 b3 z1)
    exact h19 b0 b19 b16
  have h119 (z0 : A (true,3)=true) (z1 : A (true,10)=false) : False := by
    have b0 : A (false,1)=true := Bool.eq_true_of_not_eq_false (fun t => h1 t)
    have b1 : A (false,0)=false := Bool.eq_false_of_not_eq_true (fun t => h0 t)
    have b2 : A (true,6)=true := Bool.eq_true_of_not_eq_false (fun t => h118 t z1)
    have b3 : A (false,6)=false := Bool.eq_false_of_not_eq_true (fun t => h57 t z0 b2)
    have b4 : A (false,8)=true := Bool.eq_true_of_not_eq_false (fun t => h2 t)
    have b5 : A (false,7)=false := Bool.eq_false_of_not_eq_true (fun t => h67 t b4 b2)
    have b6 : A (true,5)=true := Bool.eq_true_of_not_eq_false (fun t => h60 b3 b5 t)
    have b7 : A (true,9)=true := Bool.eq_true_of_not_eq_false (fun t => h117 t z1)
    have b8 : A (false,4)=false := Bool.eq_false_of_not_eq_true (fun t => h47 t b6 b7)
    have b9 : A (false,9)=false := Bool.eq_false_of_not_eq_true (fun t => h77 b4 t b7)
    have b10 : A (false,10)=true := Bool.eq_true_of_not_eq_false (fun t => h86 b9 t z1)
    have b11 : A (true,4)=false := Bool.eq_false_of_not_eq_true (fun t => h109 t b10)
    have b12 : A (false,3)=true := Bool.eq_true_of_not_eq_false (fun t => h38 t b8 b11)
    have b13 : A (false,5)=false := Bool.eq_false_of_not_eq_true (fun t => h55 t z0 b2)
    have b14 : A (true,0)=true := Bool.eq_true_of_not_eq_false (fun t => h8 b1 t b11)
    have b15 : A (true,1)=false := Bool.eq_false_of_not_eq_true (fun t => h17 b0 b14 t)
    have b16 : A (true,2)=true := Bool.eq_true_of_not_eq_false (fun t => h42 b8 t b11)
    have b17 : A (true,7)=true := Bool.eq_true_of_not_eq_false (fun t => h88 b9 t z1)
    have b18 : A (true,8)=false := Bool.eq_false_of_not_eq_true (fun t => h73 b4 b2 t)
    have b19 : A (false,2)=true := Bool.eq_true_of_not_eq_false (fun t => h104 b1 b0 t b12 b8 b13 b3 b5 b4 b9 b10 b14 b15 b16 z0 b11 b6 b2 b17 b18 b7 z1)
    exact h19 b0 b19 b16
  have h120 (z0 : A (true,10)=false) : False := by
    have b0 : A (false,0)=false := Bool.eq_false_of_not_eq_true (fun t => h0 t)
    have b1 : A (false,1)=true := Bool.eq_true_of_not_eq_false (fun t => h1 t)
    have b2 : A (false,8)=true := Bool.eq_true_of_not_eq_false (fun t => h2 t)
    have b3 : A (true,9)=true := Bool.eq_true_of_not_eq_false (fun t => h117 t z0)
    have b4 : A (false,9)=false := Bool.eq_false_of_not_eq_true (fun t => h77 b2 t b3)
    have b5 : A (false,10)=true := Bool.eq_true_of_not_eq_false (fun t => h86 b4 t z0)
    have b6 : A (true,4)=false := Bool.eq_false_of_not_eq_true (fun t => h109 t b5)
    have b7 : A (true,0)=true := Bool.eq_true_of_not_eq_false (fun t => h8 b0 t b6)
    have b8 : A (true,1)=false := Bool.eq_false_of_not_eq_true (fun t => h17 b1 b7 t)
    have b9 : A (true,3)=false := Bool.eq_false_of_not_eq_true (fun t => h119 t z0)
    have b10 : A (false,2)=true := Bool.eq_true_of_not_eq_false (fun t => h32 t b8 b9)
    have b11 : A (false,3)=true := Bool.eq_true_of_not_eq_false (fun t => h34 t b8 b9)
    have b12 : A (true,2)=false := Bool.eq_false_of_not_eq_true (fun t => h19 b1 b10 t)
    have b13 : A (false,4)=true := Bool.eq_true_of_not_eq_false (fun t => h42 t b12 b6)
    have b14 : A (false,5)=false := Bool.eq_false_of_not_eq_true (fun t => h45 b13 t b3)
    have b15 : A (false,6)=true := Bool.eq_true_of_not_eq_false (fun t => h52 b14 t b9)
    have b16 : A (true,6)=true := Bool.eq_true_of_not_eq_false (fun t => h118 t z0)
    have b17 : A (false,7)=false := Bool.eq_false_of_not_eq_true (fun t => h67 t b2 b16)
    have b18 : A (true,5)=false := Bool.eq_false_of_not_eq_true (fun t => h47 b13 t b3)
    have b19 : A (true,7)=true := Bool.eq_true_of_not_eq_false (fun t => h88 b4 t z0)
    have b20 : A (true,8)=false := Bool.eq_false_of_not_eq_true (fun t => h73 b2 b16 t)
    exact h101 b0 b1 b10 b11 b13 b14 b15 b17 b2 b4 b5 b7 b8 b12 b9 b6 b18 b16 b19 b20 b3 z0
  have h121 (z0 : A (true,7)=true) (z1 : A (true,9)=true) (z2 : A (true,6)=true) : False := by
    have b0 : A (false,0)=false := Bool.eq_false_of_not_eq_true (fun t => h0 t)
    have b1 : A (false,1)=true := Bool.eq_true_of_not_eq_false (fun t => h1 t)
    have b2 : A (true,10)=true := Bool.eq_true_of_not_eq_false (fun t => h120 t)
    have b3 : A (false,2)=false := Bool.eq_false_of_not_eq_true (fun t => h21 b1 t b2)
    have b4 : A (false,10)=false := Bool.eq_false_of_not_eq_true (fun t => h89 t z0 b2)
    have b5 : A (true,0)=true := Bool.eq_true_of_not_eq_false (fun t => h4 b0 b4 t)
    have b6 : A (true,1)=false := Bool.eq_false_of_not_eq_true (fun t => h17 b1 b5 t)
    have b7 : A (false,3)=true := Bool.eq_true_of_not_eq_false (fun t => h28 b3 t b6)
    have b8 : A (true,4)=true := Bool.eq_true_of_not_eq_false (fun t => h6 b0 b4 t)
    have b9 : A (false,4)=false := Bool.eq_false_of_not_eq_true (fun t => h37 b7 t b8)
    have b10 : A (true,3)=true := Bool.eq_true_of_not_eq_false (fun t => h32 b3 b6 t)
    have b11 : A (false,5)=false := Bool.eq_false_of_not_eq_true (fun t => h55 t b10 z2)
    have b12 : A (false,6)=false := Bool.eq_false_of_not_eq_true (fun t => h57 t b10 z2)
    have b13 : A (false,8)=true := Bool.eq_true_of_not_eq_false (fun t => h2 t)
    have b14 : A (false,7)=false := Bool.eq_false_of_not_eq_true (fun t => h67 t b13 z2)
    have b15 : A (false,9)=false := Bool.eq_false_of_not_eq_true (fun t => h77 b13 t z1)
    have b16 : A (true,2)=false := Bool.eq_false_of_not_eq_true (fun t => h23 b1 t b2)
    have b17 : A (true,5)=true := Bool.eq_true_of_not_eq_false (fun t => h60 b12 b14 t)
    have b18 : A (true,8)=false := Bool.eq_false_of_not_eq_true (fun t => h73 b13 z2 t)
    exact h107 b0 b1 b3 b7 b9 b11 b12 b14 b13 b15 b4 b5 b6 b16 b10 b8 b17 z2 z0 b18 z1 b2
  have h122 (z0 : A (true,9)=true) (z1 : A (true,6)=true) : False := by
    have b0 : A (false,1)=true := Bool.eq_true_of_not_eq_false (fun t => h1 t)
    have b1 : A (true,10)=true := Bool.eq_true_of_not_eq_false (fun t => h120 t)
    have b2 : A (false,2)=false := Bool.eq_false_of_not_eq_true (fun t => h21 b0 t b1)
    have b3 : A (false,0)=false := Bool.eq_false_of_not_eq_true (fun t => h0 t)
    have b4 : A (false,8)=true := Bool.eq_true_of_not_eq_false (fun t => h2 t)
    have b5 : A (false,9)=false := Bool.eq_false_of_not_eq_true (fun t => h77 b4 t z0)
    have b6 : A (true,7)=false := Bool.eq_false_of_not_eq_true (fun t => h121 t z0 z1)
    have b7 : A (false,10)=true := Bool.eq_true_of_not_eq_false (fun t => h84 b5 t b6)
    have b8 : A (true,4)=false := Bool.eq_false_of_not_eq_true (fun t => h109 t b7)
    have b9 : A (true,0)=true := Bool.eq_true_of_not_eq_false (fun t => h8 b3 t b8)
    have b10 : A (true,1)=false := Bool.eq_false_of_not_eq_true (fun t => h17 b0 b9 t)
    have b11 : A (true,3)=false := Bool.eq_false_of_not_eq_true (fun t => h112 z1 b6 t)
    exact h32 b2 b10 b11
  have h123 (z0 : A (true,6)=true) : False := by
    have b0 : A (false,1)=true := Bool.eq_true_of_not_eq_false (fun t => h1 t)
    have b1 : A (true,10)=true := Bool.eq_true_of_not_eq_false (fun t => h120 t)
    have b2 : A (false,2)=false := Bool.eq_false_of_not_eq_true (fun t => h21 b0 t b1)
    have b3 : A (false,0)=false := Bool.eq_false_of_not_eq_true (fun t => h0 t)
    have b4 : A (false,8)=true := Bool.eq_true_of_not_eq_false (fun t => h2 t)
    have b5 : A (true,8)=false := Bool.eq_false_of_not_eq_true (fun t => h73 b4 z0 t)
    have b6 : A (true,9)=false := Bool.eq_false_of_not_eq_true (fun t => h122 t z0)
    have b7 : A (false,9)=true := Bool.eq_true_of_not_eq_false (fun t => h82 t b5 b6)
    have b8 : A (false,10)=false := Bool.eq_false_of_not_eq_true (fun t => h85 b7 t b1)
    have b9 : A (true,0)=true := Bool.eq_true_of_not_eq_false (fun t => h4 b3 b8 t)
    have b10 : A (true,1)=false := Bool.eq_false_of_not_eq_true (fun t => h17 b0 b9 t)
    have b11 : A (true,7)=false := Bool.eq_false_of_not_eq_true (fun t => h87 b7 t b1)
    have b12 : A (true,3)=false := Bool.eq_false_of_not_eq_true (fun t => h112 z0 b11 t)
    exact h32 b2 b10 b12
  have h124 (z0 : A (false,9)=true) : False := by
    have b0 : A (false,0)=false := Bool.eq_false_of_not_eq_true (fun t => h0 t)
    have b1 : A (false,1)=true := Bool.eq_true_of_not_eq_false (fun t => h1 t)
    have b2 : A (false,8)=true := Bool.eq_true_of_not_eq_false (fun t => h2 t)
    have b3 : A (true,8)=false := Bool.eq_false_of_not_eq_true (fun t => h75 b2 z0 t)
    have b4 : A (true,9)=false := Bool.eq_false_of_not_eq_true (fun t => h77 b2 z0 t)
    have b5 : A (true,10)=true := Bool.eq_true_of_not_eq_false (fun t => h116 b3 b4 t)
    have b6 : A (false,2)=false := Bool.eq_false_of_not_eq_true (fun t => h21 b1 t b5)
    have b7 : A (false,10)=false := Bool.eq_false_of_not_eq_true (fun t => h85 z0 t b5)
    have b8 : A (true,0)=true := Bool.eq_true_of_not_eq_false (fun t => h4 b0 b7 t)
    have b9 : A (true,1)=false := Bool.eq_false_of_not_eq_true (fun t => h17 b1 b8 t)
    have b10 : A (false,3)=true := Bool.eq_true_of_not_eq_false (fun t => h28 b6 t b9)
    have b11 : A (true,4)=true := Bool.eq_true_of_not_eq_false (fun t => h6 b0 b7 t)
    have b12 : A (false,4)=false := Bool.eq_false_of_not_eq_true (fun t => h37 b10 t b11)
    have b13 : A (false,5)=true := Bool.eq_true_of_not_eq_false (fun t => h46 b12 t b4)
    have b14 : A (true,3)=true := Bool.eq_true_of_not_eq_false (fun t => h32 b6 b9 t)
    have b15 : A (false,6)=false := Bool.eq_false_of_not_eq_true (fun t => h51 b13 t b14)
    have b16 : A (true,6)=false := Bool.eq_false_of_not_eq_true (fun t => h123 t)
    have b17 : A (false,7)=true := Bool.eq_true_of_not_eq_false (fun t => h72 t b16 b3)
    have b18 : A (true,2)=false := Bool.eq_false_of_not_eq_true (fun t => h23 b1 t b5)
    have b19 : A (true,5)=true := Bool.eq_true_of_not_eq_false (fun t => h48 b12 t b4)
    have b20 : A (true,7)=false := Bool.eq_false_of_not_eq_true (fun t => h87 z0 t b5)
    exact h105 b0 b1 b6 b10 b12 b13 b15 b17 b2 z0 b7 b8 b9 b18 b14 b11 b19 b16 b20 b3 b4 b5
  have h125 (z0 : A (true,9)=false) : False := by
    have b0 : A (false,9)=false := Bool.eq_false_of_not_eq_true (fun t => h124 t)
    have b1 : A (true,6)=false := Bool.eq_false_of_not_eq_true (fun t => h123 t)
    have b2 : A (false,7)=true := Bool.eq_true_of_not_eq_false (fun t => h94 t b0 b1 z0)
    have b3 : A (false,8)=true := Bool.eq_true_of_not_eq_false (fun t => h2 t)
    have b4 : A (true,8)=true := Bool.eq_true_of_not_eq_false (fun t => h82 b0 t z0)
    exact h69 b2 b3 b4
  have h126 (z0 : A (false,10)=true) : False := by
    have b0 : A (false,1)=true := Bool.eq_true_of_not_eq_false (fun t => h1 t)
    have b1 : A (true,10)=true := Bool.eq_true_of_not_eq_false (fun t => h120 t)
    have b2 : A (true,2)=false := Bool.eq_false_of_not_eq_true (fun t => h23 b0 t b1)
    have b3 : A (true,4)=false := Bool.eq_false_of_not_eq_true (fun t => h109 t z0)
    have b4 : A (false,4)=true := Bool.eq_true_of_not_eq_false (fun t => h42 t b2 b3)
    have b5 : A (false,2)=false := Bool.eq_false_of_not_eq_true (fun t => h21 b0 t b1)
    have b6 : A (false,0)=false := Bool.eq_false_of_not_eq_true (fun t => h0 t)
    have b7 : A (true,0)=true := Bool.eq_true_of_not_eq_false (fun t => h8 b6 t b3)
    have b8 : A (true,1)=false := Bool.eq_false_of_not_eq_true (fun t => h17 b0 b7 t)
    have b9 : A (true,3)=true := Bool.eq_true_of_not_eq_false (fun t => h32 b5 b8 t)
    exact h95 b4 z0 b9 b1
  have h127  : False := by
    have b0 : A (false,1)=true := Bool.eq_true_of_not_eq_false (fun t => h1 t)
    have b1 : A (true,10)=true := Bool.eq_true_of_not_eq_false (fun t => h120 t)
    have b2 : A (false,2)=false := Bool.eq_false_of_not_eq_true (fun t => h21 b0 t b1)
    have b3 : A (false,0)=false := Bool.eq_false_of_not_eq_true (fun t => h0 t)
    have b4 : A (false,10)=false := Bool.eq_false_of_not_eq_true (fun t => h126 t)
    have b5 : A (true,0)=true := Bool.eq_true_of_not_eq_false (fun t => h4 b3 b4 t)
    have b6 : A (true,1)=false := Bool.eq_false_of_not_eq_true (fun t => h17 b0 b5 t)
    have b7 : A (false,3)=true := Bool.eq_true_of_not_eq_false (fun t => h28 b2 t b6)
    have b8 : A (true,4)=true := Bool.eq_true_of_not_eq_false (fun t => h6 b3 b4 t)
    have b9 : A (false,4)=false := Bool.eq_false_of_not_eq_true (fun t => h37 b7 t b8)
    have b10 : A (true,6)=false := Bool.eq_false_of_not_eq_true (fun t => h123 t)
    have b11 : A (false,8)=true := Bool.eq_true_of_not_eq_false (fun t => h2 t)
    have b12 : A (true,9)=true := Bool.eq_true_of_not_eq_false (fun t => h125 t)
    have b13 : A (true,8)=false := Bool.eq_false_of_not_eq_true (fun t => h79 b11 t b12)
    have b14 : A (false,7)=true := Bool.eq_true_of_not_eq_false (fun t => h72 t b10 b13)
    have b15 : A (false,9)=false := Bool.eq_false_of_not_eq_true (fun t => h124 t)
    have b16 : A (true,7)=true := Bool.eq_true_of_not_eq_false (fun t => h84 b15 b4 t)
    have b17 : A (false,6)=false := Bool.eq_false_of_not_eq_true (fun t => h61 t b14 b16)
    have b18 : A (true,2)=false := Bool.eq_false_of_not_eq_true (fun t => h23 b0 t b1)
    have b19 : A (true,3)=true := Bool.eq_true_of_not_eq_false (fun t => h32 b2 b6 t)
    have b20 : A (true,5)=false := Bool.eq_false_of_not_eq_true (fun t => h65 b14 t b16)
    have b21 : A (false,5)=false := Bool.eq_false_of_not_eq_true (fun t => h106 b3 b0 b2 b7 b9 t b17 b14 b11 b15 b4 b5 b6 b18 b19 b8 b20 b10 b16 b13 b12 b1)
    exact h44 b9 b21 b20
  exact h127

lemma odd : probe (stars s) root pins (false,0) (false,8) = 1 := by
  classical
  unfold probe
  rw [← sum_subset (subset_univ (univ.image word)) ?_]
  · rw [sum_image inj.injOn]
    simp only [good]
    decide +kernel
  intro A _ notin
  apply if_neg
  rintro ⟨h,ne⟩
  have p0 : A (false,0)=false := h.1.1 false
  have p8 : A (false,8)=true := Bool.eq_true_of_not_eq_false (fun t => ne (t.trans p0.symm))
  have hrow : full plain A := by
    intro v d
    have he : face plain A v=A := by funext l;simp [face,plain]
    rw [he,h.1.2]
  exact exhaust hrow (pair_cuts h) p0 (h.1.1 true) p8
    (fun i a => notin (mem_image.mpr ⟨i,mem_univ _,a.symm⟩))

lemma pos : 0 < dimension s (false,0) := by
  let T := space (stars s) (false,0)
  let f := probe (stars s) root pins (false,0)
  have mem : f ∈ T := Submodule.subset_span ⟨root,pins,pins_mem,rfl⟩
  apply Module.finrank_pos_iff.mpr
  refine ⟨⟨⟨f,mem⟩,0,?_⟩⟩
  intro eq
  have e : f (false,8) = 0 := congrFun (congrArg Subtype.val eq) (false,8)
  exact one_ne_zero (odd.symm.trans e)

lemma turn1 {A : Col} (row : full (two (false,1) (false,4)) A)
    (conn : cuts (two (false,1) (false,4)) A (fun k d =>
     side k (port A d (false,1)) ≠ side k (port A d (false,4)))) : False := by
  have h0 (z0 : A (false,0)=true) (z1 : A (false,10)=true) (z2 : A (true,0)=true) : False := by
    exact three row 0 true (false,0) (false,10) (true,0) (by decide) z0 z1 z2
  have h1 (z0 : A (false,0)=false) (z1 : A (false,10)=false) (z2 : A (true,0)=false) : False := by
    exact three row 0 false (false,0) (false,10) (true,0) (by decide) z0 z1 z2
  have h2 (z0 : A (false,0)=true) (z1 : A (false,10)=true) (z2 : A (true,4)=true) : False := by
    exact three row 0 true (false,0) (false,10) (true,4) (by decide) z0 z1 z2
  have h3 (z0 : A (false,0)=false) (z1 : A (false,10)=false) (z2 : A (true,4)=false) : False := by
    exact three row 0 false (false,0) (false,10) (true,4) (by decide) z0 z1 z2
  have h4 (z0 : A (false,0)=true) (z1 : A (true,0)=true) (z2 : A (true,4)=true) : False := by
    exact three row 0 true (false,0) (true,0) (true,4) (by decide) z0 z1 z2
  have h5 (z0 : A (false,0)=false) (z1 : A (true,0)=false) (z2 : A (true,4)=false) : False := by
    exact three row 0 false (false,0) (true,0) (true,4) (by decide) z0 z1 z2
  have h6 (z0 : A (false,10)=true) (z1 : A (true,0)=true) (z2 : A (true,4)=true) : False := by
    exact three row 0 true (false,10) (true,0) (true,4) (by decide) z0 z1 z2
  have h7 (z0 : A (false,10)=false) (z1 : A (true,0)=false) (z2 : A (true,4)=false) : False := by
    exact three row 0 false (false,10) (true,0) (true,4) (by decide) z0 z1 z2
  have h8 (z0 : A (false,0)=true) (z1 : A (false,1)=true) (z2 : A (true,0)=true) : False := by
    exact three row 1 true (false,0) (false,1) (true,0) (by decide) z0 z1 z2
  have h9 (z0 : A (false,0)=false) (z1 : A (false,1)=false) (z2 : A (true,0)=false) : False := by
    exact three row 1 false (false,0) (false,1) (true,0) (by decide) z0 z1 z2
  have h10 (z0 : A (false,0)=true) (z1 : A (false,1)=true) (z2 : A (true,1)=true) : False := by
    exact three row 1 true (false,0) (false,1) (true,1) (by decide) z0 z1 z2
  have h11 (z0 : A (false,0)=false) (z1 : A (false,1)=false) (z2 : A (true,1)=false) : False := by
    exact three row 1 false (false,0) (false,1) (true,1) (by decide) z0 z1 z2
  have h12 (z0 : A (false,0)=true) (z1 : A (true,0)=true) (z2 : A (true,1)=true) : False := by
    exact three row 1 true (false,0) (true,0) (true,1) (by decide) z0 z1 z2
  have h13 (z0 : A (false,0)=false) (z1 : A (true,0)=false) (z2 : A (true,1)=false) : False := by
    exact three row 1 false (false,0) (true,0) (true,1) (by decide) z0 z1 z2
  have h14 (z0 : A (false,1)=true) (z1 : A (true,0)=true) (z2 : A (true,1)=true) : False := by
    exact three row 1 true (false,1) (true,0) (true,1) (by decide) z0 z1 z2
  have h15 (z0 : A (false,1)=false) (z1 : A (true,0)=false) (z2 : A (true,1)=false) : False := by
    exact three row 1 false (false,1) (true,0) (true,1) (by decide) z0 z1 z2
  have h16 (z0 : A (false,1)=false) (z1 : A (false,2)=true) (z2 : A (true,2)=true) : False := by
    exact three row 2 true (false,1) (false,2) (true,2) (by decide) (congrArg Bool.not z0) z1 z2
  have h17 (z0 : A (false,1)=true) (z1 : A (false,2)=false) (z2 : A (true,2)=false) : False := by
    exact three row 2 false (false,1) (false,2) (true,2) (by decide) (congrArg Bool.not z0) z1 z2
  have h18 (z0 : A (false,1)=false) (z1 : A (false,2)=true) (z2 : A (true,10)=true) : False := by
    exact three row 2 true (false,1) (false,2) (true,10) (by decide) (congrArg Bool.not z0) z1 z2
  have h19 (z0 : A (false,1)=true) (z1 : A (false,2)=false) (z2 : A (true,10)=false) : False := by
    exact three row 2 false (false,1) (false,2) (true,10) (by decide) (congrArg Bool.not z0) z1 z2
  have h20 (z0 : A (false,1)=false) (z1 : A (true,2)=true) (z2 : A (true,10)=true) : False := by
    exact three row 2 true (false,1) (true,2) (true,10) (by decide) (congrArg Bool.not z0) z1 z2
  have h21 (z0 : A (false,1)=true) (z1 : A (true,2)=false) (z2 : A (true,10)=false) : False := by
    exact three row 2 false (false,1) (true,2) (true,10) (by decide) (congrArg Bool.not z0) z1 z2
  have h22 (z0 : A (false,2)=true) (z1 : A (true,2)=true) (z2 : A (true,10)=true) : False := by
    exact three row 2 true (false,2) (true,2) (true,10) (by decide) z0 z1 z2
  have h23 (z0 : A (false,2)=false) (z1 : A (true,2)=false) (z2 : A (true,10)=false) : False := by
    exact three row 2 false (false,2) (true,2) (true,10) (by decide) z0 z1 z2
  have h24 (z0 : A (false,2)=true) (z1 : A (false,3)=true) (z2 : A (true,1)=true) : False := by
    exact three row 3 true (false,2) (false,3) (true,1) (by decide) z0 z1 z2
  have h25 (z0 : A (false,2)=false) (z1 : A (false,3)=false) (z2 : A (true,1)=false) : False := by
    exact three row 3 false (false,2) (false,3) (true,1) (by decide) z0 z1 z2
  have h26 (z0 : A (false,2)=true) (z1 : A (false,3)=true) (z2 : A (true,3)=true) : False := by
    exact three row 3 true (false,2) (false,3) (true,3) (by decide) z0 z1 z2
  have h27 (z0 : A (false,2)=false) (z1 : A (false,3)=false) (z2 : A (true,3)=false) : False := by
    exact three row 3 false (false,2) (false,3) (true,3) (by decide) z0 z1 z2
  have h28 (z0 : A (false,2)=true) (z1 : A (true,1)=true) (z2 : A (true,3)=true) : False := by
    exact three row 3 true (false,2) (true,1) (true,3) (by decide) z0 z1 z2
  have h29 (z0 : A (false,2)=false) (z1 : A (true,1)=false) (z2 : A (true,3)=false) : False := by
    exact three row 3 false (false,2) (true,1) (true,3) (by decide) z0 z1 z2
  have h30 (z0 : A (false,3)=true) (z1 : A (true,1)=true) (z2 : A (true,3)=true) : False := by
    exact three row 3 true (false,3) (true,1) (true,3) (by decide) z0 z1 z2
  have h31 (z0 : A (false,3)=false) (z1 : A (true,1)=false) (z2 : A (true,3)=false) : False := by
    exact three row 3 false (false,3) (true,1) (true,3) (by decide) z0 z1 z2
  have h32 (z0 : A (false,3)=true) (z1 : A (false,4)=true) (z2 : A (true,2)=true) : False := by
    exact three row 4 true (false,3) (false,4) (true,2) (by decide) z0 z1 z2
  have h33 (z0 : A (false,3)=false) (z1 : A (false,4)=false) (z2 : A (true,2)=false) : False := by
    exact three row 4 false (false,3) (false,4) (true,2) (by decide) z0 z1 z2
  have h34 (z0 : A (false,3)=true) (z1 : A (false,4)=true) (z2 : A (true,4)=true) : False := by
    exact three row 4 true (false,3) (false,4) (true,4) (by decide) z0 z1 z2
  have h35 (z0 : A (false,3)=false) (z1 : A (false,4)=false) (z2 : A (true,4)=false) : False := by
    exact three row 4 false (false,3) (false,4) (true,4) (by decide) z0 z1 z2
  have h36 (z0 : A (false,3)=true) (z1 : A (true,2)=true) (z2 : A (true,4)=true) : False := by
    exact three row 4 true (false,3) (true,2) (true,4) (by decide) z0 z1 z2
  have h37 (z0 : A (false,3)=false) (z1 : A (true,2)=false) (z2 : A (true,4)=false) : False := by
    exact three row 4 false (false,3) (true,2) (true,4) (by decide) z0 z1 z2
  have h38 (z0 : A (false,4)=true) (z1 : A (true,2)=true) (z2 : A (true,4)=true) : False := by
    exact three row 4 true (false,4) (true,2) (true,4) (by decide) z0 z1 z2
  have h39 (z0 : A (false,4)=false) (z1 : A (true,2)=false) (z2 : A (true,4)=false) : False := by
    exact three row 4 false (false,4) (true,2) (true,4) (by decide) z0 z1 z2
  have h82 (z0 : A (false,9)=true) (z1 : A (false,10)=true) (z2 : A (true,10)=true) : False := by
    exact three row 10 true (false,9) (false,10) (true,10) (by decide) z0 z1 z2
  have h83 (z0 : A (false,9)=false) (z1 : A (false,10)=false) (z2 : A (true,10)=false) : False := by
    exact three row 10 false (false,9) (false,10) (true,10) (by decide) z0 z1 z2
  have h86 (z0 : A (false,10)=true) (z1 : A (true,7)=true) (z2 : A (true,10)=true) : False := by
    exact three row 10 true (false,10) (true,7) (true,10) (by decide) z0 z1 z2
  have h87 (z0 : A (false,10)=false) (z1 : A (true,7)=false) (z2 : A (true,10)=false) : False := by
    exact three row 10 false (false,10) (true,7) (true,10) (by decide) z0 z1 z2
  have h88 (z0 : A (false,9)=true) (z1 : A (true,3)=true) (z2 : A (true,7)=true) (z3 : A (false,4)=false) : False := by
    refine block conn 992 5 0 (by decide) false (by intro h; apply h; unfold port; rw [z3]; cases e1 : A (false,1) <;> decide)
      [(false,9),(true,3),(true,7)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
  have h89 (z0 : A (false,9)=false) (z1 : A (true,3)=false) (z2 : A (true,7)=false) (z3 : A (false,4)=true) : False := by
    refine block conn 992 5 0 (by decide) true (by intro h; apply h; unfold port; rw [z3]; cases e1 : A (false,1) <;> decide)
      [(false,9),(true,3),(true,7)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
  have h90 (z0 : A (true,1)=true) (z1 : A (true,3)=true) (z2 : A (true,4)=true) (z3 : A (true,10)=true) (z4 : A (false,1)=false) (z5 : A (false,4)=true) : False := by
    refine block conn 28 2 0 (by decide) false (by intro h; apply h; unfold port; rw [z4,z5]; decide)
      [(true,1),(true,3),(true,4),(true,10)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
    · rw [z3];decide
  have h92 (z0 : A (true,1)=false) (z1 : A (true,3)=false) (z2 : A (true,4)=false) (z3 : A (true,10)=false) (z4 : A (false,1)=true) (z5 : A (false,4)=false) : False := by
    refine block conn 28 2 0 (by decide) true (by intro h; apply h; unfold port; rw [z4,z5]; decide)
      [(true,1),(true,3),(true,4),(true,10)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
    · rw [z3];decide
  have h95 (z0 : A (false,3)=true) (z1 : A (false,10)=true) (z2 : A (true,1)=true) (z3 : A (true,2)=true) (z4 : A (false,1)=false) (z5 : A (false,4)=false) : False := by
    refine block conn 19 0 2 (by decide) false (by intro h; apply h; unfold port; rw [z4,z5]; decide)
      [(false,3),(false,10),(true,1),(true,2)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
    · rw [z3];decide
  have h97 (z0 : A (false,3)=false) (z1 : A (false,10)=false) (z2 : A (true,1)=false) (z3 : A (true,2)=false) (z4 : A (false,1)=true) (z5 : A (false,4)=true) : False := by
    refine block conn 19 0 2 (by decide) true (by intro h; apply h; unfold port; rw [z4,z5]; decide)
      [(false,3),(false,10),(true,1),(true,2)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
    · rw [z3];decide
  have h99 (z0 : A (false,2)=true) (z1 : A (false,3)=true) (z2 : A (true,4)=true) (z3 : A (true,10)=true) (z4 : A (false,1)=true) (z5 : A (false,4)=false) : False := by
    refine block conn 20 2 0 (by decide) false (by intro h; apply h; unfold port; rw [z4,z5]; decide)
      [(false,2),(false,3),(true,4),(true,10)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
    · rw [z3];decide
  have h101 (z0 : A (false,2)=false) (z1 : A (false,3)=false) (z2 : A (true,4)=false) (z3 : A (true,10)=false) (z4 : A (false,1)=false) (z5 : A (false,4)=true) : False := by
    refine block conn 20 2 0 (by decide) true (by intro h; apply h; unfold port; rw [z4,z5]; decide)
      [(false,2),(false,3),(true,4),(true,10)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
    · rw [z3];decide
  have h102 (z0 : A (false,2)=true) (z1 : A (false,10)=true) (z2 : A (true,2)=true) (z3 : A (true,3)=true) (z4 : A (false,1)=true) (z5 : A (false,4)=true) : False := by
    refine block conn 27 0 2 (by decide) false (by intro h; apply h; unfold port; rw [z4,z5]; decide)
      [(false,2),(false,10),(true,2),(true,3)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
    · rw [z3];decide
  have h104 (z0 : A (false,2)=false) (z1 : A (false,10)=false) (z2 : A (true,2)=false) (z3 : A (true,3)=false) (z4 : A (false,1)=false) (z5 : A (false,4)=false) : False := by
    refine block conn 27 0 2 (by decide) true (by intro h; apply h; unfold port; rw [z4,z5]; decide)
      [(false,2),(false,10),(true,2),(true,3)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
    · rw [z3];decide
  have h106 (z0 : A (false,10)=true) (z1 : A (true,1)=true) (z2 : A (true,4)=true) (z3 : A (false,1)=true) : False := by
    refine block conn 3 0 2 (by decide) false (by intro h; apply h; unfold port; rw [z3]; cases e4 : A (false,4) <;> decide)
      [(false,10),(true,1),(true,4)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
  have h107 (z0 : A (false,10)=false) (z1 : A (true,1)=false) (z2 : A (true,4)=false) (z3 : A (false,1)=false) : False := by
    refine block conn 3 0 2 (by decide) true (by intro h; apply h; unfold port; rw [z3]; cases e4 : A (false,4) <;> decide)
      [(false,10),(true,1),(true,4)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
  have h108 (z0 : A (false,10)=true) (z1 : A (true,3)=true) (z2 : A (true,10)=true) (z3 : A (false,4)=false) : False := by
    refine block conn 31 0 5 (by decide) false (by intro h; apply h; unfold port; rw [z3]; cases e1 : A (false,1) <;> decide)
      [(false,10),(true,3),(true,10)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
  have h109 (z0 : A (false,10)=false) (z1 : A (true,3)=false) (z2 : A (true,10)=false) (z3 : A (false,4)=true) : False := by
    refine block conn 31 0 5 (by decide) true (by intro h; apply h; unfold port; rw [z3]; cases e1 : A (false,1) <;> decide)
      [(false,10),(true,3),(true,10)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
  have h112 (z0 : A (true,4)=true) (z1 : A (false,10)=true) : False := by
    have b0 : A (false,0)=false := Bool.eq_false_of_not_eq_true (fun t => h2 t z1 z0)
    have b1 : A (true,0)=false := Bool.eq_false_of_not_eq_true (fun t => h6 z1 t z0)
    have b2 : A (true,1)=true := Bool.eq_true_of_not_eq_false (fun t => h13 b0 b1 t)
    have b3 : A (false,1)=true := Bool.eq_true_of_not_eq_false (fun t => h9 b0 t b1)
    exact h106 z1 b2 z0 b3
  have h113 (z0 : A (false,1)=true) (z1 : A (true,1)=true) (z2 : A (true,4)=false) : False := by
    have b0 : A (false,0)=false := Bool.eq_false_of_not_eq_true (fun t => h10 t z0 z1)
    have b1 : A (true,0)=false := Bool.eq_false_of_not_eq_true (fun t => h14 z0 t z1)
    exact h5 b0 b1 z2
  have h114 (z0 : A (false,2)=true) (z1 : A (true,1)=true) (z2 : A (true,4)=false) : False := by
    have b0 : A (false,1)=false := Bool.eq_false_of_not_eq_true (fun t => h113 t z1 z2)
    have b1 : A (false,3)=false := Bool.eq_false_of_not_eq_true (fun t => h24 z0 t z1)
    have b2 : A (true,2)=true := Bool.eq_true_of_not_eq_false (fun t => h37 b1 t z2)
    exact h16 b0 z0 b2
  have h115 (z0 : A (false,3)=false) (z1 : A (false,1)=false) (z2 : A (false,2)=false) (z3 : A (true,4)=false) (z4 : A (true,10)=false) : False := by
    have b0 : A (false,4)=true := Bool.eq_true_of_not_eq_false (fun t => h35 z0 t z3)
    exact h101 z2 z0 z3 z4 z1 b0
  have h116 (z0 : A (true,1)=true) (z1 : A (false,10)=true) (z2 : A (true,10)=false) : False := by
    have b0 : A (true,4)=false := Bool.eq_false_of_not_eq_true (fun t => h112 t z1)
    have b1 : A (false,1)=false := Bool.eq_false_of_not_eq_true (fun t => h113 t z0 b0)
    have b2 : A (false,2)=false := Bool.eq_false_of_not_eq_true (fun t => h114 t z0 b0)
    have b3 : A (false,3)=true := Bool.eq_true_of_not_eq_false (fun t => h115 t b1 b2 b0 z2)
    have b4 : A (true,2)=true := Bool.eq_true_of_not_eq_false (fun t => h23 b2 t z2)
    have b5 : A (false,4)=false := Bool.eq_false_of_not_eq_true (fun t => h32 b3 t b4)
    exact h95 b3 z1 z0 b4 b1 b5
  have h117 (z0 : A (false,1)=false) (z1 : A (false,10)=true) (z2 : A (true,1)=false) : False := by
    have b0 : A (false,0)=true := Bool.eq_true_of_not_eq_false (fun t => h11 t z0 z2)
    have b1 : A (true,0)=true := Bool.eq_true_of_not_eq_false (fun t => h15 z0 t z2)
    exact h0 b0 z1 b1
  have h118 (z0 : A (false,3)=true) (z1 : A (false,10)=true) (z2 : A (true,10)=false) : False := by
    have b0 : A (true,1)=false := Bool.eq_false_of_not_eq_true (fun t => h116 t z1 z2)
    have b1 : A (false,1)=true := Bool.eq_true_of_not_eq_false (fun t => h117 t z1 b0)
    have b2 : A (false,2)=true := Bool.eq_true_of_not_eq_false (fun t => h19 b1 t z2)
    have b3 : A (true,3)=false := Bool.eq_false_of_not_eq_true (fun t => h26 b2 z0 t)
    have b4 : A (true,4)=false := Bool.eq_false_of_not_eq_true (fun t => h112 t z1)
    have b5 : A (true,2)=true := Bool.eq_true_of_not_eq_false (fun t => h21 b1 t z2)
    have b6 : A (false,4)=false := Bool.eq_false_of_not_eq_true (fun t => h32 z0 t b5)
    exact h92 b0 b3 b4 z2 b1 b6
  have h119 (z0 : A (false,10)=true) (z1 : A (true,10)=false) : False := by
    have b0 : A (true,1)=false := Bool.eq_false_of_not_eq_true (fun t => h116 t z0 z1)
    have b1 : A (false,1)=true := Bool.eq_true_of_not_eq_false (fun t => h117 t z0 b0)
    have b2 : A (false,2)=true := Bool.eq_true_of_not_eq_false (fun t => h19 b1 t z1)
    have b3 : A (true,2)=true := Bool.eq_true_of_not_eq_false (fun t => h21 b1 t z1)
    have b4 : A (false,3)=false := Bool.eq_false_of_not_eq_true (fun t => h118 t z0 z1)
    have b5 : A (true,3)=true := Bool.eq_true_of_not_eq_false (fun t => h31 b4 b0 t)
    have b6 : A (true,4)=false := Bool.eq_false_of_not_eq_true (fun t => h112 t z0)
    have b7 : A (false,4)=true := Bool.eq_true_of_not_eq_false (fun t => h35 b4 t b6)
    exact h102 b2 z0 b3 b5 b1 b7
  have h120 (z0 : A (true,4)=false) (z1 : A (false,10)=false) : False := by
    have b0 : A (false,0)=true := Bool.eq_true_of_not_eq_false (fun t => h3 t z1 z0)
    have b1 : A (true,0)=true := Bool.eq_true_of_not_eq_false (fun t => h7 z1 t z0)
    have b2 : A (true,1)=false := Bool.eq_false_of_not_eq_true (fun t => h12 b0 b1 t)
    have b3 : A (false,1)=false := Bool.eq_false_of_not_eq_true (fun t => h8 b0 t b1)
    exact h107 z1 b2 z0 b3
  have h121 (z0 : A (true,1)=false) (z1 : A (false,1)=false) (z2 : A (true,4)=true) : False := by
    have b0 : A (false,0)=true := Bool.eq_true_of_not_eq_false (fun t => h11 t z1 z0)
    have b1 : A (true,0)=true := Bool.eq_true_of_not_eq_false (fun t => h15 z1 t z0)
    exact h4 b0 b1 z2
  have h122 (z0 : A (false,2)=true) (z1 : A (false,1)=false) (z2 : A (true,10)=false) : False := by
    have b0 : A (false,10)=false := Bool.eq_false_of_not_eq_true (fun t => h119 t z2)
    have b1 : A (true,4)=true := Bool.eq_true_of_not_eq_false (fun t => h120 t b0)
    have b2 : A (true,1)=true := Bool.eq_true_of_not_eq_false (fun t => h121 t z1 b1)
    have b3 : A (true,3)=false := Bool.eq_false_of_not_eq_true (fun t => h28 z0 b2 t)
    have b4 : A (false,3)=false := Bool.eq_false_of_not_eq_true (fun t => h24 z0 t b2)
    have b5 : A (true,2)=false := Bool.eq_false_of_not_eq_true (fun t => h16 z1 z0 t)
    have b6 : A (false,4)=true := Bool.eq_true_of_not_eq_false (fun t => h33 b4 t b5)
    exact h109 b0 b3 z2 b6
  have h123 (z0 : A (false,2)=false) (z1 : A (true,10)=false) : False := by
    have b0 : A (true,2)=true := Bool.eq_true_of_not_eq_false (fun t => h23 z0 t z1)
    have b1 : A (false,10)=false := Bool.eq_false_of_not_eq_true (fun t => h119 t z1)
    have b2 : A (true,4)=true := Bool.eq_true_of_not_eq_false (fun t => h120 t b1)
    have b3 : A (false,3)=false := Bool.eq_false_of_not_eq_true (fun t => h36 t b0 b2)
    have b4 : A (false,9)=true := Bool.eq_true_of_not_eq_false (fun t => h83 t b1 z1)
    have b5 : A (true,7)=true := Bool.eq_true_of_not_eq_false (fun t => h87 b1 t z1)
    have b6 : A (false,4)=false := Bool.eq_false_of_not_eq_true (fun t => h38 t b0 b2)
    have b7 : A (true,3)=false := Bool.eq_false_of_not_eq_true (fun t => h88 b4 t b5 b6)
    exact h27 z0 b3 b7
  have h124 (z0 : A (true,10)=false) : False := by
    have b0 : A (false,2)=true := Bool.eq_true_of_not_eq_false (fun t => h123 t z0)
    have b1 : A (false,1)=true := Bool.eq_true_of_not_eq_false (fun t => h122 b0 t z0)
    have b2 : A (true,2)=true := Bool.eq_true_of_not_eq_false (fun t => h21 b1 t z0)
    have b3 : A (false,10)=false := Bool.eq_false_of_not_eq_true (fun t => h119 t z0)
    have b4 : A (true,4)=true := Bool.eq_true_of_not_eq_false (fun t => h120 t b3)
    have b5 : A (false,3)=false := Bool.eq_false_of_not_eq_true (fun t => h36 t b2 b4)
    have b6 : A (false,9)=true := Bool.eq_true_of_not_eq_false (fun t => h83 t b3 z0)
    have b7 : A (true,7)=true := Bool.eq_true_of_not_eq_false (fun t => h87 b3 t z0)
    have b8 : A (false,4)=false := Bool.eq_false_of_not_eq_true (fun t => h38 t b2 b4)
    have b9 : A (true,3)=false := Bool.eq_false_of_not_eq_true (fun t => h88 b6 t b7 b8)
    have b10 : A (true,1)=true := Bool.eq_true_of_not_eq_false (fun t => h31 b5 t b9)
    have b11 : A (false,0)=false := Bool.eq_false_of_not_eq_true (fun t => h10 t b1 b10)
    have b12 : A (true,0)=false := Bool.eq_false_of_not_eq_true (fun t => h14 b1 t b10)
    exact h1 b11 b3 b12
  have h125 (z0 : A (true,1)=true) (z1 : A (false,1)=true) (z2 : A (false,10)=false) : False := by
    have b0 : A (false,0)=false := Bool.eq_false_of_not_eq_true (fun t => h10 t z1 z0)
    have b1 : A (true,0)=false := Bool.eq_false_of_not_eq_true (fun t => h14 z1 t z0)
    exact h1 b0 z2 b1
  have h126 (z0 : A (false,3)=false) (z1 : A (true,2)=false) (z2 : A (false,10)=false) (z3 : A (false,1)=true) : False := by
    have b0 : A (false,4)=true := Bool.eq_true_of_not_eq_false (fun t => h33 z0 t z1)
    have b1 : A (true,1)=true := Bool.eq_true_of_not_eq_false (fun t => h97 z0 z2 t z1 z3 b0)
    exact h125 b1 z3 z2
  have h127 (z0 : A (false,2)=true) (z1 : A (false,1)=true) (z2 : A (true,4)=true) : False := by
    have b0 : A (true,10)=true := Bool.eq_true_of_not_eq_false (fun t => h124 t)
    have b1 : A (true,2)=false := Bool.eq_false_of_not_eq_true (fun t => h22 z0 t b0)
    have b2 : A (false,10)=false := Bool.eq_false_of_not_eq_true (fun t => h112 z2 t)
    have b3 : A (false,3)=true := Bool.eq_true_of_not_eq_false (fun t => h126 t b1 b2 z1)
    have b4 : A (false,4)=false := Bool.eq_false_of_not_eq_true (fun t => h34 b3 t z2)
    exact h99 z0 b3 z2 b0 z1 b4
  have h128 (z0 : A (false,1)=true) (z1 : A (true,4)=true) : False := by
    have b0 : A (false,2)=false := Bool.eq_false_of_not_eq_true (fun t => h127 t z0 z1)
    have b1 : A (false,10)=false := Bool.eq_false_of_not_eq_true (fun t => h112 z1 t)
    have b2 : A (true,1)=false := Bool.eq_false_of_not_eq_true (fun t => h125 t z0 b1)
    have b3 : A (false,3)=true := Bool.eq_true_of_not_eq_false (fun t => h25 b0 t b2)
    have b4 : A (true,2)=true := Bool.eq_true_of_not_eq_false (fun t => h17 z0 b0 t)
    exact h36 b3 b4 z1
  have h129 (z0 : A (false,3)=true) (z1 : A (true,4)=true) : False := by
    have b0 : A (false,1)=false := Bool.eq_false_of_not_eq_true (fun t => h128 t z1)
    have b1 : A (true,1)=true := Bool.eq_true_of_not_eq_false (fun t => h121 t b0 z1)
    have b2 : A (true,10)=true := Bool.eq_true_of_not_eq_false (fun t => h124 t)
    have b3 : A (false,2)=false := Bool.eq_false_of_not_eq_true (fun t => h18 b0 t b2)
    have b4 : A (false,10)=false := Bool.eq_false_of_not_eq_true (fun t => h112 z1 t)
    have b5 : A (true,2)=false := Bool.eq_false_of_not_eq_true (fun t => h36 z0 t z1)
    have b6 : A (false,4)=false := Bool.eq_false_of_not_eq_true (fun t => h34 z0 t z1)
    have b7 : A (true,3)=true := Bool.eq_true_of_not_eq_false (fun t => h104 b3 b4 b5 t b0 b6)
    exact h30 z0 b1 b7
  have h130 (z0 : A (true,4)=true) : False := by
    have b0 : A (false,1)=false := Bool.eq_false_of_not_eq_true (fun t => h128 t z0)
    have b1 : A (true,10)=true := Bool.eq_true_of_not_eq_false (fun t => h124 t)
    have b2 : A (false,2)=false := Bool.eq_false_of_not_eq_true (fun t => h18 b0 t b1)
    have b3 : A (false,3)=false := Bool.eq_false_of_not_eq_true (fun t => h129 t z0)
    have b4 : A (true,1)=true := Bool.eq_true_of_not_eq_false (fun t => h25 b2 b3 t)
    have b5 : A (true,3)=true := Bool.eq_true_of_not_eq_false (fun t => h27 b2 b3 t)
    have b6 : A (true,2)=false := Bool.eq_false_of_not_eq_true (fun t => h20 b0 t b1)
    have b7 : A (false,4)=true := Bool.eq_true_of_not_eq_false (fun t => h33 b3 t b6)
    exact h90 b4 b5 z0 b1 b0 b7
  have h131 (z0 : A (false,1)=false) : False := by
    have b0 : A (true,10)=true := Bool.eq_true_of_not_eq_false (fun t => h124 t)
    have b1 : A (true,2)=false := Bool.eq_false_of_not_eq_true (fun t => h20 z0 t b0)
    have b2 : A (true,4)=false := Bool.eq_false_of_not_eq_true (fun t => h130 t)
    have b3 : A (false,3)=true := Bool.eq_true_of_not_eq_false (fun t => h37 t b1 b2)
    have b4 : A (false,10)=true := Bool.eq_true_of_not_eq_false (fun t => h120 b2 t)
    have b5 : A (true,1)=true := Bool.eq_true_of_not_eq_false (fun t => h117 z0 b4 t)
    have b6 : A (false,9)=false := Bool.eq_false_of_not_eq_true (fun t => h82 t b4 b0)
    have b7 : A (true,7)=false := Bool.eq_false_of_not_eq_true (fun t => h86 b4 t b0)
    have b8 : A (false,4)=true := Bool.eq_true_of_not_eq_false (fun t => h39 t b1 b2)
    have b9 : A (true,3)=true := Bool.eq_true_of_not_eq_false (fun t => h89 b6 t b7 b8)
    exact h30 b3 b5 b9
  have h132 (z0 : A (true,2)=false) (z1 : A (false,3)=true) : False := by
    have b0 : A (true,4)=false := Bool.eq_false_of_not_eq_true (fun t => h129 z1 t)
    have b1 : A (false,10)=true := Bool.eq_true_of_not_eq_false (fun t => h120 b0 t)
    have b2 : A (true,10)=true := Bool.eq_true_of_not_eq_false (fun t => h124 t)
    have b3 : A (false,9)=false := Bool.eq_false_of_not_eq_true (fun t => h82 t b1 b2)
    have b4 : A (false,1)=true := Bool.eq_true_of_not_eq_false (fun t => h131 t)
    have b5 : A (false,2)=true := Bool.eq_true_of_not_eq_false (fun t => h17 b4 t z0)
    have b6 : A (true,3)=false := Bool.eq_false_of_not_eq_true (fun t => h26 b5 z1 t)
    have b7 : A (true,7)=false := Bool.eq_false_of_not_eq_true (fun t => h86 b1 t b2)
    have b8 : A (false,4)=true := Bool.eq_true_of_not_eq_false (fun t => h39 t z0 b0)
    exact h89 b3 b6 b7 b8
  have h133 (z0 : A (false,3)=true) : False := by
    have b0 : A (true,4)=false := Bool.eq_false_of_not_eq_true (fun t => h129 z0 t)
    have b1 : A (false,10)=true := Bool.eq_true_of_not_eq_false (fun t => h120 b0 t)
    have b2 : A (true,2)=true := Bool.eq_true_of_not_eq_false (fun t => h132 t z0)
    have b3 : A (true,10)=true := Bool.eq_true_of_not_eq_false (fun t => h124 t)
    have b4 : A (false,2)=false := Bool.eq_false_of_not_eq_true (fun t => h22 t b2 b3)
    have b5 : A (false,1)=true := Bool.eq_true_of_not_eq_false (fun t => h131 t)
    have b6 : A (true,1)=false := Bool.eq_false_of_not_eq_true (fun t => h113 b5 t b0)
    have b7 : A (true,3)=true := Bool.eq_true_of_not_eq_false (fun t => h29 b4 b6 t)
    have b8 : A (false,4)=false := Bool.eq_false_of_not_eq_true (fun t => h32 z0 t b2)
    exact h108 b1 b7 b3 b8
  have h134  : False := by
    have b0 : A (false,3)=false := Bool.eq_false_of_not_eq_true (fun t => h133 t)
    have b1 : A (true,4)=false := Bool.eq_false_of_not_eq_true (fun t => h130 t)
    have b2 : A (true,2)=true := Bool.eq_true_of_not_eq_false (fun t => h37 b0 t b1)
    have b3 : A (true,10)=true := Bool.eq_true_of_not_eq_false (fun t => h124 t)
    have b4 : A (false,2)=false := Bool.eq_false_of_not_eq_true (fun t => h22 t b2 b3)
    have b5 : A (false,1)=true := Bool.eq_true_of_not_eq_false (fun t => h131 t)
    have b6 : A (true,1)=false := Bool.eq_false_of_not_eq_true (fun t => h113 b5 t b1)
    exact h25 b4 b0 b6
  exact h134

lemma turn2 {A : Col} (row : full (two (false,4) (false,7)) A)
    (conn : cuts (two (false,4) (false,7)) A (fun k d =>
     side k (port A d (false,4)) ≠ side k (port A d (false,7)))) : False := by
  have h40 (z0 : A (false,4)=false) (z1 : A (false,5)=true) (z2 : A (true,5)=true) : False := by
    exact three row 5 true (false,4) (false,5) (true,5) (by decide) (congrArg Bool.not z0) z1 z2
  have h41 (z0 : A (false,4)=true) (z1 : A (false,5)=false) (z2 : A (true,5)=false) : False := by
    exact three row 5 false (false,4) (false,5) (true,5) (by decide) (congrArg Bool.not z0) z1 z2
  have h42 (z0 : A (false,4)=false) (z1 : A (false,5)=true) (z2 : A (true,9)=true) : False := by
    exact three row 5 true (false,4) (false,5) (true,9) (by decide) (congrArg Bool.not z0) z1 z2
  have h43 (z0 : A (false,4)=true) (z1 : A (false,5)=false) (z2 : A (true,9)=false) : False := by
    exact three row 5 false (false,4) (false,5) (true,9) (by decide) (congrArg Bool.not z0) z1 z2
  have h44 (z0 : A (false,4)=false) (z1 : A (true,5)=true) (z2 : A (true,9)=true) : False := by
    exact three row 5 true (false,4) (true,5) (true,9) (by decide) (congrArg Bool.not z0) z1 z2
  have h45 (z0 : A (false,4)=true) (z1 : A (true,5)=false) (z2 : A (true,9)=false) : False := by
    exact three row 5 false (false,4) (true,5) (true,9) (by decide) (congrArg Bool.not z0) z1 z2
  have h46 (z0 : A (false,5)=true) (z1 : A (true,5)=true) (z2 : A (true,9)=true) : False := by
    exact three row 5 true (false,5) (true,5) (true,9) (by decide) z0 z1 z2
  have h47 (z0 : A (false,5)=false) (z1 : A (true,5)=false) (z2 : A (true,9)=false) : False := by
    exact three row 5 false (false,5) (true,5) (true,9) (by decide) z0 z1 z2
  have h48 (z0 : A (false,5)=true) (z1 : A (false,6)=true) (z2 : A (true,3)=true) : False := by
    exact three row 6 true (false,5) (false,6) (true,3) (by decide) z0 z1 z2
  have h49 (z0 : A (false,5)=false) (z1 : A (false,6)=false) (z2 : A (true,3)=false) : False := by
    exact three row 6 false (false,5) (false,6) (true,3) (by decide) z0 z1 z2
  have h50 (z0 : A (false,5)=true) (z1 : A (false,6)=true) (z2 : A (true,6)=true) : False := by
    exact three row 6 true (false,5) (false,6) (true,6) (by decide) z0 z1 z2
  have h51 (z0 : A (false,5)=false) (z1 : A (false,6)=false) (z2 : A (true,6)=false) : False := by
    exact three row 6 false (false,5) (false,6) (true,6) (by decide) z0 z1 z2
  have h52 (z0 : A (false,5)=true) (z1 : A (true,3)=true) (z2 : A (true,6)=true) : False := by
    exact three row 6 true (false,5) (true,3) (true,6) (by decide) z0 z1 z2
  have h53 (z0 : A (false,5)=false) (z1 : A (true,3)=false) (z2 : A (true,6)=false) : False := by
    exact three row 6 false (false,5) (true,3) (true,6) (by decide) z0 z1 z2
  have h54 (z0 : A (false,6)=true) (z1 : A (true,3)=true) (z2 : A (true,6)=true) : False := by
    exact three row 6 true (false,6) (true,3) (true,6) (by decide) z0 z1 z2
  have h55 (z0 : A (false,6)=false) (z1 : A (true,3)=false) (z2 : A (true,6)=false) : False := by
    exact three row 6 false (false,6) (true,3) (true,6) (by decide) z0 z1 z2
  have h56 (z0 : A (false,6)=true) (z1 : A (false,7)=true) (z2 : A (true,5)=true) : False := by
    exact three row 7 true (false,6) (false,7) (true,5) (by decide) z0 z1 z2
  have h57 (z0 : A (false,6)=false) (z1 : A (false,7)=false) (z2 : A (true,5)=false) : False := by
    exact three row 7 false (false,6) (false,7) (true,5) (by decide) z0 z1 z2
  have h58 (z0 : A (false,6)=true) (z1 : A (false,7)=true) (z2 : A (true,7)=true) : False := by
    exact three row 7 true (false,6) (false,7) (true,7) (by decide) z0 z1 z2
  have h59 (z0 : A (false,6)=false) (z1 : A (false,7)=false) (z2 : A (true,7)=false) : False := by
    exact three row 7 false (false,6) (false,7) (true,7) (by decide) z0 z1 z2
  have h60 (z0 : A (false,6)=true) (z1 : A (true,5)=true) (z2 : A (true,7)=true) : False := by
    exact three row 7 true (false,6) (true,5) (true,7) (by decide) z0 z1 z2
  have h61 (z0 : A (false,6)=false) (z1 : A (true,5)=false) (z2 : A (true,7)=false) : False := by
    exact three row 7 false (false,6) (true,5) (true,7) (by decide) z0 z1 z2
  have h62 (z0 : A (false,7)=true) (z1 : A (true,5)=true) (z2 : A (true,7)=true) : False := by
    exact three row 7 true (false,7) (true,5) (true,7) (by decide) z0 z1 z2
  have h63 (z0 : A (false,7)=false) (z1 : A (true,5)=false) (z2 : A (true,7)=false) : False := by
    exact three row 7 false (false,7) (true,5) (true,7) (by decide) z0 z1 z2
  have h64 (z0 : A (false,7)=false) (z1 : A (false,8)=true) (z2 : A (true,6)=true) : False := by
    exact three row 8 true (false,7) (false,8) (true,6) (by decide) (congrArg Bool.not z0) z1 z2
  have h65 (z0 : A (false,7)=true) (z1 : A (false,8)=false) (z2 : A (true,6)=false) : False := by
    exact three row 8 false (false,7) (false,8) (true,6) (by decide) (congrArg Bool.not z0) z1 z2
  have h66 (z0 : A (false,7)=false) (z1 : A (false,8)=true) (z2 : A (true,8)=true) : False := by
    exact three row 8 true (false,7) (false,8) (true,8) (by decide) (congrArg Bool.not z0) z1 z2
  have h67 (z0 : A (false,7)=true) (z1 : A (false,8)=false) (z2 : A (true,8)=false) : False := by
    exact three row 8 false (false,7) (false,8) (true,8) (by decide) (congrArg Bool.not z0) z1 z2
  have h68 (z0 : A (false,7)=false) (z1 : A (true,6)=true) (z2 : A (true,8)=true) : False := by
    exact three row 8 true (false,7) (true,6) (true,8) (by decide) (congrArg Bool.not z0) z1 z2
  have h69 (z0 : A (false,7)=true) (z1 : A (true,6)=false) (z2 : A (true,8)=false) : False := by
    exact three row 8 false (false,7) (true,6) (true,8) (by decide) (congrArg Bool.not z0) z1 z2
  have h70 (z0 : A (false,8)=true) (z1 : A (true,6)=true) (z2 : A (true,8)=true) : False := by
    exact three row 8 true (false,8) (true,6) (true,8) (by decide) z0 z1 z2
  have h71 (z0 : A (false,8)=false) (z1 : A (true,6)=false) (z2 : A (true,8)=false) : False := by
    exact three row 8 false (false,8) (true,6) (true,8) (by decide) z0 z1 z2
  have h72 (z0 : A (false,8)=true) (z1 : A (false,9)=true) (z2 : A (true,8)=true) : False := by
    exact three row 9 true (false,8) (false,9) (true,8) (by decide) z0 z1 z2
  have h73 (z0 : A (false,8)=false) (z1 : A (false,9)=false) (z2 : A (true,8)=false) : False := by
    exact three row 9 false (false,8) (false,9) (true,8) (by decide) z0 z1 z2
  have h74 (z0 : A (false,8)=true) (z1 : A (false,9)=true) (z2 : A (true,9)=true) : False := by
    exact three row 9 true (false,8) (false,9) (true,9) (by decide) z0 z1 z2
  have h75 (z0 : A (false,8)=false) (z1 : A (false,9)=false) (z2 : A (true,9)=false) : False := by
    exact three row 9 false (false,8) (false,9) (true,9) (by decide) z0 z1 z2
  have h76 (z0 : A (false,8)=true) (z1 : A (true,8)=true) (z2 : A (true,9)=true) : False := by
    exact three row 9 true (false,8) (true,8) (true,9) (by decide) z0 z1 z2
  have h77 (z0 : A (false,8)=false) (z1 : A (true,8)=false) (z2 : A (true,9)=false) : False := by
    exact three row 9 false (false,8) (true,8) (true,9) (by decide) z0 z1 z2
  have h78 (z0 : A (false,9)=true) (z1 : A (true,8)=true) (z2 : A (true,9)=true) : False := by
    exact three row 9 true (false,9) (true,8) (true,9) (by decide) z0 z1 z2
  have h79 (z0 : A (false,9)=false) (z1 : A (true,8)=false) (z2 : A (true,9)=false) : False := by
    exact three row 9 false (false,9) (true,8) (true,9) (by decide) z0 z1 z2
  have h80 (z0 : A (false,9)=true) (z1 : A (false,10)=true) (z2 : A (true,7)=true) : False := by
    exact three row 10 true (false,9) (false,10) (true,7) (by decide) z0 z1 z2
  have h81 (z0 : A (false,9)=false) (z1 : A (false,10)=false) (z2 : A (true,7)=false) : False := by
    exact three row 10 false (false,9) (false,10) (true,7) (by decide) z0 z1 z2
  have h84 (z0 : A (false,9)=true) (z1 : A (true,7)=true) (z2 : A (true,10)=true) : False := by
    exact three row 10 true (false,9) (true,7) (true,10) (by decide) z0 z1 z2
  have h85 (z0 : A (false,9)=false) (z1 : A (true,7)=false) (z2 : A (true,10)=false) : False := by
    exact three row 10 false (false,9) (true,7) (true,10) (by decide) z0 z1 z2
  have h90 (z0 : A (false,10)=true) (z1 : A (true,3)=true) (z2 : A (true,10)=true) (z3 : A (false,4)=true) : False := by
    refine block conn 31 0 5 (by decide) false (by intro h; apply h; unfold port; rw [z3]; cases e7 : A (false,7) <;> decide)
      [(false,10),(true,3),(true,10)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
  have h91 (z0 : A (false,10)=false) (z1 : A (true,3)=false) (z2 : A (true,10)=false) (z3 : A (false,4)=false) : False := by
    refine block conn 31 0 5 (by decide) true (by intro h; apply h; unfold port; rw [z3]; cases e7 : A (false,7) <;> decide)
      [(false,10),(true,3),(true,10)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
  have h92 (z0 : A (true,3)=true) (z1 : A (true,6)=true) (z2 : A (true,7)=true) (z3 : A (true,9)=true) (z4 : A (false,4)=false) (z5 : A (false,7)=true) : False := by
    refine block conn 224 5 0 (by decide) false (by intro h; apply h; unfold port; rw [z4,z5]; decide)
      [(true,3),(true,6),(true,7),(true,9)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
    · rw [z3];decide
  have h93 (z0 : A (true,3)=true) (z1 : A (true,6)=true) (z2 : A (true,7)=true) (z3 : A (true,9)=true) (z4 : A (false,4)=true) (z5 : A (false,7)=false) : False := by
    refine block conn 224 5 0 (by decide) false (by intro h; apply h; unfold port; rw [z4,z5]; decide)
      [(true,3),(true,6),(true,7),(true,9)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
    · rw [z3];decide
  have h94 (z0 : A (true,3)=false) (z1 : A (true,6)=false) (z2 : A (true,7)=false) (z3 : A (true,9)=false) (z4 : A (false,4)=true) (z5 : A (false,7)=false) : False := by
    refine block conn 224 5 0 (by decide) true (by intro h; apply h; unfold port; rw [z4,z5]; decide)
      [(true,3),(true,6),(true,7),(true,9)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
    · rw [z3];decide
  have h97 (z0 : A (false,5)=true) (z1 : A (false,6)=true) (z2 : A (true,7)=true) (z3 : A (true,9)=true) (z4 : A (false,4)=true) (z5 : A (false,7)=false) : False := by
    refine block conn 160 5 0 (by decide) false (by intro h; apply h; unfold port; rw [z4,z5]; decide)
      [(false,5),(false,6),(true,7),(true,9)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
    · rw [z3];decide
  have h99 (z0 : A (false,5)=false) (z1 : A (false,6)=false) (z2 : A (true,7)=false) (z3 : A (true,9)=false) (z4 : A (false,4)=false) (z5 : A (false,7)=true) : False := by
    refine block conn 160 5 0 (by decide) true (by intro h; apply h; unfold port; rw [z4,z5]; decide)
      [(false,5),(false,6),(true,7),(true,9)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
    · rw [z3];decide
  have h101 (z0 : A (false,5)=true) (z1 : A (false,9)=true) (z2 : A (true,5)=true) (z3 : A (true,6)=true) (z4 : A (false,4)=true) (z5 : A (false,7)=true) : False := by
    refine block conn 800 5 0 (by decide) false (by intro h; apply h; unfold port; rw [z4,z5]; decide)
      [(false,5),(false,9),(true,5),(true,6)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
    · rw [z3];decide
  have h103 (z0 : A (false,5)=false) (z1 : A (false,9)=false) (z2 : A (true,5)=false) (z3 : A (true,6)=false) (z4 : A (false,4)=false) (z5 : A (false,7)=false) : False := by
    refine block conn 800 5 0 (by decide) true (by intro h; apply h; unfold port; rw [z4,z5]; decide)
      [(false,5),(false,9),(true,5),(true,6)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
    · rw [z3];decide
  have h104 (z0 : A (false,6)=true) (z1 : A (false,9)=true) (z2 : A (true,3)=true) (z3 : A (true,5)=true) (z4 : A (false,4)=false) (z5 : A (false,7)=false) : False := by
    refine block conn 864 5 0 (by decide) false (by intro h; apply h; unfold port; rw [z4,z5]; decide)
      [(false,6),(false,9),(true,3),(true,5)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
    · rw [z3];decide
  have h106 (z0 : A (false,6)=false) (z1 : A (false,9)=false) (z2 : A (true,3)=false) (z3 : A (true,5)=false) (z4 : A (false,4)=true) (z5 : A (false,7)=true) : False := by
    refine block conn 864 5 0 (by decide) true (by intro h; apply h; unfold port; rw [z4,z5]; decide)
      [(false,6),(false,9),(true,3),(true,5)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
    · rw [z3];decide
  have h110 (z0 : A (false,9)=true) (z1 : A (true,6)=true) (z2 : A (true,9)=true) (z3 : A (false,7)=false) : False := by
    refine block conn 768 8 0 (by decide) false (by intro h; apply h; unfold port; rw [z3]; cases e4 : A (false,4) <;> decide)
      [(false,9),(true,6),(true,9)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
  have h111 (z0 : A (false,9)=false) (z1 : A (true,6)=false) (z2 : A (true,9)=false) (z3 : A (false,7)=true) : False := by
    refine block conn 768 8 0 (by decide) true (by intro h; apply h; unfold port; rw [z3]; cases e4 : A (false,4) <;> decide)
      [(false,9),(true,6),(true,9)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
  have h112 (z0 : A (false,9)=true) (z1 : A (true,3)=true) (z2 : A (true,7)=true) (z3 : A (false,4)=true) : False := by
    refine block conn 992 5 0 (by decide) false (by intro h; apply h; unfold port; rw [z3]; cases e7 : A (false,7) <;> decide)
      [(false,9),(true,3),(true,7)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
  have h113 (z0 : A (false,9)=false) (z1 : A (true,3)=false) (z2 : A (true,7)=false) (z3 : A (false,4)=false) : False := by
    refine block conn 992 5 0 (by decide) true (by intro h; apply h; unfold port; rw [z3]; cases e7 : A (false,7) <;> decide)
      [(false,9),(true,3),(true,7)] (by decide +kernel) ?_
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · rw [z0];decide
    · rw [z1];decide
    · rw [z2];decide
  have h116 (z0 : A (true,3)=false) (z1 : A (false,7)=false) (z2 : A (true,6)=false) (z3 : A (true,7)=false) (z4 : A (true,9)=false) : False := by
    have b0 : A (false,4)=false := Bool.eq_false_of_not_eq_true (fun t => h94 z0 z2 z3 z4 t z1)
    have b1 : A (false,5)=true := Bool.eq_true_of_not_eq_false (fun t => h53 t z0 z2)
    have b2 : A (true,5)=true := Bool.eq_true_of_not_eq_false (fun t => h63 z1 t z3)
    exact h40 b0 b1 b2
  have h117 (z0 : A (true,6)=false) (z1 : A (true,7)=false) (z2 : A (true,9)=false) (z3 : A (true,8)=false) : False := by
    have b0 : A (false,7)=false := Bool.eq_false_of_not_eq_true (fun t => h69 t z0 z3)
    have b1 : A (false,6)=true := Bool.eq_true_of_not_eq_false (fun t => h59 t b0 z1)
    have b2 : A (false,9)=true := Bool.eq_true_of_not_eq_false (fun t => h79 t z3 z2)
    have b3 : A (true,3)=true := Bool.eq_true_of_not_eq_false (fun t => h116 t b0 z0 z1 z2)
    have b4 : A (true,5)=true := Bool.eq_true_of_not_eq_false (fun t => h63 b0 t z1)
    have b5 : A (false,4)=true := Bool.eq_true_of_not_eq_false (fun t => h104 b1 b2 b3 b4 t b0)
    have b6 : A (false,5)=true := Bool.eq_true_of_not_eq_false (fun t => h43 b5 t z2)
    exact h48 b6 b1 b3
  have h118 (z0 : A (false,4)=true) (z1 : A (false,7)=true) (z2 : A (false,9)=true) (z3 : A (true,6)=true) (z4 : A (true,9)=false) : False := by
    have b0 : A (false,5)=true := Bool.eq_true_of_not_eq_false (fun t => h43 z0 t z4)
    have b1 : A (true,5)=true := Bool.eq_true_of_not_eq_false (fun t => h45 z0 t z4)
    exact h101 b0 z2 b1 z3 z0 z1
  have h119 (z0 : A (false,5)=true) (z1 : A (true,7)=false) (z2 : A (true,6)=true) (z3 : A (false,4)=false) : False := by
    have b0 : A (false,6)=false := Bool.eq_false_of_not_eq_true (fun t => h50 z0 t z2)
    have b1 : A (true,5)=false := Bool.eq_false_of_not_eq_true (fun t => h40 z3 z0 t)
    exact h61 b0 b1 z1
  have h120 (z0 : A (true,7)=false) (z1 : A (true,8)=false) (z2 : A (true,9)=false) : False := by
    have b0 : A (true,6)=true := Bool.eq_true_of_not_eq_false (fun t => h117 t z0 z2 z1)
    have b1 : A (false,8)=true := Bool.eq_true_of_not_eq_false (fun t => h77 t z1 z2)
    have b2 : A (false,7)=true := Bool.eq_true_of_not_eq_false (fun t => h64 t b1 b0)
    have b3 : A (false,9)=true := Bool.eq_true_of_not_eq_false (fun t => h79 t z1 z2)
    have b4 : A (false,4)=false := Bool.eq_false_of_not_eq_true (fun t => h118 t b2 b3 b0 z2)
    have b5 : A (false,5)=false := Bool.eq_false_of_not_eq_true (fun t => h119 t z0 b0 b4)
    have b6 : A (true,5)=true := Bool.eq_true_of_not_eq_false (fun t => h47 b5 t z2)
    have b7 : A (false,6)=false := Bool.eq_false_of_not_eq_true (fun t => h56 t b2 b6)
    exact h99 b5 b7 z0 z2 b4 b2
  have h121 (z0 : A (false,5)=false) (z1 : A (false,8)=true) (z2 : A (true,7)=true) (z3 : A (true,9)=false) : False := by
    have b0 : A (true,5)=true := Bool.eq_true_of_not_eq_false (fun t => h47 z0 t z3)
    have b1 : A (false,6)=false := Bool.eq_false_of_not_eq_true (fun t => h60 t b0 z2)
    have b2 : A (false,7)=false := Bool.eq_false_of_not_eq_true (fun t => h62 t b0 z2)
    have b3 : A (true,6)=false := Bool.eq_false_of_not_eq_true (fun t => h64 b2 z1 t)
    exact h51 z0 b1 b3
  have h122 (z0 : A (true,6)=true) (z1 : A (false,10)=false) (z2 : A (true,10)=false) (z3 : A (false,9)=true) (z4 : A (true,9)=false) (z5 : A (false,5)=true) (z6 : A (false,8)=true) : False := by
    have b0 : A (true,3)=false := Bool.eq_false_of_not_eq_true (fun t => h52 z5 t z0)
    have b1 : A (false,4)=true := Bool.eq_true_of_not_eq_false (fun t => h91 z1 b0 z2 t)
    have b2 : A (false,7)=true := Bool.eq_true_of_not_eq_false (fun t => h64 t z6 z0)
    exact h118 b1 b2 z3 z0 z4
  have h123 (z0 : A (false,4)=false) (z1 : A (false,7)=false) (z2 : A (false,5)=true) (z3 : A (false,10)=false) (z4 : A (true,10)=false) : False := by
    have b0 : A (true,5)=false := Bool.eq_false_of_not_eq_true (fun t => h40 z0 z2 t)
    have b1 : A (false,6)=true := Bool.eq_true_of_not_eq_false (fun t => h57 t z1 b0)
    have b2 : A (true,3)=true := Bool.eq_true_of_not_eq_false (fun t => h91 z3 t z4 z0)
    exact h48 z2 b1 b2
  have h124 (z0 : A (true,8)=false) (z1 : A (true,9)=false) (z2 : A (true,10)=false) : False := by
    have b0 : A (false,9)=true := Bool.eq_true_of_not_eq_false (fun t => h79 t z0 z1)
    have b1 : A (true,7)=true := Bool.eq_true_of_not_eq_false (fun t => h120 t z0 z1)
    have b2 : A (false,10)=false := Bool.eq_false_of_not_eq_true (fun t => h80 b0 t b1)
    have b3 : A (false,8)=true := Bool.eq_true_of_not_eq_false (fun t => h77 t z0 z1)
    have b4 : A (false,5)=true := Bool.eq_true_of_not_eq_false (fun t => h121 t b3 b1 z1)
    have b5 : A (true,6)=false := Bool.eq_false_of_not_eq_true (fun t => h122 t b2 z2 b0 z1 b4 b3)
    have b6 : A (false,7)=false := Bool.eq_false_of_not_eq_true (fun t => h69 t b5 z0)
    have b7 : A (false,4)=true := Bool.eq_true_of_not_eq_false (fun t => h123 t b6 b4 b2 z2)
    have b8 : A (true,5)=true := Bool.eq_true_of_not_eq_false (fun t => h45 b7 t z1)
    have b9 : A (false,6)=false := Bool.eq_false_of_not_eq_true (fun t => h60 t b8 b1)
    have b10 : A (true,3)=false := Bool.eq_false_of_not_eq_true (fun t => h112 b0 t b1 b7)
    exact h55 b9 b10 b5
  have h125 (z0 : A (false,6)=false) (z1 : A (false,4)=true) (z2 : A (false,9)=true) (z3 : A (false,7)=false) (z4 : A (true,6)=false) : False := by
    have b0 : A (true,3)=true := Bool.eq_true_of_not_eq_false (fun t => h55 z0 t z4)
    have b1 : A (true,7)=true := Bool.eq_true_of_not_eq_false (fun t => h59 z0 z3 t)
    exact h112 z2 b0 b1 z1
  have h126 (z0 : A (false,4)=true) (z1 : A (false,7)=false) (z2 : A (true,6)=false) (z3 : A (true,9)=false) (z4 : A (false,5)=true) (z5 : A (false,9)=true) : False := by
    have b0 : A (false,6)=true := Bool.eq_true_of_not_eq_false (fun t => h125 t z0 z5 z1 z2)
    have b1 : A (true,3)=false := Bool.eq_false_of_not_eq_true (fun t => h48 z4 b0 t)
    have b2 : A (true,5)=true := Bool.eq_true_of_not_eq_false (fun t => h45 z0 t z3)
    have b3 : A (true,7)=false := Bool.eq_false_of_not_eq_true (fun t => h60 b0 b2 t)
    exact h94 b1 z2 b3 z3 z0 z1
  have h127 (z0 : A (false,7)=false) (z1 : A (false,5)=true) (z2 : A (true,10)=false) (z3 : A (true,9)=false) : False := by
    have b0 : A (true,8)=true := Bool.eq_true_of_not_eq_false (fun t => h124 t z3 z2)
    have b1 : A (true,6)=false := Bool.eq_false_of_not_eq_true (fun t => h68 z0 t b0)
    have b2 : A (false,8)=false := Bool.eq_false_of_not_eq_true (fun t => h66 z0 t b0)
    have b3 : A (false,9)=true := Bool.eq_true_of_not_eq_false (fun t => h75 b2 t z3)
    have b4 : A (false,4)=false := Bool.eq_false_of_not_eq_true (fun t => h126 t z0 b1 z3 z1 b3)
    have b5 : A (true,5)=false := Bool.eq_false_of_not_eq_true (fun t => h40 b4 z1 t)
    have b6 : A (true,7)=true := Bool.eq_true_of_not_eq_false (fun t => h63 z0 b5 t)
    have b7 : A (false,10)=false := Bool.eq_false_of_not_eq_true (fun t => h80 b3 t b6)
    exact h123 b4 z0 z1 b7 z2
  have h128 (z0 : A (true,6)=false) (z1 : A (false,7)=true) (z2 : A (true,8)=true) (z3 : A (true,9)=false) : False := by
    have b0 : A (false,8)=true := Bool.eq_true_of_not_eq_false (fun t => h65 z1 t z0)
    have b1 : A (false,9)=false := Bool.eq_false_of_not_eq_true (fun t => h72 b0 t z2)
    exact h111 b1 z0 z3 z1
  have h129 (z0 : A (false,5)=true) (z1 : A (true,9)=false) (z2 : A (true,10)=false) : False := by
    have b0 : A (false,7)=true := Bool.eq_true_of_not_eq_false (fun t => h127 t z0 z2 z1)
    have b1 : A (true,8)=true := Bool.eq_true_of_not_eq_false (fun t => h124 t z1 z2)
    have b2 : A (true,6)=true := Bool.eq_true_of_not_eq_false (fun t => h128 t b0 b1 z1)
    have b3 : A (false,8)=false := Bool.eq_false_of_not_eq_true (fun t => h70 t b2 b1)
    have b4 : A (false,9)=true := Bool.eq_true_of_not_eq_false (fun t => h75 b3 t z1)
    have b5 : A (false,4)=false := Bool.eq_false_of_not_eq_true (fun t => h118 t b0 b4 b2 z1)
    have b6 : A (true,7)=true := Bool.eq_true_of_not_eq_false (fun t => h119 z0 t b2 b5)
    have b7 : A (false,10)=false := Bool.eq_false_of_not_eq_true (fun t => h80 b4 t b6)
    have b8 : A (true,3)=false := Bool.eq_false_of_not_eq_true (fun t => h52 z0 t b2)
    exact h91 b7 b8 z2 b5
  have h130 (z0 : A (false,7)=true) (z1 : A (false,5)=false) (z2 : A (true,9)=false) : False := by
    have b0 : A (true,5)=true := Bool.eq_true_of_not_eq_false (fun t => h47 z1 t z2)
    have b1 : A (false,6)=false := Bool.eq_false_of_not_eq_true (fun t => h56 t z0 b0)
    have b2 : A (true,7)=false := Bool.eq_false_of_not_eq_true (fun t => h62 z0 b0 t)
    have b3 : A (false,4)=false := Bool.eq_false_of_not_eq_true (fun t => h43 t z1 z2)
    exact h99 z1 b1 b2 z2 b3 z0
  have h131 (z0 : A (true,9)=false) (z1 : A (true,10)=false) : False := by
    have b0 : A (false,5)=false := Bool.eq_false_of_not_eq_true (fun t => h129 t z0 z1)
    have b1 : A (false,7)=false := Bool.eq_false_of_not_eq_true (fun t => h130 t b0 z0)
    have b2 : A (true,8)=true := Bool.eq_true_of_not_eq_false (fun t => h124 t z0 z1)
    have b3 : A (true,6)=false := Bool.eq_false_of_not_eq_true (fun t => h68 b1 t b2)
    have b4 : A (false,6)=true := Bool.eq_true_of_not_eq_false (fun t => h51 b0 t b3)
    have b5 : A (false,8)=false := Bool.eq_false_of_not_eq_true (fun t => h66 b1 t b2)
    have b6 : A (false,9)=true := Bool.eq_true_of_not_eq_false (fun t => h75 b5 t z0)
    have b7 : A (true,3)=true := Bool.eq_true_of_not_eq_false (fun t => h53 b0 t b3)
    have b8 : A (true,5)=true := Bool.eq_true_of_not_eq_false (fun t => h47 b0 t z0)
    have b9 : A (false,4)=false := Bool.eq_false_of_not_eq_true (fun t => h43 t b0 z0)
    exact h104 b4 b6 b7 b8 b9 b1
  have h132 (z0 : A (true,6)=false) (z1 : A (false,7)=false) (z2 : A (false,4)=false) (z3 : A (true,9)=true) : False := by
    have b0 : A (false,5)=false := Bool.eq_false_of_not_eq_true (fun t => h42 z2 t z3)
    have b1 : A (true,5)=false := Bool.eq_false_of_not_eq_true (fun t => h44 z2 t z3)
    have b2 : A (false,9)=true := Bool.eq_true_of_not_eq_false (fun t => h103 b0 t b1 z0 z2 z1)
    have b3 : A (false,8)=false := Bool.eq_false_of_not_eq_true (fun t => h74 t b2 z3)
    have b4 : A (true,8)=false := Bool.eq_false_of_not_eq_true (fun t => h78 b2 t z3)
    exact h71 b3 z0 b4
  have h133 (z0 : A (false,7)=false) (z1 : A (false,4)=false) (z2 : A (true,9)=true) : False := by
    have b0 : A (true,6)=true := Bool.eq_true_of_not_eq_false (fun t => h132 t z0 z1 z2)
    have b1 : A (false,8)=false := Bool.eq_false_of_not_eq_true (fun t => h64 z0 t b0)
    have b2 : A (true,8)=false := Bool.eq_false_of_not_eq_true (fun t => h68 z0 b0 t)
    have b3 : A (false,9)=true := Bool.eq_true_of_not_eq_false (fun t => h73 b1 t b2)
    have b4 : A (true,5)=false := Bool.eq_false_of_not_eq_true (fun t => h44 z1 t z2)
    have b5 : A (true,7)=true := Bool.eq_true_of_not_eq_false (fun t => h63 z0 b4 t)
    have b6 : A (false,10)=false := Bool.eq_false_of_not_eq_true (fun t => h80 b3 t b5)
    have b7 : A (false,6)=true := Bool.eq_true_of_not_eq_false (fun t => h57 t z0 b4)
    have b8 : A (true,3)=false := Bool.eq_false_of_not_eq_true (fun t => h54 b7 t b0)
    have b9 : A (true,10)=false := Bool.eq_false_of_not_eq_true (fun t => h84 b3 b5 t)
    exact h91 b6 b8 b9 z1
  have h134 (z0 : A (true,7)=true) (z1 : A (true,6)=true) (z2 : A (false,4)=false) (z3 : A (true,9)=true) : False := by
    have b0 : A (false,5)=false := Bool.eq_false_of_not_eq_true (fun t => h42 z2 t z3)
    have b1 : A (false,7)=true := Bool.eq_true_of_not_eq_false (fun t => h133 t z2 z3)
    have b2 : A (false,6)=false := Bool.eq_false_of_not_eq_true (fun t => h58 t b1 z0)
    have b3 : A (true,3)=false := Bool.eq_false_of_not_eq_true (fun t => h92 t z1 z0 z3 z2 b1)
    exact h49 b0 b2 b3
  have h135 (z0 : A (false,9)=true) (z1 : A (false,7)=true) (z2 : A (true,9)=true) : False := by
    have b0 : A (false,8)=false := Bool.eq_false_of_not_eq_true (fun t => h74 t z0 z2)
    have b1 : A (true,8)=false := Bool.eq_false_of_not_eq_true (fun t => h78 z0 t z2)
    exact h67 z1 b0 b1
  have h136 (z0 : A (false,4)=false) (z1 : A (true,10)=false) : False := by
    have b0 : A (true,9)=true := Bool.eq_true_of_not_eq_false (fun t => h131 t z1)
    have b1 : A (false,5)=false := Bool.eq_false_of_not_eq_true (fun t => h42 z0 t b0)
    have b2 : A (false,7)=true := Bool.eq_true_of_not_eq_false (fun t => h133 t z0 b0)
    have b3 : A (false,9)=false := Bool.eq_false_of_not_eq_true (fun t => h135 t b2 b0)
    have b4 : A (true,7)=true := Bool.eq_true_of_not_eq_false (fun t => h85 b3 t z1)
    have b5 : A (true,6)=false := Bool.eq_false_of_not_eq_true (fun t => h134 b4 t z0 b0)
    have b6 : A (false,6)=true := Bool.eq_true_of_not_eq_false (fun t => h51 b1 t b5)
    exact h58 b6 b2 b4
  have h137 (z0 : A (false,7)=true) (z1 : A (true,10)=false) : False := by
    have b0 : A (false,4)=true := Bool.eq_true_of_not_eq_false (fun t => h136 t z1)
    have b1 : A (true,9)=true := Bool.eq_true_of_not_eq_false (fun t => h131 t z1)
    have b2 : A (false,9)=false := Bool.eq_false_of_not_eq_true (fun t => h135 t z0 b1)
    have b3 : A (true,7)=true := Bool.eq_true_of_not_eq_false (fun t => h85 b2 t z1)
    have b4 : A (true,5)=false := Bool.eq_false_of_not_eq_true (fun t => h62 z0 t b3)
    have b5 : A (false,5)=true := Bool.eq_true_of_not_eq_false (fun t => h41 b0 t b4)
    have b6 : A (false,6)=false := Bool.eq_false_of_not_eq_true (fun t => h58 t z0 b3)
    have b7 : A (true,3)=true := Bool.eq_true_of_not_eq_false (fun t => h106 b6 b2 t b4 b0 z0)
    have b8 : A (true,6)=false := Bool.eq_false_of_not_eq_true (fun t => h52 b5 b7 t)
    have b9 : A (false,8)=true := Bool.eq_true_of_not_eq_false (fun t => h65 z0 t b8)
    have b10 : A (true,8)=true := Bool.eq_true_of_not_eq_false (fun t => h69 z0 b8 t)
    exact h76 b9 b10 b1
  have h138 (z0 : A (false,5)=true) (z1 : A (true,7)=true) (z2 : A (true,9)=true) (z3 : A (false,7)=false) (z4 : A (false,4)=true) : False := by
    have b0 : A (true,5)=false := Bool.eq_false_of_not_eq_true (fun t => h46 z0 t z2)
    have b1 : A (false,6)=true := Bool.eq_true_of_not_eq_false (fun t => h57 t z3 b0)
    exact h97 z0 b1 z1 z2 z4 z3
  have h139 (z0 : A (true,7)=true) (z1 : A (false,4)=true) (z2 : A (false,7)=false) (z3 : A (true,9)=true) : False := by
    have b0 : A (false,5)=false := Bool.eq_false_of_not_eq_true (fun t => h138 t z0 z3 z2 z1)
    have b1 : A (true,5)=true := Bool.eq_true_of_not_eq_false (fun t => h41 z1 b0 t)
    have b2 : A (false,6)=false := Bool.eq_false_of_not_eq_true (fun t => h60 t b1 z0)
    have b3 : A (true,3)=true := Bool.eq_true_of_not_eq_false (fun t => h49 b0 b2 t)
    have b4 : A (true,6)=true := Bool.eq_true_of_not_eq_false (fun t => h51 b0 b2 t)
    exact h93 b3 b4 z0 z3 z1 z2
  have h140 (z0 : A (true,10)=false) : False := by
    have b0 : A (false,4)=true := Bool.eq_true_of_not_eq_false (fun t => h136 t z0)
    have b1 : A (false,7)=false := Bool.eq_false_of_not_eq_true (fun t => h137 t z0)
    have b2 : A (true,9)=true := Bool.eq_true_of_not_eq_false (fun t => h131 t z0)
    have b3 : A (true,7)=false := Bool.eq_false_of_not_eq_true (fun t => h139 t b0 b1 b2)
    have b4 : A (false,9)=true := Bool.eq_true_of_not_eq_false (fun t => h85 t b3 z0)
    have b5 : A (false,8)=false := Bool.eq_false_of_not_eq_true (fun t => h74 t b4 b2)
    have b6 : A (true,6)=false := Bool.eq_false_of_not_eq_true (fun t => h110 b4 t b2 b1)
    have b7 : A (true,8)=false := Bool.eq_false_of_not_eq_true (fun t => h78 b4 t b2)
    exact h71 b5 b6 b7
  have h141 (z0 : A (true,6)=false) (z1 : A (true,9)=true) (z2 : A (true,7)=false) (z3 : A (false,4)=true) (z4 : A (false,5)=false) : False := by
    have b0 : A (true,3)=true := Bool.eq_true_of_not_eq_false (fun t => h53 z4 t z0)
    have b1 : A (true,10)=true := Bool.eq_true_of_not_eq_false (fun t => h140 t)
    have b2 : A (false,10)=false := Bool.eq_false_of_not_eq_true (fun t => h90 t b0 b1 z3)
    have b3 : A (false,9)=true := Bool.eq_true_of_not_eq_false (fun t => h81 t b2 z2)
    have b4 : A (false,8)=false := Bool.eq_false_of_not_eq_true (fun t => h74 t b3 z1)
    have b5 : A (true,8)=false := Bool.eq_false_of_not_eq_true (fun t => h78 b3 t z1)
    exact h71 b4 z0 b5
  have h142 (z0 : A (true,9)=true) (z1 : A (false,7)=false) : False := by
    have b0 : A (false,4)=true := Bool.eq_true_of_not_eq_false (fun t => h133 z1 t z0)
    have b1 : A (true,7)=false := Bool.eq_false_of_not_eq_true (fun t => h139 t b0 z1 z0)
    have b2 : A (true,5)=true := Bool.eq_true_of_not_eq_false (fun t => h63 z1 t b1)
    have b3 : A (false,5)=false := Bool.eq_false_of_not_eq_true (fun t => h46 t b2 z0)
    have b4 : A (true,6)=true := Bool.eq_true_of_not_eq_false (fun t => h141 t z0 b1 b0 b3)
    have b5 : A (false,8)=false := Bool.eq_false_of_not_eq_true (fun t => h64 z1 t b4)
    have b6 : A (true,8)=false := Bool.eq_false_of_not_eq_true (fun t => h68 z1 b4 t)
    have b7 : A (false,9)=true := Bool.eq_true_of_not_eq_false (fun t => h73 b5 t b6)
    exact h110 b7 b4 z0 z1
  have h143 (z0 : A (true,7)=false) (z1 : A (false,5)=true) (z2 : A (false,7)=false) : False := by
    have b0 : A (false,6)=true := Bool.eq_true_of_not_eq_false (fun t => h59 t z2 z0)
    have b1 : A (true,3)=false := Bool.eq_false_of_not_eq_true (fun t => h48 z1 b0 t)
    have b2 : A (true,6)=false := Bool.eq_false_of_not_eq_true (fun t => h50 z1 b0 t)
    have b3 : A (true,9)=false := Bool.eq_false_of_not_eq_true (fun t => h142 t z2)
    have b4 : A (true,5)=true := Bool.eq_true_of_not_eq_false (fun t => h63 z2 t z0)
    have b5 : A (false,4)=true := Bool.eq_true_of_not_eq_false (fun t => h40 t z1 b4)
    exact h94 b1 b2 z0 b3 b5 z2
  have h144 (z0 : A (false,9)=false) (z1 : A (false,7)=false) : False := by
    have b0 : A (true,9)=false := Bool.eq_false_of_not_eq_true (fun t => h142 t z1)
    have b1 : A (false,8)=true := Bool.eq_true_of_not_eq_false (fun t => h75 t z0 b0)
    have b2 : A (true,8)=true := Bool.eq_true_of_not_eq_false (fun t => h79 z0 t b0)
    exact h66 z1 b1 b2
  have h145 (z0 : A (false,7)=false) : False := by
    have b0 : A (false,9)=true := Bool.eq_true_of_not_eq_false (fun t => h144 t z0)
    have b1 : A (true,10)=true := Bool.eq_true_of_not_eq_false (fun t => h140 t)
    have b2 : A (true,7)=false := Bool.eq_false_of_not_eq_true (fun t => h84 b0 t b1)
    have b3 : A (false,6)=true := Bool.eq_true_of_not_eq_false (fun t => h59 t z0 b2)
    have b4 : A (false,5)=false := Bool.eq_false_of_not_eq_true (fun t => h143 b2 t z0)
    have b5 : A (true,9)=false := Bool.eq_false_of_not_eq_true (fun t => h142 t z0)
    have b6 : A (true,5)=true := Bool.eq_true_of_not_eq_false (fun t => h47 b4 t b5)
    have b7 : A (false,4)=false := Bool.eq_false_of_not_eq_true (fun t => h43 t b4 b5)
    have b8 : A (true,3)=false := Bool.eq_false_of_not_eq_true (fun t => h104 b3 b0 t b6 b7 z0)
    have b9 : A (true,8)=true := Bool.eq_true_of_not_eq_false (fun t => h120 b2 t b5)
    have b10 : A (true,6)=false := Bool.eq_false_of_not_eq_true (fun t => h68 z0 t b9)
    exact h116 b8 z0 b10 b2 b5
  have h146 (z0 : A (true,7)=false) (z1 : A (true,9)=false) : False := by
    have b0 : A (false,7)=true := Bool.eq_true_of_not_eq_false (fun t => h145 t)
    have b1 : A (false,5)=true := Bool.eq_true_of_not_eq_false (fun t => h130 b0 t z1)
    have b2 : A (true,8)=true := Bool.eq_true_of_not_eq_false (fun t => h120 z0 t z1)
    have b3 : A (true,6)=true := Bool.eq_true_of_not_eq_false (fun t => h128 t b0 b2 z1)
    have b4 : A (false,8)=false := Bool.eq_false_of_not_eq_true (fun t => h70 t b3 b2)
    have b5 : A (false,9)=true := Bool.eq_true_of_not_eq_false (fun t => h75 b4 t z1)
    have b6 : A (false,6)=false := Bool.eq_false_of_not_eq_true (fun t => h50 b1 t b3)
    have b7 : A (true,5)=true := Bool.eq_true_of_not_eq_false (fun t => h61 b6 t z0)
    have b8 : A (false,4)=false := Bool.eq_false_of_not_eq_true (fun t => h101 b1 b5 b7 b3 t b0)
    exact h119 b1 z0 b3 b8
  have h147 (z0 : A (true,9)=false) : False := by
    have b0 : A (true,7)=true := Bool.eq_true_of_not_eq_false (fun t => h146 t z0)
    have b1 : A (true,10)=true := Bool.eq_true_of_not_eq_false (fun t => h131 z0 t)
    have b2 : A (false,9)=false := Bool.eq_false_of_not_eq_true (fun t => h84 t b0 b1)
    have b3 : A (false,8)=true := Bool.eq_true_of_not_eq_false (fun t => h75 t b2 z0)
    have b4 : A (false,7)=true := Bool.eq_true_of_not_eq_false (fun t => h145 t)
    have b5 : A (true,6)=true := Bool.eq_true_of_not_eq_false (fun t => h111 b2 t z0 b4)
    have b6 : A (true,8)=true := Bool.eq_true_of_not_eq_false (fun t => h79 b2 t z0)
    exact h70 b3 b5 b6
  have h148 (z0 : A (true,7)=true) (z1 : A (true,6)=true) : False := by
    have b0 : A (false,7)=true := Bool.eq_true_of_not_eq_false (fun t => h145 t)
    have b1 : A (false,6)=false := Bool.eq_false_of_not_eq_true (fun t => h58 t b0 z0)
    have b2 : A (true,10)=true := Bool.eq_true_of_not_eq_false (fun t => h140 t)
    have b3 : A (false,9)=false := Bool.eq_false_of_not_eq_true (fun t => h84 t z0 b2)
    have b4 : A (true,9)=true := Bool.eq_true_of_not_eq_false (fun t => h147 t)
    have b5 : A (false,4)=true := Bool.eq_true_of_not_eq_false (fun t => h134 z0 z1 t b4)
    have b6 : A (true,5)=false := Bool.eq_false_of_not_eq_true (fun t => h62 b0 t z0)
    have b7 : A (false,5)=true := Bool.eq_true_of_not_eq_false (fun t => h41 b5 t b6)
    have b8 : A (true,3)=false := Bool.eq_false_of_not_eq_true (fun t => h52 b7 t z1)
    exact h106 b1 b3 b8 b6 b5 b0
  have h149 (z0 : A (false,5)=true) (z1 : A (true,6)=true) : False := by
    have b0 : A (false,6)=false := Bool.eq_false_of_not_eq_true (fun t => h50 z0 t z1)
    have b1 : A (true,9)=true := Bool.eq_true_of_not_eq_false (fun t => h147 t)
    have b2 : A (true,5)=false := Bool.eq_false_of_not_eq_true (fun t => h46 z0 t b1)
    have b3 : A (true,7)=false := Bool.eq_false_of_not_eq_true (fun t => h148 t z1)
    exact h61 b0 b2 b3
  have h150 (z0 : A (false,6)=false) (z1 : A (false,5)=false) (z2 : A (true,7)=false) : False := by
    have b0 : A (false,7)=true := Bool.eq_true_of_not_eq_false (fun t => h59 z0 t z2)
    have b1 : A (true,9)=true := Bool.eq_true_of_not_eq_false (fun t => h130 b0 z1 t)
    have b2 : A (false,9)=false := Bool.eq_false_of_not_eq_true (fun t => h135 t b0 b1)
    have b3 : A (false,10)=true := Bool.eq_true_of_not_eq_false (fun t => h81 b2 t z2)
    have b4 : A (true,3)=true := Bool.eq_true_of_not_eq_false (fun t => h49 z1 z0 t)
    have b5 : A (true,10)=true := Bool.eq_true_of_not_eq_false (fun t => h137 b0 t)
    have b6 : A (true,5)=true := Bool.eq_true_of_not_eq_false (fun t => h61 z0 t z2)
    have b7 : A (false,4)=true := Bool.eq_true_of_not_eq_false (fun t => h44 t b6 b1)
    exact h90 b3 b4 b5 b7
  have h151 (z0 : A (true,6)=true) : False := by
    have b0 : A (false,7)=true := Bool.eq_true_of_not_eq_false (fun t => h145 t)
    have b1 : A (true,9)=true := Bool.eq_true_of_not_eq_false (fun t => h147 t)
    have b2 : A (false,9)=false := Bool.eq_false_of_not_eq_true (fun t => h135 t b0 b1)
    have b3 : A (false,5)=false := Bool.eq_false_of_not_eq_true (fun t => h149 t z0)
    have b4 : A (true,7)=false := Bool.eq_false_of_not_eq_true (fun t => h148 t z0)
    have b5 : A (false,6)=true := Bool.eq_true_of_not_eq_false (fun t => h150 t b3 b4)
    have b6 : A (true,3)=false := Bool.eq_false_of_not_eq_true (fun t => h54 b5 t z0)
    have b7 : A (true,5)=false := Bool.eq_false_of_not_eq_true (fun t => h56 b5 b0 t)
    have b8 : A (false,4)=false := Bool.eq_false_of_not_eq_true (fun t => h41 t b3 b7)
    exact h113 b2 b6 b4 b8
  have h152  : False := by
    have b0 : A (false,7)=true := Bool.eq_true_of_not_eq_false (fun t => h145 t)
    have b1 : A (true,6)=false := Bool.eq_false_of_not_eq_true (fun t => h151 t)
    have b2 : A (false,8)=true := Bool.eq_true_of_not_eq_false (fun t => h65 b0 t b1)
    have b3 : A (true,8)=true := Bool.eq_true_of_not_eq_false (fun t => h69 b0 b1 t)
    have b4 : A (true,9)=true := Bool.eq_true_of_not_eq_false (fun t => h147 t)
    exact h76 b2 b3 b4
  exact h152

def possible (a b : E) : Prop :=
  ∃ A, full (two a b) A ∧ cuts (two a b) A (fun k d =>
    side k (port A d a) ≠ side k (port A d b))

lemma reverse {a b : E} (h : possible a b) : possible b a := by
  obtain ⟨A,ha,hc⟩ := h
  have e : two b a=two a b := by funext i;simp [two,or_comm]
  unfold possible
  rw [e]
  refine ⟨A,ha,?_⟩
  intro k v w ne d
  exact (hc k v w ne d).imp Ne.symm id

lemma extract {a b : E} {H : V → E → Bool}
    (t : Flag.Turn (stars s) {(a,b)} Prod.fst Prod.snd H) : possible a b := by
  let A (e : E) := H e.2 e
  have us (e : E) : Flag.used {(a,b)} Prod.fst Prod.snd e ↔ two a b e=true := by
    simp [Flag.used,two]
  have src (e : E) : e ∈ stars s e.2 := (inc _ _).mpr (Or.inl rfl)
  have keep (e : E) (hm : two a b e=false) (v : V) (hv : e ∈ stars s v) :
      H v e=A e :=
    t.intact e (by rw [us,hm];decide) v _ hv (src e)
  have flip (e : E) (hm : two a b e=true) (v : V) (hv : e ∈ stars s v) (ne : v≠e.2) :
      H v e= !(A e) := by
    obtain ⟨i,hi,eq⟩ := t.both e ((us e).mpr hm) (!A e)
    have hi' : i≠e.2 := by
      intro h
      subst i
      change A e= !(A e) at eq
      cases u : A e <;> rw [u] at eq <;> contradiction
    have vi := ((inc _ _).mp hv).resolve_left (Ne.symm ne)
    have ii := ((inc _ _).mp hi).resolve_left (Ne.symm hi')
    rw [vi.symm.trans ii,eq]
  have place (e : E) (hm : two a b e=true) (v : V) (hv : e ∈ stars s v)
      (d : Bool) (c : H v e=d) : v=port A d e := by
    unfold port
    by_cases ne : v=e.2
    · subst v
      rw [if_pos (show A e=d from c)]
    have nd : A e≠d := by
      intro e'
      rw [flip _ hm _ hv ne,e'] at c
      cases d <;> contradiction
    rw [if_neg nd]
    exact (((inc _ _).mp hv).resolve_left (Ne.symm ne)).symm
  refine ⟨A,?_,?_⟩
  · intro v d
    suffices atColor (stars s) (face (two a b) A v) v d=atColor (stars s) (H v) v d by
      rw [this,t.degree]
    apply filter_congr
    intro e he
    suffices face (two a b) A v e=H v e by rw [this]
    unfold face
    cases hm : two a b e with
    | false => simp [keep e hm v he]
    | true =>
      by_cases ne : v=e.2
      · subst v;simp [A]
      simp [ne,flip e hm v he ne]
  intro k v w ne d
  by_cases link : side k (port A d a) ≠ side k (port A d b)
  · exact .inl link
  right
  by_contra! bad
  let Z (i : V) : ZMod 2 := if side k i then 1 else 0
  have eq : Z v = Z w := by
    apply t.conn d Z _ _ v w
    · intro e notu i j hi hj c
      have hm : two a b e=false := Bool.eq_false_of_not_eq_true (mt (us e).mpr notu)
      have he : side k e.2=side k (dst e) :=
        Classical.byContradiction (fun p => bad e hm p ((keep e hm i hi).symm.trans c))
      have atv (l : V) (hl : e ∈ stars s l) : side k l=side k e.2 := by
        rcases (inc _ _).mp hl with hl|hl
        · exact congrArg (side k) hl.symm
        exact (congrArg (side k) hl.symm).trans he.symm
      unfold Z
      rw [atv i hi,atv j hj]
    · intro e he i j hi hj ci cj
      obtain rfl := mem_singleton.mp he
      have hi' := place a (by simp [two]) i hi d ci
      have hj' := place b (by simp [two]) j hj d cj
      unfold Z
      rw [hi',hj',not_not.mp link]
  unfold Z at eq
  apply ne
  cases h1 : side k v <;> cases h2 : side k w <;> simp [h1,h2] at eq ⊢

abbrev x : E := (false,1)
abbrev y : E := (false,4)
abbrev z : E := (false,7)

def links : SimpleGraph E where
  Adj a b := (a=x ∧ b=y) ∨ (a=y ∧ b=x) ∨ (a=y ∧ b=z) ∨ (a=z ∧ b=y)
  symm := by
    constructor
    intro a b
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> tauto
  loopless := by
    constructor
    intro v
    rintro (⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩) <;> revert h <;> decide

lemma fixed : immobile s links := by
  intro S ne adj hm H t
  obtain ⟨⟨a,b⟩,mem⟩ := ne
  have center (j) (hj : j ∈ S) : y ∈ ({j.1,j.2} : Set E) := by
    have lj := adj j hj
    simp only [links] at lj
    rcases lj with h|h|h|h
    · exact .inr h.2.symm
    · exact .inl h.1.symm
    · exact .inl h.1.symm
    · exact .inr h.2.symm
  have only : S={(a,b)} := by
    ext j
    rw [mem_singleton]
    refine ⟨fun hj => ?_,fun h => h.symm ▸ mem⟩
    by_contra diff
    exact Set.disjoint_left.mp (hm j hj _ mem diff) (center j hj) (center _ mem)
  rw [only] at t
  have h := extract t
  have n1 : ¬possible x y := fun ⟨_,r,c⟩ => turn1 r c
  have n2 : ¬possible y z := fun ⟨_,r,c⟩ => turn2 r c
  have edge : links.Adj a b := adj _ mem
  simp only [links] at edge
  rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact n1 h
  · exact n1 (reverse h)
  · exact n2 h
  · exact n2 (reverse h)

lemma validWord (i : Fin 9) : Sig.valid s (word i) := ⟨root,pins,pins_mem,good i⟩

end OP3440.Check11

open OP3440.Check11

open OP3440.Cord OP3440.Trace OP3440.Sig in
theorem not_op3440_positive_rank_local_exclusion :
    ∃ n : ℕ, 2 ≤ n ∧
      ∃ (s : Bool → Fin n → Fin n) (z : Bool × Fin n) (F : SimpleGraph (Bool × Fin n))
        (a : Bool × Fin n), Orders s ∧ 0 < dimension s z ∧ immobile s F ∧
        (let K := {b | F.Reachable a b}
         ((∃ x∈K, ∃ y∈K, ∀ A, valid s A → A x ≠ A y) ∨
          ∃ x∈K, ∃ y∈K, ∃ t∈K, OP3440.Sig.split (valid s) x y t ∧
            OP3440.Sig.split (valid s) y t x ∧ OP3440.Sig.split (valid s) t x y)) := by
  refine ⟨11,by decide,s,(false,0),links,y,orders,pos,fixed,.inr ?_⟩
  have a : links.Adj y x := by simp [links]
  have b : links.Adj y z := by simp [links]
  refine ⟨x,a.reachable,y,.refl y,z,b.reachable,?_,?_,?_⟩
  · exact ⟨word 5,validWord 5,by decide,by decide⟩
  · exact ⟨word 3,validWord 3,by decide,by decide⟩
  · exact ⟨word 1,validWord 1,by decide,by decide⟩
