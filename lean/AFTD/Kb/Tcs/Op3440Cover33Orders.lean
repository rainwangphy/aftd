import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440ProperCutSwitch
import AFTD.Kb.Tcs.Op3440ComponentSignatureObstruction
import AFTD.Kb.Tcs.Op3440IncidentParitySpace
import AFTD.Kb.Tcs.Op3440BlueTwinReduction
import AFTD.Kb.Tcs.Op3440CommonTrackModel
import AFTD.Kb.Tcs.Op3440SwitchingIncidenceTest
import AFTD.Kb.Tcs.Op3440LinkSignatureExchange
import AFTD.Kb.Tcs.Op3440MatchingSupport
import AFTD.Kb.Tcs.Op3440PinnedTourParity
import AFTD.Kb.Tcs.V

/-!
# op3440_cover33_orders

Topic: graphs   Node: bec037cd44dd

Provenance: helper lemma. OP-3440, arXiv:2612.14683 Conjecture 1 and Section 2. Internal certificate for not_op3440_simple_exclusive_covers from 65546–51.

The two specified successor maps on 33 sites are cyclic orders.
-/

set_option maxHeartbeats 13500000
set_option maxRecDepth 5500
namespace OP3440.Check33
open Finset Shade Trace Cord

abbrev V := Fin 33
abbrev E := Bool × V
abbrev Col := E → Bool
def s (d : Bool) (i : V) : V :=
  if d then Fin.ofNat 33 ((178248397391889804994840357576103588562887871296526826107483 >>> (i.val*6)) % 64) else i + 1
def dst (e : E) := s e.1 e.2
def root : V := 19
def pins (d : Bool) : E := (false,if d then 19 else 18)

lemma orders : Orders s := by
  have single : ∀ d : Bool, ∀ i j, s d i=s d j → i=j := by decide +kernel
  have reach : ∀ d : Bool, ∀ i j : V, ∃ k : Fin 33, (s d)^[k.val] i=j := by decide +kernel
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
  · exact second s 18 false
  · exact first s 19 false

def color (k : ℕ) (e : E) : Bool := k.testBit (if e.1 then e.2.val+33 else e.2.val)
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

lemma pair_cuts {A : Col} (h : Seam.Good (stars s) A) :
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
  have same := h.conn B (by
    intro i e he f hf eq
    by_cases q : A f=d
    · exact (atSite i e he (eq.trans q)).trans (atSite i f hf q).symm
    simp [B,eq,q])
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<(atColor (stars s) A v d).card by rw [h.deg];decide)
  have eq (i : V) : b i = B p := by
    obtain ⟨e,he⟩ := card_pos.mp (show 0<(atColor (stars s) A i d).card by rw [h.deg];decide)
    obtain ⟨hi,hd⟩ := mem_filter.mp he
    rw [←atSite i e hi hd,same e p (hd.trans (mem_filter.mp hp).2.symm)]
  have t := (eq v).trans (eq w).symm
  unfold b at t
  apply ne
  cases h1 : side k v <;> cases h2 : side k w <;> simp [h1,h2] at t ⊢

/- The two bitmasks of a forbidden assignment give the required ones and
zeros, respectively. A resolution can forget a one on the left and a zero
on the right. The kernel reduces just the masks between successive lines. -/
abbrev Mask := ℕ × ℕ

def edge (i : ℕ) : E := (decide (33 ≤ i),⟨i%33,Nat.mod_lt _ (by decide)⟩)
def ix (e : E) := if e.1 then e.2.val+33 else e.2.val
lemma edge_ix : ∀ e, edge (ix e)=e := by decide +kernel
def Fits (A : Col) (p : Mask) : Prop :=
  ∀ i, (p.1.testBit i = true → A (edge i)=true) ∧ (p.2.testBit i = true → A (edge i)=false)
def Ban (A : Col) (p : Mask) := ¬ Fits A p

def strip (p i : ℕ) := p ^^^ (p &&& 2^i)
def mix (i : ℕ) (p q : Mask) : Mask := (strip p.1 i ||| q.1,p.2 ||| strip q.2 i)

lemma r {A : Col} (i : ℕ) {p q : Mask} (x : Ban A p) (y : Ban A q) : Ban A (mix i p q) := by
  intro h
  cases c : A (edge i)
  · apply y
    intro j
    have z := h j
    simp only [mix,Nat.testBit_or,Bool.or_eq_true] at z
    refine ⟨fun v => z.1 (.inr v),fun v => ?_⟩
    by_cases e : i=j
    · rwa [←e]
    apply z.2
    exact .inr (by simp [strip,Nat.testBit_two_pow,e,v])
  · apply x
    intro j
    have z := h j
    simp only [mix,Nat.testBit_or,Bool.or_eq_true] at z
    refine ⟨fun v => ?_,fun v => z.2 (.inl v)⟩
    by_cases e : i=j
    · rwa [←e]
    apply z.1
    exact .inl (by simp [strip,Nat.testBit_two_pow,e,v])

lemma endBan {A : Col} (x : Ban A (0,0)) : False := x (by intro i;simp)

def requires (p : Mask) (e : E) (d : Bool) := (if d then p.1 else p.2).testBit (ix e)

lemma seen {p : Mask} {A : Col} (h : Fits A p) (e : E) (d : Bool)
    (u : requires p e d=true) : A e=d := by
  rw [←edge_ix e]
  cases d
  · exact (h _).2 u
  · exact (h _).1 u

lemma shut {m A : Col} {ex : ℕ → Bool → Prop} {p : Mask} (h : Fits A p) (hc : cuts m A ex)
    (k : ℕ) (v w : V) (neq : side k v ≠ side k w) (d : Bool) (no : ¬ex k d)
    (ok : ∀ e, m e=false → cross k e → requires p e (!d)=true) : False := by
  obtain ⟨e,m0,cr,a⟩ := (hc k v w neq d).resolve_left no
  have b := seen h e _ (ok e m0 cr)
  rw [a] at b
  cases d <;> contradiction

lemma missing {A : Col} {p : Mask} (h : Fits A p) (W : Col) (ne : A ≠ W)
    (ok : ∀ e, requires p e (W e)=true) : False := ne (funext fun e => seen h _ _ (ok e))

end OP3440.Check33

open Finset OP3440 OP3440.Check33 OP3440.Shade OP3440.Trace OP3440.Cord in
theorem op3440_cover33_orders : Orders s := by
  exact orders
