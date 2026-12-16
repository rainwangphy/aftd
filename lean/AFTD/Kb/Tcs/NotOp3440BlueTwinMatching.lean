import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440BlueTwinReduction
import AFTD.Kb.Tcs.Op3440SwitchingIncidenceTest
import AFTD.Kb.Tcs.Op3440MatchingSupport
import AFTD.Kb.Tcs.Op3440CommonTrackModel
import AFTD.Kb.Tcs.Op3440PinnedTourParity
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.G

/-!
# not_op3440_blue_twin_matching

Topic: graphs   Node: 6a630c3c2aa3

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1 and Section 2. Clean links between tracks of complementary tours for op3440_detour_cummerbund_common_vertices.

On a finite set of at least two sites take two cyclic successor orders called red and blue, retaining parallel tracks as distinct. Take a simple graph on the tracks such that all blue tracks and all their red parallel partners, allowing reversed orientation, belong to one connected component. A switch consists of a nonempty matching of graph edges and a Boolean color at each incidence, two incidences of each color per site. Tracks in the matching reverse color across their two ends, while the others keep it. For each color the sites must be connected using intact tracks of that color and the joins between the ends of that color of each matched pair of tracks. For some finite number of sites, numbered consecutively from zero, such orders and a graph exist with no switch.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Spokes
open Finset SimpleGraph Cord Net Flag Shade

def wires : List (ℕ × ℕ) := [(0,10),(2,13),(3,1),(5,7),(6,1),(8,4),(9,7),(11,7),(12,10),(14,1),(1,7),(1,25),(1,28),(4,25),(7,10),(7,16),(7,19),(10,13),(10,22),(15,10),(17,13),(18,1),(20,7),(21,1),(23,4),(24,7),(26,7),(27,10),(29,1)]

def AnyP {α : Type} (f : α → Prop) : List α → Prop
  | [] => False
  | x :: xs => (f x → False) → AnyP f xs

lemma witness {α : Type} {f : α → Prop} {l : List α}
    {x : α} (h : x ∈ l) (hx : f x) : AnyP f l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    intro no
    rcases List.mem_cons.mp h with h|h
    · exact (no (h ▸ hx)).elim
    exact ih h

structure Val where
  x : ℕ → ℕ → Prop
  t : ℕ → Prop
  l : ℕ → Prop
  g : ℕ → Prop

def conflict (a b c d : ℕ) : Bool :=
  (a == c || a == d || b == c || b == d) && !((a == c && b == d) || (a == d && b == c))

def loc (v : Val) (i : ℕ) : Prop :=
  let j := (i+1)%15
  (¬v.t i → ¬v.t (i+15) → ¬v.g i) ∧
  (v.g j ↔ (v.g i ↔ (v.t i ↔ v.t (i+15)))) ∧
  (v.g i ↔ (v.l i ↔ v.l (i+15))) ∧
  (v.g j → (v.l j ↔ (v.l i ↔ v.t i)))

def col (p q i : ℕ) : Bool := decide (p < i % 15 ∧ i % 15 ≤ q)
def edge (p q i : ℕ) : Bool := col p q i != col p q (i+1)

def moves (p q : ℕ) (z : ℕ × ℕ) : Bool :=
  edge p q z.1 || edge p q z.2 || col p q z.1 != col p q z.2

def posBit (b : Bool) (P : Prop) : Prop := if b then P else ¬P
def straight (v : Val) (d : Bool) (i : ℕ) : Prop :=
  ¬v.t i ∧ posBit d (v.l i)
def turn (v : Val) (p q : ℕ) (d : Bool) (z : ℕ × ℕ) : Prop :=
  let a := z.1
  let b := z.2
  if edge p q a then
    if edge p q b then v.x a b ∧ (v.l a ↔ v.l b)
    else v.x a b ∧ posBit (if col p q a != col p q b then d else !d) (v.l a)
  else if edge p q b then
    v.x a b ∧ posBit (if col p q a != col p q b then d else !d) (v.l b)
  else v.x a b

def reaches (v : Val) (p q : ℕ) (d : Bool) : Prop :=
  (straight v d p → False) → (straight v d q → False) →
  (straight v d (p+15) → False) → (straight v d (q+15) → False) →
  AnyP (turn v p q d) (wires.filter (moves p q))

structure Good (v : Val) : Prop where
  hit : AnyP (fun z => v.x z.1 z.2) wires
  one : ∀ a b c d, (a < 30 ∧ b < 30 ∧ c < 30 ∧ d < 30) → conflict a b c d → v.x a b → v.x c d → False
  ends : ∀ a b, v.x a b → v.t a ∧ v.t b
  onTrack : ∀ i, i < 30 → v.t i → AnyP (fun z => v.x z.1 z.2)
      (wires.filter fun z => z.1 == i || z.2 == i)
  here : ∀ i, i < 15 → loc v i
  path : ∀ p q, p < q → q < 15 → ∀ d, reaches v p q d

end OP3440.Spokes

namespace OP3440.Spokes
open Finset SimpleGraph Cord Net Flag Shade

abbrev Y := Fin 15
abbrev B := Bool × Y
abbrev Sel := Finset (B × B)
def sid (i : ℕ) : Y := ⟨i%15, Nat.mod_lt i (by decide)⟩
def slot (i : ℕ) : B := (decide (15 ≤ i), sid i)
def num (e : B) : ℕ := e.2.val + if e.1 then 15 else 0
def rot (_ : Bool) (x : Y) := x+1

lemma lo (e : B) : num e < 30 := by unfold num; split <;> omega
lemma code (e : B) : slot (num e) = e := by
  exact (by decide : ∀ e : B, slot (num e) = e) e
lemma decode (i : ℕ) (hi : i < 30) : num (slot i) = i := by
  exact (by decide : ∀ i : Fin 30, num (slot i.val) = i.val) ⟨i,hi⟩
lemma add (i : ℕ) : sid (i+1) = sid i + 1 := by
  apply Fin.ext
  simp [sid,Fin.add_def,Nat.add_mod]
lemma startEq (i : ℕ) (hi : i < 15) : slot i = (false,sid i) := by simp [slot,hi]
lemma endEq (i : ℕ) : slot (i+15) = (true,sid i) := by
  simp [slot,sid,Nat.add_mod]
lemma slotAll (i : ℕ) (hi : i < 30) :
    slot i = (false,sid i) ∨ slot i = (true,sid i) :=
  (by decide : ∀ i : Fin 30, slot i.val = (false,sid i.val) ∨
    slot i.val = (true,sid i.val)) ⟨i,hi⟩
lemma each (e : B) (x : Y) :
    e ∈ stars rot x ↔ e.2 = x ∨ e.2 + 1 = x := inc _ _
lemma inL (e : B) : e ∈ stars rot e.2 := (each _ _).mpr (.inl rfl)
lemma inR (e : B) : e ∈ stars rot (e.2 + 1) := (each _ _).mpr (.inr rfl)

lemma orders15 : Orders rot := by
  refine ⟨fun _ => (by decide : ∀ x : Y, x ≠ x + 1),
    fun _ _ _ h => add_right_cancel h,?_⟩
  intro d f b h v
  have step : ∀ n : ℕ, ∀ u : Y, u + sid n = b → f u = f b := by
    intro n
    induction n with
    | zero => simp [show sid 0 = 0 by rfl]
    | succ n ih =>
      intro u he
      by_cases eq : u = b
      · rw [eq]
      refine (h u eq).trans (ih (u+1) ?_)
      rw [OP3440.Spokes.add,add_comm (sid n),← add_assoc] at he
      exact he
  exact step (b-v).val v (by
    have hh : sid (b-v).val = b-v := by ext; simp [sid]
    rw [hh]; abel)

def wireGraph : SimpleGraph B where
  Adj x y := x ≠ y ∧ ((num x,num y) ∈ wires ∨ (num y,num x) ∈ wires)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma hop (a b : ℕ) (h : a < 30 ∧ b < 30 ∧ a ≠ b ∧ ((a,b) ∈ wires ∨ (b,a) ∈ wires)) :
    wireGraph.Reachable (slot a) (slot b) := by
  apply SimpleGraph.Adj.reachable
  change slot a ≠ slot b ∧ ((num (slot a),num (slot b)) ∈ wires ∨
    (num (slot b),num (slot a)) ∈ wires)
  rw [decode _ h.1,decode _ h.2.1]
  refine ⟨fun he => h.2.2.1 ?_,h.2.2.2⟩
  simpa only [decode _ h.1,decode _ h.2.1] using congrArg num he

variable {S : Sel} {H : Y → B → Bool}
abbrev mark (S : Sel) (e : B) := used S Prod.fst Prod.snd e
abbrev Turns (S : Sel) (H : Y → B → Bool) := Turn (stars rot) S Prod.fst Prod.snd H

def info (S : Sel) (H : Y → B → Bool) : Val where
  x a b := (slot a,slot b) ∈ S ∨ (slot b,slot a) ∈ S
  t i := mark S (slot i)
  l i := H (sid i) (slot i) = true
  g i := H (sid i) (false,sid i) = H (sid i) (true,sid i)

lemma saturated (ht : Turns S H) (x a : Y) (ha : a = x ∨ a+1 = x)
    (d : Bool) (hp : ∀ b, H x (b,a) = d)
    (e : B) (he : e ∈ stars rot x) (hd : H x e = d) : e.2 = a := by
  have eq : ({(false,a),(true,a)} : Finset B) = atColor (stars rot) (H x) x d := by
    apply eq_of_subset_of_card_le
    · intro l hl
      simp only [mem_insert,mem_singleton] at hl
      rcases hl with rfl|rfl <;> exact mem_filter.mpr ⟨(each _ _).mpr ha,hp _⟩
    rw [ht.degree,card_pair (by simp)]
  have hh := show e ∈ atColor (stars rot) (H x) x d from mem_filter.mpr ⟨he,hd⟩
  rw [← eq,mem_insert,mem_singleton] at hh
  rcases hh with rfl|rfl <;> rfl

lemma no_double (ht : Turns S H) (a : Y)
    (h0 : ¬mark S (false,a)) (h1 : ¬mark S (true,a)) :
    H a (false,a) ≠ H a (true,a) := by
  intro hh
  let d := H a (false,a)
  have notused (b) : ¬mark S (b,a) := by cases b; exact h0; exact h1
  have hd (b) : H a (b,a) = d := by cases b; rfl; exact hh.symm
  let Z (x : Y) : ZMod 2 := if x = a ∨ x = a+1 then 1 else 0
  have inside (x : Y) (e : B) (he : e ∈ stars rot x) (hx : H x e = d) :
      (x = a ∨ x = a+1) ↔ e.2 = a := by
    constructor
    · intro h
      rcases h with h|h <;> subst x
      · exact saturated ht _ _ (.inl rfl) _ hd _ he hx
      exact saturated ht _ _ (.inr rfl) d (fun b =>
        (ht.intact (b,a) (notused b) _ _ (inR _) (inL _)).trans (hd b)) _ he hx
    intro ha
    rw [← ha]
    exact ((each _ _).mp he).imp Eq.symm Eq.symm
  have no (x e) (hu : mark S e) (he : e ∈ stars rot x) (hx : H x e = d) : Z x = 0 := by
    apply if_neg
    intro h
    have eqa : e.2 = a := (inside _ _ he hx).mp h
    exact notused e.1 (by rw [← eqa]; exact hu)
  have hz := ht.conn d Z (by
    intro e hn x y hx hy h
    have h' := (ht.intact e hn x y hx hy).symm.trans h
    unfold Z
    simp only [inside _ _ hx h,inside _ _ hy h']) (by
    intro i hi x y hx hy he hf
    exact (no _ i.1 ⟨i,hi,.inl rfl⟩ hx he).trans (no _ i.2 ⟨i,hi,.inr rfl⟩ hy hf).symm)
  have hn : a+2 ≠ a ∧ a+2 ≠ a+1 :=
    (by decide : ∀ a : Y, a+2 ≠ a ∧ a+2 ≠ a+1) a
  have hb := hz a (a+2)
  simp [Z,hn.1,hn.2] at hb

end OP3440.Spokes

namespace OP3440.Spokes
open Finset SimpleGraph Cord Net Flag Shade

variable {S : Sel} {H : Y → B → Bool}

lemma diff_bit (ht : Turns S H) (e : B) :
    mark S e ↔ H e.2 e ≠ H (e.2+1) e := by
  constructor
  · intro h he
    obtain ⟨x,hx,hh⟩ := ht.both e h (!(H e.2 e))
    rcases (each _ _).mp hx with h1|h1 <;> subst x
    · simp at hh
    rw [← he] at hh
    simp at hh
  exact fun ne => by
    by_contra h
    exact ne (ht.intact e h _ _ (inL e) (inR e))

lemma across (ht : Turns S H) (i : Y) :
    let j := i+1
    (H j (false,i) = H j (true,i) ↔ H j (false,j) = H j (true,j)) ∧
    (H j (false,j) = H j (true,j) → H j (false,i) ≠ H j (false,j)) := by
  let j := i+1
  have hn : i ≠ j := orders15.ne false i
  have h1 (h : H j (false,i) = H j (true,i)) (b : Bool) :
      H j (b,j) ≠ H j (false,i) := by
    intro he
    exact hn.symm (saturated ht j i (.inr rfl) _ (fun u => by cases u; rfl; exact h.symm)
      (b,j) (inL _) he)
  have h2 (h : H j (false,j) = H j (true,j)) (b : Bool) :
      H j (b,i) ≠ H j (false,j) := by
    intro he
    exact hn (saturated ht j j (.inl rfl) _ (fun u => by cases u; rfl; exact h.symm)
      (b,i) (inR _) he)
  have eq (a b c : Bool) : a ≠ c → b ≠ c → a = b :=
    (by decide : ∀ x y z : Bool, x ≠ z → y ≠ z → x = y) a b c
  exact ⟨⟨fun h => eq _ _ _ (h1 h false) (h1 h true),
    fun h => eq _ _ _ (h2 h false) (h2 h true)⟩,fun h => h2 h false⟩

lemma local15 (ht : Turns S H) (i : ℕ) (hi : i < 15) :
    loc (info S H) i := by
  have hj : sid ((i+1)%15) = sid i + 1 := by
    rw [← OP3440.Spokes.add]
    simp [sid]
  have hu : (i+1)%15 < 15 := Nat.mod_lt _ (by decide)
  simp only [loc,info,startEq i hi,endEq i,startEq _ hu,hj]
  rw [show sid (i+15) = sid i by simp [sid]]
  have hm := no_double ht (sid i)
  obtain ⟨h0,h1⟩ := across ht (sid i)
  refine ⟨hm,?_⟩
  rw [diff_bit ht,diff_bit ht]
  dsimp only
  have fact : ∀ a b c d e f : Bool, (c = d ↔ e = f) → (e = f → c ≠ e) →
      ((e = f ↔ (a = b ↔ (a ≠ c ↔ b ≠ d))) ∧
       (a = b ↔ (a = true ↔ b = true)) ∧
       (e = f → (e = true ↔ (a = true ↔ a ≠ c)))) := by
    intro a b c d e f
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
  exact fact (H (sid i) (false,sid i)) (H (sid i) (true,sid i)) _ _ _ _ h0 h1

def valid {S : Sel} : Prop := ∀ p ∈ S, wireGraph.Adj p.1 p.2

lemma code_set {e f : B} (h : wireGraph.Adj e f) :
    (num e,num f) ∈ wires ∨ (num f,num e) ∈ wires := h.2

lemma x_member (S : Sel) (H : Y → B → Bool) {a b : B}
    (h : (a,b) ∈ S ∨ (b,a) ∈ S) : (info S H).x (num a) (num b) := by
  simp only [info,code]
  exact h

lemma touched (a b : ℕ) (hx : (info S H).x a b) :
    (info S H).t a ∧ (info S H).t b := by
  rcases hx with h|h
  · exact ⟨⟨_,h,.inl rfl⟩,⟨_,h,.inr rfl⟩⟩
  exact ⟨⟨_,h,.inr rfl⟩,⟨_,h,.inl rfl⟩⟩

lemma pair_one (hm : matching S) (a b c d : ℕ)
    (hc : a < 30 ∧ b < 30 ∧ c < 30 ∧ d < 30) (h : conflict a b c d)
    (h1 : (info S H).x a b) (h2 : (info S H).x c d) : False := by
  simp [conflict] at h
  have he : ¬Disjoint ({slot a,slot b} : Set B) {slot c,slot d} := by
    simp only [Set.disjoint_left,Set.mem_insert_iff,Set.mem_singleton_iff]
    grind
  have hne : ¬((slot a = slot c ∧ slot b = slot d) ∨ (slot a = slot d ∧ slot b = slot c)) := by
    have ha := decode a hc.1
    have hb := decode b hc.2.1
    have hh := decode c hc.2.2.1
    have hd := decode d hc.2.2.2
    grind
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;>
    have hsep := hm _ h1 _ h2 (by simp only [ne_eq,Prod.mk.injEq]; tauto)
  · exact he hsep
  · exact he (by rw [Set.pair_comm (slot c)]; exact hsep)
  · exact he (by rw [Set.pair_comm (slot a)]; exact hsep)
  exact he (by rw [Set.pair_comm (slot c),Set.pair_comm (slot a)]; exact hsep)

end OP3440.Spokes

namespace OP3440.Spokes
open Finset SimpleGraph Cord Net Flag Shade

variable {S : Sel} {H : Y → B → Bool}

lemma boundary {p q i : ℕ} (hp : p < q) (hq : q < 15) (he : edge p q i) :
    i%15 = p ∨ i%15 = q := by
  by_contra hh
  have heq : col p q i = col p q (i+1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [col,decide_eq_true_eq]
    omega
  simp [edge,heq] at he

def paint (p q : ℕ) (x : Y) := col p q x.val

lemma leftPaint (p q i : ℕ) : paint p q (slot i).2 = col p q i := by
  simp [paint,slot,sid,col]

lemma rightPaint (p q i : ℕ) : paint p q ((slot i).2+1) = col p q (i+1) := by
  change paint p q (sid i + 1) = _
  rw [← OP3440.Spokes.add]
  exact leftPaint p q (i+1)

lemma straight_hit (ht : Turns S H) (p q : ℕ) (hp : p < q) (hq : q < 15)
    (d : Bool) (e : B) (hn : ¬mark S e) (x y : Y)
    (hx : e ∈ stars rot x) (hy : e ∈ stars rot y) (hd : H x e = d)
    (he : paint p q x ≠ paint p q y)
    (s1 : straight (info S H) d p → False) (s2 : straight (info S H) d q → False)
    (s3 : straight (info S H) d (p+15) → False)
    (s4 : straight (info S H) d (q+15) → False) : False := by
  have a : paint p q e.2 ≠ paint p q (e.2+1) := by
    rcases (each _ _).mp hx with rfl|rfl <;> rcases (each _ _).mp hy with rfl|rfl <;> grind
  have hb : edge p q (num e) := by
    unfold edge
    rw [← leftPaint,← rightPaint,code]
    simpa using a
  have st : straight (info S H) d (num e) := by
    have h := (ht.intact e hn x _ hx (inL e)).symm.trans hd
    change (¬mark S (slot (num e))) ∧ posBit d (H (slot (num e)).2 (slot (num e)) = true)
    rw [code,h]
    cases d <;> simp [posBit,hn]
  have hi := lo e
  have := boundary hp hq hb
  rcases (show num e = p ∨ num e = q ∨ num e = p+15 ∨ num e = q+15 by omega) with h|h|h|h
  · rw [h] at st; exact s1 st
  · rw [h] at st; exact s2 st
  · rw [h] at st; exact s3 st
  rw [h] at st; exact s4 st

lemma usedPaint (ht : Turns S H) (p q : ℕ) (d : Bool)
    (e : B) (hu : mark S e) (x : Y) (hx : e ∈ stars rot x) (hd : H x e = d) :
    paint p q x = if H e.2 e = d then col p q (num e) else col p q (num e+1) := by
  rw [← leftPaint,← rightPaint,code]
  rcases (each _ _).mp hx with h|h <;> subst x
  · rw [if_pos hd]
  rw [if_neg (fun he => (diff_bit ht e).mp hu (he.trans hd.symm))]

lemma truth {u v d i j k l : Bool}
    (h : (if u = d then i else j) ≠ (if v = d then k else l))
    (hh : i ≠ j → k ≠ l → i ≠ k) :
    ((i != j) || (k != l) || (i != k)) = true ∧
    (if i != j then
      if k != l then (u = true ↔ v = true)
      else posBit (if i != k then d else !d) (u = true)
    else if k != l then posBit (if i != k then d else !d) (v = true)
    else True) := by
  unfold posBit
  revert h hh
  cases i <;> cases j <;> cases k <;> cases l <;> cases d <;> cases u <;> cases v <;> decide

lemma lit (ht : Turns S H) (p q : ℕ) (hp : p < q) (hq : q < 15) (d : Bool)
    (e f : B) (hz : (num e,num f) ∈ wires)
    (h : (e,f) ∈ S ∨ (f,e) ∈ S)
    (x y : Y) (hx : e ∈ stars rot x) (hy : f ∈ stars rot y)
    (hu : H x e = d) (hv : H y f = d) (he : paint p q x ≠ paint p q y) :
    AnyP (turn (info S H) p q d) (wires.filter (moves p q)) := by
  have h1 : mark S e ∧ mark S f := by
    rcases h with h|h
    · exact ⟨⟨_,h,.inl rfl⟩,⟨_,h,.inr rfl⟩⟩
    exact ⟨⟨_,h,.inr rfl⟩,⟨_,h,.inl rfl⟩⟩
  rw [usedPaint ht p q d _ h1.1 x hx hu,usedPaint ht p q d _ h1.2 y hy hv] at he
  have diff : num e % 15 ≠ num f % 15 :=
    (by decide : ∀ z ∈ wires, z.1%15 ≠ z.2%15) _ hz
  have hh (hn : col p q (num e) ≠ col p q (num e+1))
      (hm : col p q (num f) ≠ col p q (num f+1)) :
      col p q (num e) ≠ col p q (num f) := by
    have h2 := boundary (i := num e) hp hq (by simpa [edge] using hn)
    have h3 := boundary (i := num f) hp hq (by simpa [edge] using hm)
    intro hco
    have uu := Bool.eq_iff_iff.mp hco
    simp only [col,decide_eq_true_eq] at uu
    omega
  obtain ⟨move,yes⟩ := truth he hh
  refine witness (List.mem_filter.mpr ⟨hz,move⟩) ?_
  have hX := x_member S H h
  have eq (g : B) : (info S H).l (num g) ↔ H g.2 g = true := by
    change H (slot (num g)).2 (slot (num g)) = true ↔ _
    rw [code]
  simp only [turn,edge,hX,true_and,eq]
  exact yes

lemma connected (ht : Turns S H) (hs : valid (S := S))
    (p q : ℕ) (hp : p < q) (hq : q < 15) (d : Bool) : reaches (info S H) p q d := by
  intro s1 s2 s3 s4
  by_contra hn
  let Z (x : Y) : ZMod 2 := if paint p q x then 1 else 0
  have hz := ht.conn d Z (by
    intro e ha x y hx hy hd
    have he : paint p q x = paint p q y := by
      by_contra h
      exact straight_hit ht p q hp hq d e ha x y hx hy hd h s1 s2 s3 s4
    simp only [Z,he]) (by
    rintro ⟨e,f⟩ hi x y hx hy hu hv
    have he : paint p q x = paint p q y := by
      by_contra h
      apply hn
      rcases code_set (hs _ hi) with h1|h1
      · exact lit ht p q hp hq d e f h1 (.inl hi) x y hx hy hu hv h
      exact lit ht p q hp hq d f e h1 (.inr hi) y x hy hx hv hu (Ne.symm h)
    simp only [Z,he]) 0 (sid q)
  simp [Z,paint,col,sid,Nat.mod_eq_of_lt hq,hp] at hz

end OP3440.Spokes

namespace OP3440.Spokes
open Finset SimpleGraph Cord Net Flag Shade

lemma span15 : spans rot wireGraph := by
  have e0 : wireGraph.Reachable (slot 0) (slot 0) := SimpleGraph.Reachable.refl _
  have e10 := (hop 10 0 (by decide)).trans e0
  have e12 := (hop 12 10 (by decide)).trans e10
  have e7 := (hop 7 10 (by decide)).trans e10
  have e13 := (hop 13 10 (by decide)).trans e10
  have e22 := (hop 22 10 (by decide)).trans e10
  have e15 := (hop 15 10 (by decide)).trans e10
  have e27 := (hop 27 10 (by decide)).trans e10
  have e5 := (hop 5 7 (by decide)).trans e7
  have e9 := (hop 9 7 (by decide)).trans e7
  have e11 := (hop 11 7 (by decide)).trans e7
  have e1 := (hop 1 7 (by decide)).trans e7
  have e16 := (hop 16 7 (by decide)).trans e7
  have e19 := (hop 19 7 (by decide)).trans e7
  have e20 := (hop 20 7 (by decide)).trans e7
  have e24 := (hop 24 7 (by decide)).trans e7
  have e26 := (hop 26 7 (by decide)).trans e7
  have e2 := (hop 2 13 (by decide)).trans e13
  have e17 := (hop 17 13 (by decide)).trans e13
  have e3 := (hop 3 1 (by decide)).trans e1
  have e6 := (hop 6 1 (by decide)).trans e1
  have e14 := (hop 14 1 (by decide)).trans e1
  have e25 := (hop 25 1 (by decide)).trans e1
  have e28 := (hop 28 1 (by decide)).trans e1
  have e18 := (hop 18 1 (by decide)).trans e1
  have e21 := (hop 21 1 (by decide)).trans e1
  have e29 := (hop 29 1 (by decide)).trans e1
  have e4 := (hop 4 25 (by decide)).trans e25
  have e8 := (hop 8 4 (by decide)).trans e4
  have e23 := (hop 23 4 (by decide)).trans e4
  have all (i : Fin 30) : wireGraph.Reachable (slot i.val) (slot 0) := by
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
    · exact e8
    · exact e9
    · exact e10
    · exact e11
    · exact e12
    · exact e13
    · exact e14
    · exact e15
    · exact e16
    · exact e17
    · exact e18
    · exact e19
    · exact e20
    · exact e21
    · exact e22
    · exact e23
    · exact e24
    · exact e25
    · exact e26
    · exact e27
    · exact e28
    · exact e29
  intro e f _ _
  have h1 := all ⟨num e,lo e⟩
  have h2 := all ⟨num f,lo f⟩
  change wireGraph.Reachable (slot (num e)) _ at h1
  change wireGraph.Reachable (slot (num f)) _ at h2
  rw [code] at h1 h2
  exact h1.trans h2.symm

lemma valid15 {S : Sel} {H : Y → B → Bool} (hn : S.Nonempty)
    (hs : valid (S := S)) (hm : matching S) (ht : Turns S H) : Good (info S H) := by
  refine ⟨?_,pair_one hm,touched,?_,local15 ht,connected ht hs⟩
  · obtain ⟨⟨a,b⟩,hab⟩ := hn
    rcases code_set (hs _ hab) with h|h
    · exact witness h (x_member S H (.inl hab))
    exact witness h (x_member S H (.inr hab))
  intro i hi hu
  change mark S (slot i) at hu
  obtain ⟨⟨a,b⟩,hab,h⟩ := hu
  have he : i = num a ∨ i = num b := by
    change slot i = a ∨ slot i = b at h
    rcases h with rfl|rfl <;> simp [decode i hi]
  rcases code_set (hs _ hab) with h|h
  · refine witness (List.mem_filter.mpr ⟨h,?_⟩) (x_member S H (.inl hab))
    simp only [Bool.or_eq_true,beq_iff_eq]
    exact he.imp Eq.symm Eq.symm
  refine witness (List.mem_filter.mpr ⟨h,?_⟩) (x_member S H (.inr hab))
  simp only [Bool.or_eq_true,beq_iff_eq]
  exact he.symm.imp Eq.symm Eq.symm

end OP3440.Spokes

set_option maxHeartbeats 20000000
set_option maxRecDepth 6000
namespace OP3440.Spokes
lemma obtainBit {p : Prop} (h : ¬p → False) : p := Classical.byContradiction h
lemma rtwin (v : Val) (i : ℕ) (a : loc v i) : ¬ v.t i → ¬ v.t (i+15) → v.g i → False := by
  simp only [loc] at a
  grind

lemma rdeg0001 (v : Val) (i : ℕ) (a : loc v i) : ¬ v.t i → ¬ v.t (i+15) → ¬ v.g i → v.g ((i+1)%15) → False := by
  simp only [loc] at a
  grind

lemma rdeg0100 (v : Val) (i : ℕ) (a : loc v i) : ¬ v.t i → v.t (i+15) → ¬ v.g i → ¬ v.g ((i+1)%15) → False := by
  simp only [loc] at a
  grind

lemma rdeg0111 (v : Val) (i : ℕ) (a : loc v i) : ¬ v.t i → v.t (i+15) → v.g i → v.g ((i+1)%15) → False := by
  simp only [loc] at a
  grind

lemma rdeg1000 (v : Val) (i : ℕ) (a : loc v i) : v.t i → ¬ v.t (i+15) → ¬ v.g i → ¬ v.g ((i+1)%15) → False := by
  simp only [loc] at a
  grind

lemma rdeg1011 (v : Val) (i : ℕ) (a : loc v i) : v.t i → ¬ v.t (i+15) → v.g i → v.g ((i+1)%15) → False := by
  simp only [loc] at a
  grind

lemma rneighbor00 (v : Val) (i : ℕ) (a : loc v i) : v.g ((i+1)%15) → ¬ v.l i → ¬ v.t i → ¬ v.l ((i+1)%15) → False := by
  simp only [loc] at a
  grind

lemma req00 (v : Val) (i : ℕ) (a : loc v i) : ¬ v.l i → ¬ v.l (i+15) → ¬ v.g i → False := by
  simp only [loc] at a
  grind

lemma rneighbor01 (v : Val) (i : ℕ) (a : loc v i) : v.g ((i+1)%15) → ¬ v.l i → v.t i → v.l ((i+1)%15) → False := by
  simp only [loc] at a
  grind

lemma rneighbor10 (v : Val) (i : ℕ) (a : loc v i) : v.g ((i+1)%15) → v.l i → ¬ v.t i → v.l ((i+1)%15) → False := by
  simp only [loc] at a
  grind

lemma rneighbor11 (v : Val) (i : ℕ) (a : loc v i) : v.g ((i+1)%15) → v.l i → v.t i → ¬ v.l ((i+1)%15) → False := by
  simp only [loc] at a
  grind

lemma req11 (v : Val) (i : ℕ) (a : loc v i) : v.l i → v.l (i+15) → ¬ v.g i → False := by
  simp only [loc] at a
  grind

lemma rdeg1110 (v : Val) (i : ℕ) (a : loc v i) : v.t i → v.t (i+15) → v.g i → ¬ v.g ((i+1)%15) → False := by
  simp only [loc] at a
  grind

lemma req01 (v : Val) (i : ℕ) (a : loc v i) : ¬ v.l i → v.l (i+15) → v.g i → False := by
  simp only [loc] at a
  grind

lemma req10 (v : Val) (i : ℕ) (a : loc v i) : v.l i → ¬ v.l (i+15) → v.g i → False := by
  simp only [loc] at a
  grind

lemma rdeg1101 (v : Val) (i : ℕ) (a : loc v i) : v.t i → v.t (i+15) → ¬ v.g i → v.g ((i+1)%15) → False := by
  simp only [loc] at a
  grind

lemma impossible (v : Val) (h : Good v) : False := by
  have c0 : ¬ v.x 0 10 → ¬ v.x 2 13 → ¬ v.x 3 1 → ¬ v.x 5 7 → ¬ v.x 6 1 → ¬ v.x 8 4 → ¬ v.x 9 7 → ¬ v.x 11 7 → ¬ v.x 12 10 → ¬ v.x 14 1 → ¬ v.x 1 7 → ¬ v.x 1 25 → ¬ v.x 1 28 → ¬ v.x 4 25 → ¬ v.x 7 10 → ¬ v.x 7 16 → ¬ v.x 7 19 → ¬ v.x 10 13 → ¬ v.x 10 22 → ¬ v.x 15 10 → ¬ v.x 17 13 → ¬ v.x 18 1 → ¬ v.x 20 7 → ¬ v.x 21 1 → ¬ v.x 23 4 → ¬ v.x 24 7 → ¬ v.x 26 7 → ¬ v.x 27 10 → ¬ v.x 29 1 → False := h.hit
  have c1 : v.x 0 10 → v.x 12 10 → False := h.one 0 10 12 10 (by decide) rfl
  have c2 : v.x 0 10 → v.x 7 10 → False := h.one 0 10 7 10 (by decide) rfl
  have c3 : v.x 0 10 → v.x 10 13 → False := h.one 0 10 10 13 (by decide) rfl
  have c4 : v.x 0 10 → v.x 10 22 → False := h.one 0 10 10 22 (by decide) rfl
  have c5 : v.x 0 10 → v.x 15 10 → False := h.one 0 10 15 10 (by decide) rfl
  have c6 : v.x 0 10 → v.x 27 10 → False := h.one 0 10 27 10 (by decide) rfl
  have c7 : v.x 2 13 → v.x 10 13 → False := h.one 2 13 10 13 (by decide) rfl
  have c8 : v.x 2 13 → v.x 17 13 → False := h.one 2 13 17 13 (by decide) rfl
  have c9 : v.x 3 1 → v.x 6 1 → False := h.one 3 1 6 1 (by decide) rfl
  have c10 : v.x 3 1 → v.x 14 1 → False := h.one 3 1 14 1 (by decide) rfl
  have c11 : v.x 3 1 → v.x 1 7 → False := h.one 3 1 1 7 (by decide) rfl
  have c12 : v.x 3 1 → v.x 1 25 → False := h.one 3 1 1 25 (by decide) rfl
  have c13 : v.x 3 1 → v.x 1 28 → False := h.one 3 1 1 28 (by decide) rfl
  have c14 : v.x 3 1 → v.x 18 1 → False := h.one 3 1 18 1 (by decide) rfl
  have c15 : v.x 3 1 → v.x 21 1 → False := h.one 3 1 21 1 (by decide) rfl
  have c16 : v.x 3 1 → v.x 29 1 → False := h.one 3 1 29 1 (by decide) rfl
  have c17 : v.x 5 7 → v.x 9 7 → False := h.one 5 7 9 7 (by decide) rfl
  have c18 : v.x 5 7 → v.x 11 7 → False := h.one 5 7 11 7 (by decide) rfl
  have c19 : v.x 5 7 → v.x 1 7 → False := h.one 5 7 1 7 (by decide) rfl
  have c21 : v.x 5 7 → v.x 7 16 → False := h.one 5 7 7 16 (by decide) rfl
  have c22 : v.x 5 7 → v.x 7 19 → False := h.one 5 7 7 19 (by decide) rfl
  have c24 : v.x 5 7 → v.x 24 7 → False := h.one 5 7 24 7 (by decide) rfl
  have c25 : v.x 5 7 → v.x 26 7 → False := h.one 5 7 26 7 (by decide) rfl
  have c26 : v.x 6 1 → v.x 14 1 → False := h.one 6 1 14 1 (by decide) rfl
  have c27 : v.x 6 1 → v.x 1 7 → False := h.one 6 1 1 7 (by decide) rfl
  have c28 : v.x 6 1 → v.x 1 25 → False := h.one 6 1 1 25 (by decide) rfl
  have c29 : v.x 6 1 → v.x 1 28 → False := h.one 6 1 1 28 (by decide) rfl
  have c30 : v.x 6 1 → v.x 18 1 → False := h.one 6 1 18 1 (by decide) rfl
  have c31 : v.x 6 1 → v.x 21 1 → False := h.one 6 1 21 1 (by decide) rfl
  have c32 : v.x 6 1 → v.x 29 1 → False := h.one 6 1 29 1 (by decide) rfl
  have c33 : v.x 8 4 → v.x 4 25 → False := h.one 8 4 4 25 (by decide) rfl
  have c34 : v.x 8 4 → v.x 23 4 → False := h.one 8 4 23 4 (by decide) rfl
  have c35 : v.x 9 7 → v.x 11 7 → False := h.one 9 7 11 7 (by decide) rfl
  have c36 : v.x 9 7 → v.x 1 7 → False := h.one 9 7 1 7 (by decide) rfl
  have c38 : v.x 9 7 → v.x 7 16 → False := h.one 9 7 7 16 (by decide) rfl
  have c39 : v.x 9 7 → v.x 7 19 → False := h.one 9 7 7 19 (by decide) rfl
  have c40 : v.x 9 7 → v.x 20 7 → False := h.one 9 7 20 7 (by decide) rfl
  have c41 : v.x 9 7 → v.x 24 7 → False := h.one 9 7 24 7 (by decide) rfl
  have c42 : v.x 9 7 → v.x 26 7 → False := h.one 9 7 26 7 (by decide) rfl
  have c43 : v.x 11 7 → v.x 1 7 → False := h.one 11 7 1 7 (by decide) rfl
  have c44 : v.x 11 7 → v.x 7 10 → False := h.one 11 7 7 10 (by decide) rfl
  have c45 : v.x 11 7 → v.x 7 16 → False := h.one 11 7 7 16 (by decide) rfl
  have c46 : v.x 11 7 → v.x 7 19 → False := h.one 11 7 7 19 (by decide) rfl
  have c47 : v.x 11 7 → v.x 20 7 → False := h.one 11 7 20 7 (by decide) rfl
  have c48 : v.x 11 7 → v.x 24 7 → False := h.one 11 7 24 7 (by decide) rfl
  have c49 : v.x 11 7 → v.x 26 7 → False := h.one 11 7 26 7 (by decide) rfl
  have c50 : v.x 12 10 → v.x 7 10 → False := h.one 12 10 7 10 (by decide) rfl
  have c51 : v.x 12 10 → v.x 10 13 → False := h.one 12 10 10 13 (by decide) rfl
  have c52 : v.x 12 10 → v.x 10 22 → False := h.one 12 10 10 22 (by decide) rfl
  have c53 : v.x 12 10 → v.x 15 10 → False := h.one 12 10 15 10 (by decide) rfl
  have c54 : v.x 12 10 → v.x 27 10 → False := h.one 12 10 27 10 (by decide) rfl
  have c55 : v.x 14 1 → v.x 1 7 → False := h.one 14 1 1 7 (by decide) rfl
  have c56 : v.x 14 1 → v.x 1 25 → False := h.one 14 1 1 25 (by decide) rfl
  have c57 : v.x 14 1 → v.x 1 28 → False := h.one 14 1 1 28 (by decide) rfl
  have c58 : v.x 14 1 → v.x 18 1 → False := h.one 14 1 18 1 (by decide) rfl
  have c59 : v.x 14 1 → v.x 21 1 → False := h.one 14 1 21 1 (by decide) rfl
  have c60 : v.x 14 1 → v.x 29 1 → False := h.one 14 1 29 1 (by decide) rfl
  have c61 : v.x 1 7 → v.x 1 25 → False := h.one 1 7 1 25 (by decide) rfl
  have c62 : v.x 1 7 → v.x 1 28 → False := h.one 1 7 1 28 (by decide) rfl
  have c64 : v.x 1 7 → v.x 7 16 → False := h.one 1 7 7 16 (by decide) rfl
  have c65 : v.x 1 7 → v.x 7 19 → False := h.one 1 7 7 19 (by decide) rfl
  have c66 : v.x 1 7 → v.x 18 1 → False := h.one 1 7 18 1 (by decide) rfl
  have c67 : v.x 1 7 → v.x 20 7 → False := h.one 1 7 20 7 (by decide) rfl
  have c68 : v.x 1 7 → v.x 21 1 → False := h.one 1 7 21 1 (by decide) rfl
  have c69 : v.x 1 7 → v.x 24 7 → False := h.one 1 7 24 7 (by decide) rfl
  have c70 : v.x 1 7 → v.x 26 7 → False := h.one 1 7 26 7 (by decide) rfl
  have c71 : v.x 1 7 → v.x 29 1 → False := h.one 1 7 29 1 (by decide) rfl
  have c72 : v.x 1 25 → v.x 1 28 → False := h.one 1 25 1 28 (by decide) rfl
  have c73 : v.x 1 25 → v.x 4 25 → False := h.one 1 25 4 25 (by decide) rfl
  have c74 : v.x 1 25 → v.x 18 1 → False := h.one 1 25 18 1 (by decide) rfl
  have c75 : v.x 1 25 → v.x 21 1 → False := h.one 1 25 21 1 (by decide) rfl
  have c76 : v.x 1 25 → v.x 29 1 → False := h.one 1 25 29 1 (by decide) rfl
  have c77 : v.x 1 28 → v.x 18 1 → False := h.one 1 28 18 1 (by decide) rfl
  have c78 : v.x 1 28 → v.x 21 1 → False := h.one 1 28 21 1 (by decide) rfl
  have c79 : v.x 1 28 → v.x 29 1 → False := h.one 1 28 29 1 (by decide) rfl
  have c80 : v.x 4 25 → v.x 23 4 → False := h.one 4 25 23 4 (by decide) rfl
  have c83 : v.x 7 10 → v.x 10 13 → False := h.one 7 10 10 13 (by decide) rfl
  have c84 : v.x 7 10 → v.x 10 22 → False := h.one 7 10 10 22 (by decide) rfl
  have c85 : v.x 7 10 → v.x 15 10 → False := h.one 7 10 15 10 (by decide) rfl
  have c88 : v.x 7 10 → v.x 26 7 → False := h.one 7 10 26 7 (by decide) rfl
  have c89 : v.x 7 10 → v.x 27 10 → False := h.one 7 10 27 10 (by decide) rfl
  have c90 : v.x 7 16 → v.x 7 19 → False := h.one 7 16 7 19 (by decide) rfl
  have c91 : v.x 7 16 → v.x 20 7 → False := h.one 7 16 20 7 (by decide) rfl
  have c92 : v.x 7 16 → v.x 24 7 → False := h.one 7 16 24 7 (by decide) rfl
  have c93 : v.x 7 16 → v.x 26 7 → False := h.one 7 16 26 7 (by decide) rfl
  have c94 : v.x 7 19 → v.x 20 7 → False := h.one 7 19 20 7 (by decide) rfl
  have c95 : v.x 7 19 → v.x 24 7 → False := h.one 7 19 24 7 (by decide) rfl
  have c96 : v.x 7 19 → v.x 26 7 → False := h.one 7 19 26 7 (by decide) rfl
  have c97 : v.x 10 13 → v.x 10 22 → False := h.one 10 13 10 22 (by decide) rfl
  have c98 : v.x 10 13 → v.x 15 10 → False := h.one 10 13 15 10 (by decide) rfl
  have c99 : v.x 10 13 → v.x 17 13 → False := h.one 10 13 17 13 (by decide) rfl
  have c100 : v.x 10 13 → v.x 27 10 → False := h.one 10 13 27 10 (by decide) rfl
  have c101 : v.x 10 22 → v.x 15 10 → False := h.one 10 22 15 10 (by decide) rfl
  have c102 : v.x 10 22 → v.x 27 10 → False := h.one 10 22 27 10 (by decide) rfl
  have c103 : v.x 15 10 → v.x 27 10 → False := h.one 15 10 27 10 (by decide) rfl
  have c104 : v.x 18 1 → v.x 21 1 → False := h.one 18 1 21 1 (by decide) rfl
  have c105 : v.x 18 1 → v.x 29 1 → False := h.one 18 1 29 1 (by decide) rfl
  have c106 : v.x 20 7 → v.x 24 7 → False := h.one 20 7 24 7 (by decide) rfl
  have c107 : v.x 20 7 → v.x 26 7 → False := h.one 20 7 26 7 (by decide) rfl
  have c108 : v.x 21 1 → v.x 29 1 → False := h.one 21 1 29 1 (by decide) rfl
  have c109 : v.x 24 7 → v.x 26 7 → False := h.one 24 7 26 7 (by decide) rfl
  have c110 : v.t 0 → ¬ v.x 0 10 → False := h.onTrack 0 (by decide)
  have c111 : v.x 0 10 → ¬ v.t 0 → False := fun a b => b (h.ends 0 10 a).1
  have c113 : v.x 3 1 → ¬ v.t 1 → False := fun a b => b (h.ends 3 1 a).2
  have c114 : v.x 6 1 → ¬ v.t 1 → False := fun a b => b (h.ends 6 1 a).2
  have c115 : v.x 14 1 → ¬ v.t 1 → False := fun a b => b (h.ends 14 1 a).2
  have c116 : v.x 1 7 → ¬ v.t 1 → False := fun a b => b (h.ends 1 7 a).1
  have c117 : v.x 1 25 → ¬ v.t 1 → False := fun a b => b (h.ends 1 25 a).1
  have c118 : v.x 1 28 → ¬ v.t 1 → False := fun a b => b (h.ends 1 28 a).1
  have c119 : v.x 18 1 → ¬ v.t 1 → False := fun a b => b (h.ends 18 1 a).2
  have c120 : v.x 21 1 → ¬ v.t 1 → False := fun a b => b (h.ends 21 1 a).2
  have c121 : v.x 29 1 → ¬ v.t 1 → False := fun a b => b (h.ends 29 1 a).2
  have c122 : v.t 2 → ¬ v.x 2 13 → False := h.onTrack 2 (by decide)
  have c123 : v.x 2 13 → ¬ v.t 2 → False := fun a b => b (h.ends 2 13 a).1
  have c124 : v.t 3 → ¬ v.x 3 1 → False := h.onTrack 3 (by decide)
  have c126 : v.t 4 → ¬ v.x 8 4 → ¬ v.x 4 25 → ¬ v.x 23 4 → False := h.onTrack 4 (by decide)
  have c127 : v.x 8 4 → ¬ v.t 4 → False := fun a b => b (h.ends 8 4 a).2
  have c128 : v.x 4 25 → ¬ v.t 4 → False := fun a b => b (h.ends 4 25 a).1
  have c129 : v.x 23 4 → ¬ v.t 4 → False := fun a b => b (h.ends 23 4 a).2
  have c130 : v.t 5 → ¬ v.x 5 7 → False := h.onTrack 5 (by decide)
  have c132 : v.t 6 → ¬ v.x 6 1 → False := h.onTrack 6 (by decide)
  have c133 : v.x 6 1 → ¬ v.t 6 → False := fun a b => b (h.ends 6 1 a).1
  have c135 : v.x 5 7 → ¬ v.t 7 → False := fun a b => b (h.ends 5 7 a).2
  have c136 : v.x 9 7 → ¬ v.t 7 → False := fun a b => b (h.ends 9 7 a).2
  have c137 : v.x 11 7 → ¬ v.t 7 → False := fun a b => b (h.ends 11 7 a).2
  have c138 : v.x 1 7 → ¬ v.t 7 → False := fun a b => b (h.ends 1 7 a).2
  have c139 : v.x 7 10 → ¬ v.t 7 → False := fun a b => b (h.ends 7 10 a).1
  have c140 : v.x 7 16 → ¬ v.t 7 → False := fun a b => b (h.ends 7 16 a).1
  have c141 : v.x 7 19 → ¬ v.t 7 → False := fun a b => b (h.ends 7 19 a).1
  have c142 : v.x 20 7 → ¬ v.t 7 → False := fun a b => b (h.ends 20 7 a).2
  have c143 : v.x 24 7 → ¬ v.t 7 → False := fun a b => b (h.ends 24 7 a).2
  have c144 : v.x 26 7 → ¬ v.t 7 → False := fun a b => b (h.ends 26 7 a).2
  have c145 : v.t 8 → ¬ v.x 8 4 → False := h.onTrack 8 (by decide)
  have c146 : v.x 8 4 → ¬ v.t 8 → False := fun a b => b (h.ends 8 4 a).1
  have c147 : v.t 9 → ¬ v.x 9 7 → False := h.onTrack 9 (by decide)
  have c148 : v.x 9 7 → ¬ v.t 9 → False := fun a b => b (h.ends 9 7 a).1
  have c150 : v.x 0 10 → ¬ v.t 10 → False := fun a b => b (h.ends 0 10 a).2
  have c151 : v.x 12 10 → ¬ v.t 10 → False := fun a b => b (h.ends 12 10 a).2
  have c152 : v.x 7 10 → ¬ v.t 10 → False := fun a b => b (h.ends 7 10 a).2
  have c153 : v.x 10 13 → ¬ v.t 10 → False := fun a b => b (h.ends 10 13 a).1
  have c154 : v.x 10 22 → ¬ v.t 10 → False := fun a b => b (h.ends 10 22 a).1
  have c155 : v.x 15 10 → ¬ v.t 10 → False := fun a b => b (h.ends 15 10 a).2
  have c156 : v.x 27 10 → ¬ v.t 10 → False := fun a b => b (h.ends 27 10 a).2
  have c157 : v.t 11 → ¬ v.x 11 7 → False := h.onTrack 11 (by decide)
  have c158 : v.x 11 7 → ¬ v.t 11 → False := fun a b => b (h.ends 11 7 a).1
  have c159 : v.t 12 → ¬ v.x 12 10 → False := h.onTrack 12 (by decide)
  have c160 : v.x 12 10 → ¬ v.t 12 → False := fun a b => b (h.ends 12 10 a).1
  have c161 : v.t 13 → ¬ v.x 2 13 → ¬ v.x 10 13 → ¬ v.x 17 13 → False := h.onTrack 13 (by decide)
  have c162 : v.x 2 13 → ¬ v.t 13 → False := fun a b => b (h.ends 2 13 a).2
  have c163 : v.x 10 13 → ¬ v.t 13 → False := fun a b => b (h.ends 10 13 a).2
  have c164 : v.x 17 13 → ¬ v.t 13 → False := fun a b => b (h.ends 17 13 a).2
  have c165 : v.t 14 → ¬ v.x 14 1 → False := h.onTrack 14 (by decide)
  have c166 : v.x 14 1 → ¬ v.t 14 → False := fun a b => b (h.ends 14 1 a).1
  have c167 : v.t 15 → ¬ v.x 15 10 → False := h.onTrack 15 (by decide)
  have c168 : v.x 15 10 → ¬ v.t 15 → False := fun a b => b (h.ends 15 10 a).1
  have c169 : v.t 16 → ¬ v.x 7 16 → False := h.onTrack 16 (by decide)
  have c170 : v.x 7 16 → ¬ v.t 16 → False := fun a b => b (h.ends 7 16 a).2
  have c171 : v.t 17 → ¬ v.x 17 13 → False := h.onTrack 17 (by decide)
  have c172 : v.x 17 13 → ¬ v.t 17 → False := fun a b => b (h.ends 17 13 a).1
  have c173 : v.t 18 → ¬ v.x 18 1 → False := h.onTrack 18 (by decide)
  have c174 : v.x 18 1 → ¬ v.t 18 → False := fun a b => b (h.ends 18 1 a).1
  have c175 : v.t 19 → ¬ v.x 7 19 → False := h.onTrack 19 (by decide)
  have c176 : v.x 7 19 → ¬ v.t 19 → False := fun a b => b (h.ends 7 19 a).2
  have c177 : v.t 20 → ¬ v.x 20 7 → False := h.onTrack 20 (by decide)
  have c178 : v.x 20 7 → ¬ v.t 20 → False := fun a b => b (h.ends 20 7 a).1
  have c179 : v.t 21 → ¬ v.x 21 1 → False := h.onTrack 21 (by decide)
  have c180 : v.x 21 1 → ¬ v.t 21 → False := fun a b => b (h.ends 21 1 a).1
  have c181 : v.t 22 → ¬ v.x 10 22 → False := h.onTrack 22 (by decide)
  have c182 : v.x 10 22 → ¬ v.t 22 → False := fun a b => b (h.ends 10 22 a).2
  have c183 : v.t 23 → ¬ v.x 23 4 → False := h.onTrack 23 (by decide)
  have c184 : v.x 23 4 → ¬ v.t 23 → False := fun a b => b (h.ends 23 4 a).1
  have c185 : v.t 24 → ¬ v.x 24 7 → False := h.onTrack 24 (by decide)
  have c186 : v.x 24 7 → ¬ v.t 24 → False := fun a b => b (h.ends 24 7 a).1
  have c187 : v.t 25 → ¬ v.x 1 25 → ¬ v.x 4 25 → False := h.onTrack 25 (by decide)
  have c188 : v.x 1 25 → ¬ v.t 25 → False := fun a b => b (h.ends 1 25 a).2
  have c189 : v.x 4 25 → ¬ v.t 25 → False := fun a b => b (h.ends 4 25 a).2
  have c190 : v.t 26 → ¬ v.x 26 7 → False := h.onTrack 26 (by decide)
  have c191 : v.x 26 7 → ¬ v.t 26 → False := fun a b => b (h.ends 26 7 a).1
  have c192 : v.t 27 → ¬ v.x 27 10 → False := h.onTrack 27 (by decide)
  have c193 : v.x 27 10 → ¬ v.t 27 → False := fun a b => b (h.ends 27 10 a).1
  have c194 : v.t 28 → ¬ v.x 1 28 → False := h.onTrack 28 (by decide)
  have c195 : v.x 1 28 → ¬ v.t 28 → False := fun a b => b (h.ends 1 28 a).2
  have c196 : v.t 29 → ¬ v.x 29 1 → False := h.onTrack 29 (by decide)
  have c197 : v.x 29 1 → ¬ v.t 29 → False := fun a b => b (h.ends 29 1 a).1
  have c198 : ¬ v.t 0 → ¬ v.t 15 → v.g 0 → False := rtwin v 0 (h.here 0 (by decide))
  have c199 : ¬ v.t 0 → ¬ v.t 15 → ¬ v.g 0 → v.g 1 → False := rdeg0001 v 0 (h.here 0 (by decide))
  have c201 : ¬ v.t 0 → v.t 15 → ¬ v.g 0 → ¬ v.g 1 → False := rdeg0100 v 0 (h.here 0 (by decide))
  have c202 : ¬ v.t 0 → v.t 15 → v.g 0 → v.g 1 → False := rdeg0111 v 0 (h.here 0 (by decide))
  have c203 : v.t 0 → ¬ v.t 15 → ¬ v.g 0 → ¬ v.g 1 → False := rdeg1000 v 0 (h.here 0 (by decide))
  have c204 : v.t 0 → ¬ v.t 15 → v.g 0 → v.g 1 → False := rdeg1011 v 0 (h.here 0 (by decide))
  have c207 : v.g 1 → ¬ v.l 0 → ¬ v.t 0 → ¬ v.l 1 → False := rneighbor00 v 0 (h.here 0 (by decide))
  have c208 : ¬ v.l 0 → ¬ v.l 15 → ¬ v.g 0 → False := req00 v 0 (h.here 0 (by decide))
  have c209 : v.g 1 → ¬ v.l 0 → v.t 0 → v.l 1 → False := rneighbor01 v 0 (h.here 0 (by decide))
  have c211 : v.g 1 → v.l 0 → ¬ v.t 0 → v.l 1 → False := rneighbor10 v 0 (h.here 0 (by decide))
  have c213 : v.g 1 → v.l 0 → v.t 0 → ¬ v.l 1 → False := rneighbor11 v 0 (h.here 0 (by decide))
  have c214 : v.l 0 → v.l 15 → ¬ v.g 0 → False := req11 v 0 (h.here 0 (by decide))
  have c216 : ¬ v.t 1 → ¬ v.t 16 → ¬ v.g 1 → v.g 2 → False := rdeg0001 v 1 (h.here 1 (by decide))
  have c218 : ¬ v.t 1 → v.t 16 → ¬ v.g 1 → ¬ v.g 2 → False := rdeg0100 v 1 (h.here 1 (by decide))
  have c220 : v.t 1 → ¬ v.t 16 → ¬ v.g 1 → ¬ v.g 2 → False := rdeg1000 v 1 (h.here 1 (by decide))
  have c221 : v.t 1 → ¬ v.t 16 → v.g 1 → v.g 2 → False := rdeg1011 v 1 (h.here 1 (by decide))
  have c223 : v.t 1 → v.t 16 → v.g 1 → ¬ v.g 2 → False := rdeg1110 v 1 (h.here 1 (by decide))
  have c225 : ¬ v.l 1 → ¬ v.l 16 → ¬ v.g 1 → False := req00 v 1 (h.here 1 (by decide))
  have c226 : v.g 2 → ¬ v.l 1 → v.t 1 → v.l 2 → False := rneighbor01 v 1 (h.here 1 (by decide))
  have c227 : ¬ v.l 1 → v.l 16 → v.g 1 → False := req01 v 1 (h.here 1 (by decide))
  have c229 : v.l 1 → ¬ v.l 16 → v.g 1 → False := req10 v 1 (h.here 1 (by decide))
  have c230 : v.g 2 → v.l 1 → v.t 1 → ¬ v.l 2 → False := rneighbor11 v 1 (h.here 1 (by decide))
  have c231 : v.l 1 → v.l 16 → ¬ v.g 1 → False := req11 v 1 (h.here 1 (by decide))
  have c232 : ¬ v.t 2 → ¬ v.t 17 → v.g 2 → False := rtwin v 2 (h.here 2 (by decide))
  have c233 : ¬ v.t 2 → ¬ v.t 17 → ¬ v.g 2 → v.g 3 → False := rdeg0001 v 2 (h.here 2 (by decide))
  have c235 : ¬ v.t 2 → v.t 17 → ¬ v.g 2 → ¬ v.g 3 → False := rdeg0100 v 2 (h.here 2 (by decide))
  have c237 : v.t 2 → ¬ v.t 17 → ¬ v.g 2 → ¬ v.g 3 → False := rdeg1000 v 2 (h.here 2 (by decide))
  have c244 : ¬ v.l 2 → v.l 17 → v.g 2 → False := req01 v 2 (h.here 2 (by decide))
  have c246 : v.l 2 → ¬ v.l 17 → v.g 2 → False := req10 v 2 (h.here 2 (by decide))
  have c249 : ¬ v.t 3 → ¬ v.t 18 → v.g 3 → False := rtwin v 3 (h.here 3 (by decide))
  have c250 : ¬ v.t 3 → ¬ v.t 18 → ¬ v.g 3 → v.g 4 → False := rdeg0001 v 3 (h.here 3 (by decide))
  have c253 : ¬ v.t 3 → v.t 18 → v.g 3 → v.g 4 → False := rdeg0111 v 3 (h.here 3 (by decide))
  have c255 : v.t 3 → ¬ v.t 18 → v.g 3 → v.g 4 → False := rdeg1011 v 3 (h.here 3 (by decide))
  have c258 : v.g 4 → ¬ v.l 3 → ¬ v.t 3 → ¬ v.l 4 → False := rneighbor00 v 3 (h.here 3 (by decide))
  have c259 : ¬ v.l 3 → ¬ v.l 18 → ¬ v.g 3 → False := req00 v 3 (h.here 3 (by decide))
  have c260 : v.g 4 → ¬ v.l 3 → v.t 3 → v.l 4 → False := rneighbor01 v 3 (h.here 3 (by decide))
  have c262 : v.g 4 → v.l 3 → ¬ v.t 3 → v.l 4 → False := rneighbor10 v 3 (h.here 3 (by decide))
  have c264 : v.g 4 → v.l 3 → v.t 3 → ¬ v.l 4 → False := rneighbor11 v 3 (h.here 3 (by decide))
  have c265 : v.l 3 → v.l 18 → ¬ v.g 3 → False := req11 v 3 (h.here 3 (by decide))
  have c266 : ¬ v.t 4 → ¬ v.t 19 → v.g 4 → False := rtwin v 4 (h.here 4 (by decide))
  have c267 : ¬ v.t 4 → ¬ v.t 19 → ¬ v.g 4 → v.g 5 → False := rdeg0001 v 4 (h.here 4 (by decide))
  have c269 : ¬ v.t 4 → v.t 19 → ¬ v.g 4 → ¬ v.g 5 → False := rdeg0100 v 4 (h.here 4 (by decide))
  have c271 : v.t 4 → ¬ v.t 19 → ¬ v.g 4 → ¬ v.g 5 → False := rdeg1000 v 4 (h.here 4 (by decide))
  have c274 : v.t 4 → v.t 19 → v.g 4 → ¬ v.g 5 → False := rdeg1110 v 4 (h.here 4 (by decide))
  have c276 : ¬ v.l 4 → ¬ v.l 19 → ¬ v.g 4 → False := req00 v 4 (h.here 4 (by decide))
  have c278 : ¬ v.l 4 → v.l 19 → v.g 4 → False := req01 v 4 (h.here 4 (by decide))
  have c280 : v.l 4 → ¬ v.l 19 → v.g 4 → False := req10 v 4 (h.here 4 (by decide))
  have c282 : v.l 4 → v.l 19 → ¬ v.g 4 → False := req11 v 4 (h.here 4 (by decide))
  have c283 : ¬ v.t 5 → ¬ v.t 20 → v.g 5 → False := rtwin v 5 (h.here 5 (by decide))
  have c284 : ¬ v.t 5 → ¬ v.t 20 → ¬ v.g 5 → v.g 6 → False := rdeg0001 v 5 (h.here 5 (by decide))
  have c286 : ¬ v.t 5 → v.t 20 → ¬ v.g 5 → ¬ v.g 6 → False := rdeg0100 v 5 (h.here 5 (by decide))
  have c300 : ¬ v.t 6 → ¬ v.t 21 → v.g 6 → False := rtwin v 6 (h.here 6 (by decide))
  have c301 : ¬ v.t 6 → ¬ v.t 21 → ¬ v.g 6 → v.g 7 → False := rdeg0001 v 6 (h.here 6 (by decide))
  have c303 : ¬ v.t 6 → v.t 21 → ¬ v.g 6 → ¬ v.g 7 → False := rdeg0100 v 6 (h.here 6 (by decide))
  have c304 : ¬ v.t 6 → v.t 21 → v.g 6 → v.g 7 → False := rdeg0111 v 6 (h.here 6 (by decide))
  have c305 : v.t 6 → ¬ v.t 21 → ¬ v.g 6 → ¬ v.g 7 → False := rdeg1000 v 6 (h.here 6 (by decide))
  have c306 : v.t 6 → ¬ v.t 21 → v.g 6 → v.g 7 → False := rdeg1011 v 6 (h.here 6 (by decide))
  have c309 : v.g 7 → ¬ v.l 6 → ¬ v.t 6 → ¬ v.l 7 → False := rneighbor00 v 6 (h.here 6 (by decide))
  have c310 : ¬ v.l 6 → ¬ v.l 21 → ¬ v.g 6 → False := req00 v 6 (h.here 6 (by decide))
  have c311 : v.g 7 → ¬ v.l 6 → v.t 6 → v.l 7 → False := rneighbor01 v 6 (h.here 6 (by decide))
  have c313 : v.g 7 → v.l 6 → ¬ v.t 6 → v.l 7 → False := rneighbor10 v 6 (h.here 6 (by decide))
  have c315 : v.g 7 → v.l 6 → v.t 6 → ¬ v.l 7 → False := rneighbor11 v 6 (h.here 6 (by decide))
  have c316 : v.l 6 → v.l 21 → ¬ v.g 6 → False := req11 v 6 (h.here 6 (by decide))
  have c317 : ¬ v.t 7 → ¬ v.t 22 → v.g 7 → False := rtwin v 7 (h.here 7 (by decide))
  have c318 : ¬ v.t 7 → ¬ v.t 22 → ¬ v.g 7 → v.g 8 → False := rdeg0001 v 7 (h.here 7 (by decide))
  have c320 : ¬ v.t 7 → v.t 22 → ¬ v.g 7 → ¬ v.g 8 → False := rdeg0100 v 7 (h.here 7 (by decide))
  have c322 : v.t 7 → ¬ v.t 22 → ¬ v.g 7 → ¬ v.g 8 → False := rdeg1000 v 7 (h.here 7 (by decide))
  have c323 : v.t 7 → ¬ v.t 22 → v.g 7 → v.g 8 → False := rdeg1011 v 7 (h.here 7 (by decide))
  have c324 : v.t 7 → v.t 22 → ¬ v.g 7 → v.g 8 → False := rdeg1101 v 7 (h.here 7 (by decide))
  have c325 : v.t 7 → v.t 22 → v.g 7 → ¬ v.g 8 → False := rdeg1110 v 7 (h.here 7 (by decide))
  have c327 : ¬ v.l 7 → ¬ v.l 22 → ¬ v.g 7 → False := req00 v 7 (h.here 7 (by decide))
  have c328 : v.g 8 → ¬ v.l 7 → v.t 7 → v.l 8 → False := rneighbor01 v 7 (h.here 7 (by decide))
  have c329 : ¬ v.l 7 → v.l 22 → v.g 7 → False := req01 v 7 (h.here 7 (by decide))
  have c331 : v.l 7 → ¬ v.l 22 → v.g 7 → False := req10 v 7 (h.here 7 (by decide))
  have c332 : v.g 8 → v.l 7 → v.t 7 → ¬ v.l 8 → False := rneighbor11 v 7 (h.here 7 (by decide))
  have c333 : v.l 7 → v.l 22 → ¬ v.g 7 → False := req11 v 7 (h.here 7 (by decide))
  have c334 : ¬ v.t 8 → ¬ v.t 23 → v.g 8 → False := rtwin v 8 (h.here 8 (by decide))
  have c335 : ¬ v.t 8 → ¬ v.t 23 → ¬ v.g 8 → v.g 9 → False := rdeg0001 v 8 (h.here 8 (by decide))
  have c337 : ¬ v.t 8 → v.t 23 → ¬ v.g 8 → ¬ v.g 9 → False := rdeg0100 v 8 (h.here 8 (by decide))
  have c339 : v.t 8 → ¬ v.t 23 → ¬ v.g 8 → ¬ v.g 9 → False := rdeg1000 v 8 (h.here 8 (by decide))
  have c346 : ¬ v.l 8 → v.l 23 → v.g 8 → False := req01 v 8 (h.here 8 (by decide))
  have c348 : v.l 8 → ¬ v.l 23 → v.g 8 → False := req10 v 8 (h.here 8 (by decide))
  have c351 : ¬ v.t 9 → ¬ v.t 24 → v.g 9 → False := rtwin v 9 (h.here 9 (by decide))
  have c352 : ¬ v.t 9 → ¬ v.t 24 → ¬ v.g 9 → v.g 10 → False := rdeg0001 v 9 (h.here 9 (by decide))
  have c354 : ¬ v.t 9 → v.t 24 → ¬ v.g 9 → ¬ v.g 10 → False := rdeg0100 v 9 (h.here 9 (by decide))
  have c355 : ¬ v.t 9 → v.t 24 → v.g 9 → v.g 10 → False := rdeg0111 v 9 (h.here 9 (by decide))
  have c356 : v.t 9 → ¬ v.t 24 → ¬ v.g 9 → ¬ v.g 10 → False := rdeg1000 v 9 (h.here 9 (by decide))
  have c357 : v.t 9 → ¬ v.t 24 → v.g 9 → v.g 10 → False := rdeg1011 v 9 (h.here 9 (by decide))
  have c360 : v.g 10 → ¬ v.l 9 → ¬ v.t 9 → ¬ v.l 10 → False := rneighbor00 v 9 (h.here 9 (by decide))
  have c361 : ¬ v.l 9 → ¬ v.l 24 → ¬ v.g 9 → False := req00 v 9 (h.here 9 (by decide))
  have c362 : v.g 10 → ¬ v.l 9 → v.t 9 → v.l 10 → False := rneighbor01 v 9 (h.here 9 (by decide))
  have c364 : v.g 10 → v.l 9 → ¬ v.t 9 → v.l 10 → False := rneighbor10 v 9 (h.here 9 (by decide))
  have c366 : v.g 10 → v.l 9 → v.t 9 → ¬ v.l 10 → False := rneighbor11 v 9 (h.here 9 (by decide))
  have c367 : v.l 9 → v.l 24 → ¬ v.g 9 → False := req11 v 9 (h.here 9 (by decide))
  have c368 : ¬ v.t 10 → ¬ v.t 25 → v.g 10 → False := rtwin v 10 (h.here 10 (by decide))
  have c369 : ¬ v.t 10 → ¬ v.t 25 → ¬ v.g 10 → v.g 11 → False := rdeg0001 v 10 (h.here 10 (by decide))
  have c371 : ¬ v.t 10 → v.t 25 → ¬ v.g 10 → ¬ v.g 11 → False := rdeg0100 v 10 (h.here 10 (by decide))
  have c373 : v.t 10 → ¬ v.t 25 → ¬ v.g 10 → ¬ v.g 11 → False := rdeg1000 v 10 (h.here 10 (by decide))
  have c375 : v.t 10 → v.t 25 → ¬ v.g 10 → v.g 11 → False := rdeg1101 v 10 (h.here 10 (by decide))
  have c376 : v.t 10 → v.t 25 → v.g 10 → ¬ v.g 11 → False := rdeg1110 v 10 (h.here 10 (by decide))
  have c378 : ¬ v.l 10 → ¬ v.l 25 → ¬ v.g 10 → False := req00 v 10 (h.here 10 (by decide))
  have c379 : v.g 11 → ¬ v.l 10 → v.t 10 → v.l 11 → False := rneighbor01 v 10 (h.here 10 (by decide))
  have c380 : ¬ v.l 10 → v.l 25 → v.g 10 → False := req01 v 10 (h.here 10 (by decide))
  have c382 : v.l 10 → ¬ v.l 25 → v.g 10 → False := req10 v 10 (h.here 10 (by decide))
  have c383 : v.g 11 → v.l 10 → v.t 10 → ¬ v.l 11 → False := rneighbor11 v 10 (h.here 10 (by decide))
  have c384 : v.l 10 → v.l 25 → ¬ v.g 10 → False := req11 v 10 (h.here 10 (by decide))
  have c385 : ¬ v.t 11 → ¬ v.t 26 → v.g 11 → False := rtwin v 11 (h.here 11 (by decide))
  have c386 : ¬ v.t 11 → ¬ v.t 26 → ¬ v.g 11 → v.g 12 → False := rdeg0001 v 11 (h.here 11 (by decide))
  have c388 : ¬ v.t 11 → v.t 26 → ¬ v.g 11 → ¬ v.g 12 → False := rdeg0100 v 11 (h.here 11 (by decide))
  have c389 : ¬ v.t 11 → v.t 26 → v.g 11 → v.g 12 → False := rdeg0111 v 11 (h.here 11 (by decide))
  have c390 : v.t 11 → ¬ v.t 26 → ¬ v.g 11 → ¬ v.g 12 → False := rdeg1000 v 11 (h.here 11 (by decide))
  have c397 : ¬ v.l 11 → v.l 26 → v.g 11 → False := req01 v 11 (h.here 11 (by decide))
  have c399 : v.l 11 → ¬ v.l 26 → v.g 11 → False := req10 v 11 (h.here 11 (by decide))
  have c402 : ¬ v.t 12 → ¬ v.t 27 → v.g 12 → False := rtwin v 12 (h.here 12 (by decide))
  have c403 : ¬ v.t 12 → ¬ v.t 27 → ¬ v.g 12 → v.g 13 → False := rdeg0001 v 12 (h.here 12 (by decide))
  have c405 : ¬ v.t 12 → v.t 27 → ¬ v.g 12 → ¬ v.g 13 → False := rdeg0100 v 12 (h.here 12 (by decide))
  have c406 : ¬ v.t 12 → v.t 27 → v.g 12 → v.g 13 → False := rdeg0111 v 12 (h.here 12 (by decide))
  have c407 : v.t 12 → ¬ v.t 27 → ¬ v.g 12 → ¬ v.g 13 → False := rdeg1000 v 12 (h.here 12 (by decide))
  have c408 : v.t 12 → ¬ v.t 27 → v.g 12 → v.g 13 → False := rdeg1011 v 12 (h.here 12 (by decide))
  have c409 : v.t 12 → v.t 27 → ¬ v.g 12 → v.g 13 → False := rdeg1101 v 12 (h.here 12 (by decide))
  have c411 : v.g 13 → ¬ v.l 12 → ¬ v.t 12 → ¬ v.l 13 → False := rneighbor00 v 12 (h.here 12 (by decide))
  have c412 : ¬ v.l 12 → ¬ v.l 27 → ¬ v.g 12 → False := req00 v 12 (h.here 12 (by decide))
  have c413 : v.g 13 → ¬ v.l 12 → v.t 12 → v.l 13 → False := rneighbor01 v 12 (h.here 12 (by decide))
  have c414 : ¬ v.l 12 → v.l 27 → v.g 12 → False := req01 v 12 (h.here 12 (by decide))
  have c415 : v.g 13 → v.l 12 → ¬ v.t 12 → v.l 13 → False := rneighbor10 v 12 (h.here 12 (by decide))
  have c416 : v.l 12 → ¬ v.l 27 → v.g 12 → False := req10 v 12 (h.here 12 (by decide))
  have c417 : v.g 13 → v.l 12 → v.t 12 → ¬ v.l 13 → False := rneighbor11 v 12 (h.here 12 (by decide))
  have c418 : v.l 12 → v.l 27 → ¬ v.g 12 → False := req11 v 12 (h.here 12 (by decide))
  have c419 : ¬ v.t 13 → ¬ v.t 28 → v.g 13 → False := rtwin v 13 (h.here 13 (by decide))
  have c420 : ¬ v.t 13 → ¬ v.t 28 → ¬ v.g 13 → v.g 14 → False := rdeg0001 v 13 (h.here 13 (by decide))
  have c422 : ¬ v.t 13 → v.t 28 → ¬ v.g 13 → ¬ v.g 14 → False := rdeg0100 v 13 (h.here 13 (by decide))
  have c424 : v.t 13 → ¬ v.t 28 → ¬ v.g 13 → ¬ v.g 14 → False := rdeg1000 v 13 (h.here 13 (by decide))
  have c425 : v.t 13 → ¬ v.t 28 → v.g 13 → v.g 14 → False := rdeg1011 v 13 (h.here 13 (by decide))
  have c429 : ¬ v.l 13 → ¬ v.l 28 → ¬ v.g 13 → False := req00 v 13 (h.here 13 (by decide))
  have c431 : ¬ v.l 13 → v.l 28 → v.g 13 → False := req01 v 13 (h.here 13 (by decide))
  have c433 : v.l 13 → ¬ v.l 28 → v.g 13 → False := req10 v 13 (h.here 13 (by decide))
  have c435 : v.l 13 → v.l 28 → ¬ v.g 13 → False := req11 v 13 (h.here 13 (by decide))
  have c436 : ¬ v.t 14 → ¬ v.t 29 → v.g 14 → False := rtwin v 14 (h.here 14 (by decide))
  have c437 : ¬ v.t 14 → ¬ v.t 29 → ¬ v.g 14 → v.g 0 → False := rdeg0001 v 14 (h.here 14 (by decide))
  have c440 : ¬ v.t 14 → v.t 29 → v.g 14 → v.g 0 → False := rdeg0111 v 14 (h.here 14 (by decide))
  have c441 : v.t 14 → ¬ v.t 29 → ¬ v.g 14 → ¬ v.g 0 → False := rdeg1000 v 14 (h.here 14 (by decide))
  have c442 : v.t 14 → ¬ v.t 29 → v.g 14 → v.g 0 → False := rdeg1011 v 14 (h.here 14 (by decide))
  have c453 : (¬ v.t 4 ∧ ¬ v.l 4) → v.t 4 → False := fun a b => a.1 b
  have c454 : (¬ v.t 4 ∧ ¬ v.l 4) → v.l 4 → False := fun a b => a.2 b
  have c455 : (¬ v.t 7 ∧ ¬ v.l 7) → v.t 7 → False := fun a b => a.1 b
  have c456 : (¬ v.t 7 ∧ ¬ v.l 7) → v.l 7 → False := fun a b => a.2 b
  have c457 : (¬ v.t 19 ∧ ¬ v.l 19) → v.t 19 → False := fun a b => a.1 b
  have c458 : (¬ v.t 19 ∧ ¬ v.l 19) → v.l 19 → False := fun a b => a.2 b
  have c459 : (¬ v.t 22 ∧ ¬ v.l 22) → v.t 22 → False := fun a b => a.1 b
  have c460 : (¬ v.t 22 ∧ ¬ v.l 22) → v.l 22 → False := fun a b => a.2 b
  have c461 : (v.x 5 7 ∧ v.l 7) → ¬ v.x 5 7 → False := fun a b => b a.1
  have c462 : (v.x 5 7 ∧ v.l 7) → ¬ v.l 7 → False := fun a b => b a.2
  have c463 : (v.x 8 4 ∧ v.l 4) → ¬ v.x 8 4 → False := fun a b => b a.1
  have c464 : (v.x 8 4 ∧ v.l 4) → ¬ v.l 4 → False := fun a b => b a.2
  have c465 : (v.x 9 7 ∧ ¬ v.l 7) → ¬ v.x 9 7 → False := fun a b => b a.1
  have c466 : (v.x 9 7 ∧ ¬ v.l 7) → v.l 7 → False := fun a b => a.2 b
  have c467 : (v.x 11 7 ∧ ¬ v.l 7) → ¬ v.x 11 7 → False := fun a b => b a.1
  have c468 : (v.x 11 7 ∧ ¬ v.l 7) → v.l 7 → False := fun a b => a.2 b
  have c469 : (v.x 1 7 ∧ ¬ v.l 7) → ¬ v.x 1 7 → False := fun a b => b a.1
  have c470 : (v.x 1 7 ∧ ¬ v.l 7) → v.l 7 → False := fun a b => a.2 b
  have c471 : (v.x 4 25 ∧ v.l 4) → ¬ v.x 4 25 → False := fun a b => b a.1
  have c472 : (v.x 4 25 ∧ v.l 4) → ¬ v.l 4 → False := fun a b => b a.2
  have c473 : (v.x 7 10 ∧ ¬ v.l 7) → ¬ v.x 7 10 → False := fun a b => b a.1
  have c474 : (v.x 7 10 ∧ ¬ v.l 7) → v.l 7 → False := fun a b => a.2 b
  have c475 : (v.x 7 16 ∧ ¬ v.l 7) → ¬ v.x 7 16 → False := fun a b => b a.1
  have c476 : (v.x 7 16 ∧ ¬ v.l 7) → v.l 7 → False := fun a b => a.2 b
  have c477 : (v.x 7 19 ∧ (v.l 7 ↔ v.l 19)) → ¬ v.x 7 19 → False := fun a b => b a.1
  have c478 : (v.x 7 19 ∧ (v.l 7 ↔ v.l 19)) → v.l 7 → ¬ v.l 19 → False := fun a b c => c (a.2.mp b)
  have c479 : (v.x 7 19 ∧ (v.l 7 ↔ v.l 19)) → ¬ v.l 7 → v.l 19 → False := fun a b c => b (a.2.mpr c)
  have c480 : (v.x 10 22 ∧ ¬ v.l 22) → ¬ v.x 10 22 → False := fun a b => b a.1
  have c481 : (v.x 10 22 ∧ ¬ v.l 22) → v.l 22 → False := fun a b => a.2 b
  have c482 : (v.x 20 7 ∧ v.l 7) → ¬ v.x 20 7 → False := fun a b => b a.1
  have c483 : (v.x 20 7 ∧ v.l 7) → ¬ v.l 7 → False := fun a b => b a.2
  have c484 : (v.x 23 4 ∧ v.l 4) → ¬ v.x 23 4 → False := fun a b => b a.1
  have c485 : (v.x 23 4 ∧ v.l 4) → ¬ v.l 4 → False := fun a b => b a.2
  have c486 : (v.x 24 7 ∧ ¬ v.l 7) → ¬ v.x 24 7 → False := fun a b => b a.1
  have c487 : (v.x 24 7 ∧ ¬ v.l 7) → v.l 7 → False := fun a b => a.2 b
  have c488 : (v.x 26 7 ∧ ¬ v.l 7) → ¬ v.x 26 7 → False := fun a b => b a.1
  have c489 : (v.x 26 7 ∧ ¬ v.l 7) → v.l 7 → False := fun a b => a.2 b
  have c490 : ¬ (¬ v.t 4 ∧ ¬ v.l 4) → ¬ (¬ v.t 7 ∧ ¬ v.l 7) → ¬ (¬ v.t 19 ∧ ¬ v.l 19) → ¬ (¬ v.t 22 ∧ ¬ v.l 22) → ¬ (v.x 5 7 ∧ v.l 7) → ¬ v.x 6 1 → ¬ (v.x 8 4 ∧ v.l 4) → ¬ (v.x 9 7 ∧ ¬ v.l 7) → ¬ (v.x 11 7 ∧ ¬ v.l 7) → ¬ (v.x 1 7 ∧ ¬ v.l 7) → ¬ (v.x 4 25 ∧ v.l 4) → ¬ (v.x 7 10 ∧ ¬ v.l 7) → ¬ (v.x 7 16 ∧ ¬ v.l 7) → ¬ (v.x 7 19 ∧ (v.l 7 ↔ v.l 19)) → ¬ (v.x 10 22 ∧ ¬ v.l 22) → ¬ (v.x 20 7 ∧ v.l 7) → ¬ v.x 21 1 → ¬ (v.x 23 4 ∧ v.l 4) → ¬ (v.x 24 7 ∧ ¬ v.l 7) → ¬ (v.x 26 7 ∧ ¬ v.l 7) → False := h.path 4 7 (by decide) (by decide) false
  have c491 : (¬ v.t 4 ∧ v.l 4) → v.t 4 → False := fun a b => a.1 b
  have c492 : (¬ v.t 4 ∧ v.l 4) → ¬ v.l 4 → False := fun a b => b a.2
  have c493 : (¬ v.t 7 ∧ v.l 7) → v.t 7 → False := fun a b => a.1 b
  have c494 : (¬ v.t 7 ∧ v.l 7) → ¬ v.l 7 → False := fun a b => b a.2
  have c495 : (¬ v.t 19 ∧ v.l 19) → v.t 19 → False := fun a b => a.1 b
  have c496 : (¬ v.t 19 ∧ v.l 19) → ¬ v.l 19 → False := fun a b => b a.2
  have c497 : (¬ v.t 22 ∧ v.l 22) → v.t 22 → False := fun a b => a.1 b
  have c498 : (¬ v.t 22 ∧ v.l 22) → ¬ v.l 22 → False := fun a b => b a.2
  have c499 : (v.x 5 7 ∧ ¬ v.l 7) → ¬ v.x 5 7 → False := fun a b => b a.1
  have c500 : (v.x 5 7 ∧ ¬ v.l 7) → v.l 7 → False := fun a b => a.2 b
  have c501 : (v.x 8 4 ∧ ¬ v.l 4) → ¬ v.x 8 4 → False := fun a b => b a.1
  have c502 : (v.x 8 4 ∧ ¬ v.l 4) → v.l 4 → False := fun a b => a.2 b
  have c503 : (v.x 9 7 ∧ v.l 7) → ¬ v.x 9 7 → False := fun a b => b a.1
  have c504 : (v.x 9 7 ∧ v.l 7) → ¬ v.l 7 → False := fun a b => b a.2
  have c505 : (v.x 11 7 ∧ v.l 7) → ¬ v.x 11 7 → False := fun a b => b a.1
  have c506 : (v.x 11 7 ∧ v.l 7) → ¬ v.l 7 → False := fun a b => b a.2
  have c507 : (v.x 1 7 ∧ v.l 7) → ¬ v.x 1 7 → False := fun a b => b a.1
  have c508 : (v.x 1 7 ∧ v.l 7) → ¬ v.l 7 → False := fun a b => b a.2
  have c509 : (v.x 4 25 ∧ ¬ v.l 4) → ¬ v.x 4 25 → False := fun a b => b a.1
  have c510 : (v.x 4 25 ∧ ¬ v.l 4) → v.l 4 → False := fun a b => a.2 b
  have c511 : (v.x 7 10 ∧ v.l 7) → ¬ v.x 7 10 → False := fun a b => b a.1
  have c512 : (v.x 7 10 ∧ v.l 7) → ¬ v.l 7 → False := fun a b => b a.2
  have c513 : (v.x 7 16 ∧ v.l 7) → ¬ v.x 7 16 → False := fun a b => b a.1
  have c514 : (v.x 7 16 ∧ v.l 7) → ¬ v.l 7 → False := fun a b => b a.2
  have c515 : (v.x 10 22 ∧ v.l 22) → ¬ v.x 10 22 → False := fun a b => b a.1
  have c516 : (v.x 10 22 ∧ v.l 22) → ¬ v.l 22 → False := fun a b => b a.2
  have c517 : (v.x 20 7 ∧ ¬ v.l 7) → ¬ v.x 20 7 → False := fun a b => b a.1
  have c518 : (v.x 20 7 ∧ ¬ v.l 7) → v.l 7 → False := fun a b => a.2 b
  have c519 : (v.x 23 4 ∧ ¬ v.l 4) → ¬ v.x 23 4 → False := fun a b => b a.1
  have c520 : (v.x 23 4 ∧ ¬ v.l 4) → v.l 4 → False := fun a b => a.2 b
  have c521 : (v.x 24 7 ∧ v.l 7) → ¬ v.x 24 7 → False := fun a b => b a.1
  have c522 : (v.x 24 7 ∧ v.l 7) → ¬ v.l 7 → False := fun a b => b a.2
  have c523 : (v.x 26 7 ∧ v.l 7) → ¬ v.x 26 7 → False := fun a b => b a.1
  have c524 : (v.x 26 7 ∧ v.l 7) → ¬ v.l 7 → False := fun a b => b a.2
  have c525 : ¬ (¬ v.t 4 ∧ v.l 4) → ¬ (¬ v.t 7 ∧ v.l 7) → ¬ (¬ v.t 19 ∧ v.l 19) → ¬ (¬ v.t 22 ∧ v.l 22) → ¬ (v.x 5 7 ∧ ¬ v.l 7) → ¬ v.x 6 1 → ¬ (v.x 8 4 ∧ ¬ v.l 4) → ¬ (v.x 9 7 ∧ v.l 7) → ¬ (v.x 11 7 ∧ v.l 7) → ¬ (v.x 1 7 ∧ v.l 7) → ¬ (v.x 4 25 ∧ ¬ v.l 4) → ¬ (v.x 7 10 ∧ v.l 7) → ¬ (v.x 7 16 ∧ v.l 7) → ¬ (v.x 7 19 ∧ (v.l 7 ↔ v.l 19)) → ¬ (v.x 10 22 ∧ v.l 22) → ¬ (v.x 20 7 ∧ ¬ v.l 7) → ¬ v.x 21 1 → ¬ (v.x 23 4 ∧ ¬ v.l 4) → ¬ (v.x 24 7 ∧ v.l 7) → ¬ (v.x 26 7 ∧ v.l 7) → False := h.path 4 7 (by decide) (by decide) true
  have c526 : (¬ v.t 10 ∧ ¬ v.l 10) → v.t 10 → False := fun a b => a.1 b
  have c527 : (¬ v.t 10 ∧ ¬ v.l 10) → v.l 10 → False := fun a b => a.2 b
  have c528 : (¬ v.t 25 ∧ ¬ v.l 25) → v.t 25 → False := fun a b => a.1 b
  have c529 : (¬ v.t 25 ∧ ¬ v.l 25) → v.l 25 → False := fun a b => a.2 b
  have c530 : (v.x 0 10 ∧ ¬ v.l 10) → ¬ v.x 0 10 → False := fun a b => b a.1
  have c531 : (v.x 0 10 ∧ ¬ v.l 10) → v.l 10 → False := fun a b => a.2 b
  have c532 : (v.x 12 10 ∧ ¬ v.l 10) → ¬ v.x 12 10 → False := fun a b => b a.1
  have c533 : (v.x 12 10 ∧ ¬ v.l 10) → v.l 10 → False := fun a b => a.2 b
  have c534 : (v.x 1 25 ∧ ¬ v.l 25) → ¬ v.x 1 25 → False := fun a b => b a.1
  have c535 : (v.x 1 25 ∧ ¬ v.l 25) → v.l 25 → False := fun a b => a.2 b
  have c536 : (v.x 4 25 ∧ ¬ v.l 25) → ¬ v.x 4 25 → False := fun a b => b a.1
  have c537 : (v.x 4 25 ∧ ¬ v.l 25) → v.l 25 → False := fun a b => a.2 b
  have c538 : (v.x 7 10 ∧ (v.l 7 ↔ v.l 10)) → ¬ v.x 7 10 → False := fun a b => b a.1
  have c541 : (v.x 7 19 ∧ v.l 7) → ¬ v.x 7 19 → False := fun a b => b a.1
  have c542 : (v.x 7 19 ∧ v.l 7) → ¬ v.l 7 → False := fun a b => b a.2
  have c543 : (v.x 10 13 ∧ ¬ v.l 10) → ¬ v.x 10 13 → False := fun a b => b a.1
  have c544 : (v.x 10 13 ∧ ¬ v.l 10) → v.l 10 → False := fun a b => a.2 b
  have c546 : (v.x 10 22 ∧ (v.l 10 ↔ v.l 22)) → v.l 10 → ¬ v.l 22 → False := fun a b c => c (a.2.mp b)
  have c547 : (v.x 10 22 ∧ (v.l 10 ↔ v.l 22)) → ¬ v.l 10 → v.l 22 → False := fun a b c => b (a.2.mpr c)
  have c548 : (v.x 15 10 ∧ ¬ v.l 10) → ¬ v.x 15 10 → False := fun a b => b a.1
  have c549 : (v.x 15 10 ∧ ¬ v.l 10) → v.l 10 → False := fun a b => a.2 b
  have c550 : (v.x 27 10 ∧ ¬ v.l 10) → ¬ v.x 27 10 → False := fun a b => b a.1
  have c551 : (v.x 27 10 ∧ ¬ v.l 10) → v.l 10 → False := fun a b => a.2 b
  have c552 : ¬ (¬ v.t 7 ∧ ¬ v.l 7) → ¬ (¬ v.t 10 ∧ ¬ v.l 10) → ¬ (¬ v.t 22 ∧ ¬ v.l 22) → ¬ (¬ v.t 25 ∧ ¬ v.l 25) → ¬ (v.x 0 10 ∧ ¬ v.l 10) → ¬ (v.x 5 7 ∧ v.l 7) → ¬ v.x 8 4 → ¬ (v.x 9 7 ∧ ¬ v.l 7) → ¬ (v.x 11 7 ∧ v.l 7) → ¬ (v.x 12 10 ∧ ¬ v.l 10) → ¬ (v.x 1 7 ∧ v.l 7) → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 4 25 ∧ ¬ v.l 25) → ¬ (v.x 7 10 ∧ (v.l 7 ↔ v.l 10)) → ¬ (v.x 7 16 ∧ v.l 7) → ¬ (v.x 7 19 ∧ v.l 7) → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ (v.x 10 22 ∧ (v.l 10 ↔ v.l 22)) → ¬ (v.x 15 10 ∧ ¬ v.l 10) → ¬ (v.x 20 7 ∧ v.l 7) → ¬ v.x 23 4 → ¬ (v.x 24 7 ∧ ¬ v.l 7) → ¬ (v.x 26 7 ∧ v.l 7) → ¬ (v.x 27 10 ∧ ¬ v.l 10) → False := h.path 7 10 (by decide) (by decide) false
  have c553 : (¬ v.t 10 ∧ v.l 10) → v.t 10 → False := fun a b => a.1 b
  have c554 : (¬ v.t 10 ∧ v.l 10) → ¬ v.l 10 → False := fun a b => b a.2
  have c555 : (¬ v.t 25 ∧ v.l 25) → v.t 25 → False := fun a b => a.1 b
  have c556 : (¬ v.t 25 ∧ v.l 25) → ¬ v.l 25 → False := fun a b => b a.2
  have c557 : (v.x 0 10 ∧ v.l 10) → ¬ v.x 0 10 → False := fun a b => b a.1
  have c558 : (v.x 0 10 ∧ v.l 10) → ¬ v.l 10 → False := fun a b => b a.2
  have c559 : (v.x 12 10 ∧ v.l 10) → ¬ v.x 12 10 → False := fun a b => b a.1
  have c560 : (v.x 12 10 ∧ v.l 10) → ¬ v.l 10 → False := fun a b => b a.2
  have c561 : (v.x 1 25 ∧ v.l 25) → ¬ v.x 1 25 → False := fun a b => b a.1
  have c562 : (v.x 1 25 ∧ v.l 25) → ¬ v.l 25 → False := fun a b => b a.2
  have c563 : (v.x 4 25 ∧ v.l 25) → ¬ v.x 4 25 → False := fun a b => b a.1
  have c564 : (v.x 4 25 ∧ v.l 25) → ¬ v.l 25 → False := fun a b => b a.2
  have c565 : (v.x 7 19 ∧ ¬ v.l 7) → ¬ v.x 7 19 → False := fun a b => b a.1
  have c566 : (v.x 7 19 ∧ ¬ v.l 7) → v.l 7 → False := fun a b => a.2 b
  have c567 : (v.x 10 13 ∧ v.l 10) → ¬ v.x 10 13 → False := fun a b => b a.1
  have c568 : (v.x 10 13 ∧ v.l 10) → ¬ v.l 10 → False := fun a b => b a.2
  have c569 : (v.x 15 10 ∧ v.l 10) → ¬ v.x 15 10 → False := fun a b => b a.1
  have c570 : (v.x 15 10 ∧ v.l 10) → ¬ v.l 10 → False := fun a b => b a.2
  have c571 : (v.x 27 10 ∧ v.l 10) → ¬ v.x 27 10 → False := fun a b => b a.1
  have c572 : (v.x 27 10 ∧ v.l 10) → ¬ v.l 10 → False := fun a b => b a.2
  have c573 : ¬ (¬ v.t 7 ∧ v.l 7) → ¬ (¬ v.t 10 ∧ v.l 10) → ¬ (¬ v.t 22 ∧ v.l 22) → ¬ (¬ v.t 25 ∧ v.l 25) → ¬ (v.x 0 10 ∧ v.l 10) → ¬ (v.x 5 7 ∧ ¬ v.l 7) → ¬ v.x 8 4 → ¬ (v.x 9 7 ∧ v.l 7) → ¬ (v.x 11 7 ∧ ¬ v.l 7) → ¬ (v.x 12 10 ∧ v.l 10) → ¬ (v.x 1 7 ∧ ¬ v.l 7) → ¬ (v.x 1 25 ∧ v.l 25) → ¬ (v.x 4 25 ∧ v.l 25) → ¬ (v.x 7 10 ∧ (v.l 7 ↔ v.l 10)) → ¬ (v.x 7 16 ∧ ¬ v.l 7) → ¬ (v.x 7 19 ∧ ¬ v.l 7) → ¬ (v.x 10 13 ∧ v.l 10) → ¬ (v.x 10 22 ∧ (v.l 10 ↔ v.l 22)) → ¬ (v.x 15 10 ∧ v.l 10) → ¬ (v.x 20 7 ∧ ¬ v.l 7) → ¬ v.x 23 4 → ¬ (v.x 24 7 ∧ v.l 7) → ¬ (v.x 26 7 ∧ ¬ v.l 7) → ¬ (v.x 27 10 ∧ v.l 10) → False := h.path 7 10 (by decide) (by decide) true
  have c575 : (¬ v.t 8 ∧ ¬ v.l 8) → v.l 8 → False := fun a b => a.2 b
  have c577 : (¬ v.t 23 ∧ ¬ v.l 23) → v.l 23 → False := fun a b => a.2 b
  have c579 : (v.x 8 4 ∧ (v.l 8 ↔ v.l 4)) → v.l 8 → ¬ v.l 4 → False := fun a b c => c (a.2.mp b)
  have c580 : (v.x 8 4 ∧ (v.l 8 ↔ v.l 4)) → ¬ v.l 8 → v.l 4 → False := fun a b c => b (a.2.mpr c)
  have c581 : (v.x 7 19 ∧ ¬ v.l 19) → ¬ v.x 7 19 → False := fun a b => b a.1
  have c582 : (v.x 7 19 ∧ ¬ v.l 19) → v.l 19 → False := fun a b => a.2 b
  have c584 : (v.x 23 4 ∧ (v.l 23 ↔ v.l 4)) → v.l 23 → ¬ v.l 4 → False := fun a b c => c (a.2.mp b)
  have c585 : (v.x 23 4 ∧ (v.l 23 ↔ v.l 4)) → ¬ v.l 23 → v.l 4 → False := fun a b c => b (a.2.mpr c)
  have c586 : ¬ (¬ v.t 4 ∧ ¬ v.l 4) → ¬ (¬ v.t 8 ∧ ¬ v.l 8) → ¬ (¬ v.t 19 ∧ ¬ v.l 19) → ¬ (¬ v.t 23 ∧ ¬ v.l 23) → ¬ v.x 6 1 → ¬ (v.x 8 4 ∧ (v.l 8 ↔ v.l 4)) → ¬ v.x 9 7 → ¬ v.x 11 7 → ¬ v.x 1 7 → ¬ (v.x 4 25 ∧ v.l 4) → ¬ v.x 7 10 → ¬ v.x 7 16 → ¬ (v.x 7 19 ∧ ¬ v.l 19) → ¬ v.x 10 22 → ¬ v.x 21 1 → ¬ (v.x 23 4 ∧ (v.l 23 ↔ v.l 4)) → ¬ v.x 24 7 → ¬ v.x 26 7 → False := h.path 4 8 (by decide) (by decide) false
  have c588 : (¬ v.t 8 ∧ v.l 8) → ¬ v.l 8 → False := fun a b => b a.2
  have c590 : (¬ v.t 23 ∧ v.l 23) → ¬ v.l 23 → False := fun a b => b a.2
  have c591 : (v.x 7 19 ∧ v.l 19) → ¬ v.x 7 19 → False := fun a b => b a.1
  have c592 : (v.x 7 19 ∧ v.l 19) → ¬ v.l 19 → False := fun a b => b a.2
  have c593 : ¬ (¬ v.t 4 ∧ v.l 4) → ¬ (¬ v.t 8 ∧ v.l 8) → ¬ (¬ v.t 19 ∧ v.l 19) → ¬ (¬ v.t 23 ∧ v.l 23) → ¬ v.x 6 1 → ¬ (v.x 8 4 ∧ (v.l 8 ↔ v.l 4)) → ¬ v.x 9 7 → ¬ v.x 11 7 → ¬ v.x 1 7 → ¬ (v.x 4 25 ∧ ¬ v.l 4) → ¬ v.x 7 10 → ¬ v.x 7 16 → ¬ (v.x 7 19 ∧ v.l 19) → ¬ v.x 10 22 → ¬ v.x 21 1 → ¬ (v.x 23 4 ∧ (v.l 23 ↔ v.l 4)) → ¬ v.x 24 7 → ¬ v.x 26 7 → False := h.path 4 8 (by decide) (by decide) true
  have c595 : (v.x 4 25 ∧ (v.l 4 ↔ v.l 25)) → v.l 4 → ¬ v.l 25 → False := fun a b c => c (a.2.mp b)
  have c596 : (v.x 4 25 ∧ (v.l 4 ↔ v.l 25)) → ¬ v.l 4 → v.l 25 → False := fun a b c => b (a.2.mpr c)
  have c597 : (v.x 7 10 ∧ v.l 10) → ¬ v.x 7 10 → False := fun a b => b a.1
  have c598 : (v.x 7 10 ∧ v.l 10) → ¬ v.l 10 → False := fun a b => b a.2
  have c599 : (v.x 10 22 ∧ v.l 10) → ¬ v.x 10 22 → False := fun a b => b a.1
  have c600 : (v.x 10 22 ∧ v.l 10) → ¬ v.l 10 → False := fun a b => b a.2
  have c601 : ¬ (¬ v.t 4 ∧ ¬ v.l 4) → ¬ (¬ v.t 10 ∧ ¬ v.l 10) → ¬ (¬ v.t 19 ∧ ¬ v.l 19) → ¬ (¬ v.t 25 ∧ ¬ v.l 25) → ¬ (v.x 0 10 ∧ ¬ v.l 10) → ¬ v.x 6 1 → ¬ (v.x 8 4 ∧ ¬ v.l 4) → ¬ v.x 11 7 → ¬ (v.x 12 10 ∧ ¬ v.l 10) → ¬ v.x 1 7 → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 4 25 ∧ (v.l 4 ↔ v.l 25)) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ v.x 7 16 → ¬ (v.x 7 19 ∧ ¬ v.l 19) → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ (v.x 10 22 ∧ v.l 10) → ¬ (v.x 15 10 ∧ ¬ v.l 10) → ¬ v.x 21 1 → ¬ (v.x 23 4 ∧ ¬ v.l 4) → ¬ v.x 26 7 → ¬ (v.x 27 10 ∧ ¬ v.l 10) → False := h.path 4 10 (by decide) (by decide) false
  have c602 : (v.x 7 10 ∧ ¬ v.l 10) → ¬ v.x 7 10 → False := fun a b => b a.1
  have c603 : (v.x 7 10 ∧ ¬ v.l 10) → v.l 10 → False := fun a b => a.2 b
  have c604 : (v.x 10 22 ∧ ¬ v.l 10) → ¬ v.x 10 22 → False := fun a b => b a.1
  have c605 : (v.x 10 22 ∧ ¬ v.l 10) → v.l 10 → False := fun a b => a.2 b
  have c606 : ¬ (¬ v.t 4 ∧ v.l 4) → ¬ (¬ v.t 10 ∧ v.l 10) → ¬ (¬ v.t 19 ∧ v.l 19) → ¬ (¬ v.t 25 ∧ v.l 25) → ¬ (v.x 0 10 ∧ v.l 10) → ¬ v.x 6 1 → ¬ (v.x 8 4 ∧ v.l 4) → ¬ v.x 11 7 → ¬ (v.x 12 10 ∧ v.l 10) → ¬ v.x 1 7 → ¬ (v.x 1 25 ∧ v.l 25) → ¬ (v.x 4 25 ∧ (v.l 4 ↔ v.l 25)) → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ v.x 7 16 → ¬ (v.x 7 19 ∧ v.l 19) → ¬ (v.x 10 13 ∧ v.l 10) → ¬ (v.x 10 22 ∧ ¬ v.l 10) → ¬ (v.x 15 10 ∧ v.l 10) → ¬ v.x 21 1 → ¬ (v.x 23 4 ∧ v.l 4) → ¬ v.x 26 7 → ¬ (v.x 27 10 ∧ v.l 10) → False := h.path 4 10 (by decide) (by decide) true
  have c607 : (¬ v.t 12 ∧ ¬ v.l 12) → v.t 12 → False := fun a b => a.1 b
  have c608 : (¬ v.t 12 ∧ ¬ v.l 12) → v.l 12 → False := fun a b => a.2 b
  have c609 : (¬ v.t 27 ∧ ¬ v.l 27) → v.t 27 → False := fun a b => a.1 b
  have c610 : (¬ v.t 27 ∧ ¬ v.l 27) → v.l 27 → False := fun a b => a.2 b
  have c611 : (v.x 12 10 ∧ (v.l 12 ↔ v.l 10)) → ¬ v.x 12 10 → False := fun a b => b a.1
  have c612 : (v.x 12 10 ∧ (v.l 12 ↔ v.l 10)) → v.l 12 → ¬ v.l 10 → False := fun a b c => c (a.2.mp b)
  have c613 : (v.x 12 10 ∧ (v.l 12 ↔ v.l 10)) → ¬ v.l 12 → v.l 10 → False := fun a b c => b (a.2.mpr c)
  have c614 : (v.x 27 10 ∧ (v.l 27 ↔ v.l 10)) → ¬ v.x 27 10 → False := fun a b => b a.1
  have c615 : (v.x 27 10 ∧ (v.l 27 ↔ v.l 10)) → v.l 27 → ¬ v.l 10 → False := fun a b c => c (a.2.mp b)
  have c616 : (v.x 27 10 ∧ (v.l 27 ↔ v.l 10)) → ¬ v.l 27 → v.l 10 → False := fun a b c => b (a.2.mpr c)
  have c617 : ¬ (¬ v.t 10 ∧ ¬ v.l 10) → ¬ (¬ v.t 12 ∧ ¬ v.l 12) → ¬ (¬ v.t 25 ∧ ¬ v.l 25) → ¬ (¬ v.t 27 ∧ ¬ v.l 27) → ¬ (v.x 0 10 ∧ v.l 10) → ¬ v.x 11 7 → ¬ (v.x 12 10 ∧ (v.l 12 ↔ v.l 10)) → ¬ (v.x 1 25 ∧ v.l 25) → ¬ (v.x 4 25 ∧ v.l 25) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (v.x 10 13 ∧ v.l 10) → ¬ (v.x 10 22 ∧ v.l 10) → ¬ (v.x 15 10 ∧ v.l 10) → ¬ v.x 26 7 → ¬ (v.x 27 10 ∧ (v.l 27 ↔ v.l 10)) → False := h.path 10 12 (by decide) (by decide) false
  have c618 : (¬ v.t 12 ∧ v.l 12) → v.t 12 → False := fun a b => a.1 b
  have c619 : (¬ v.t 12 ∧ v.l 12) → ¬ v.l 12 → False := fun a b => b a.2
  have c620 : (¬ v.t 27 ∧ v.l 27) → v.t 27 → False := fun a b => a.1 b
  have c621 : (¬ v.t 27 ∧ v.l 27) → ¬ v.l 27 → False := fun a b => b a.2
  have c622 : ¬ (¬ v.t 10 ∧ v.l 10) → ¬ (¬ v.t 12 ∧ v.l 12) → ¬ (¬ v.t 25 ∧ v.l 25) → ¬ (¬ v.t 27 ∧ v.l 27) → ¬ (v.x 0 10 ∧ ¬ v.l 10) → ¬ v.x 11 7 → ¬ (v.x 12 10 ∧ (v.l 12 ↔ v.l 10)) → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 4 25 ∧ ¬ v.l 25) → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ (v.x 10 22 ∧ ¬ v.l 10) → ¬ (v.x 15 10 ∧ ¬ v.l 10) → ¬ v.x 26 7 → ¬ (v.x 27 10 ∧ (v.l 27 ↔ v.l 10)) → False := h.path 10 12 (by decide) (by decide) true
  have c623 : (¬ v.t 13 ∧ ¬ v.l 13) → v.t 13 → False := fun a b => a.1 b
  have c624 : (¬ v.t 13 ∧ ¬ v.l 13) → v.l 13 → False := fun a b => a.2 b
  have c626 : (¬ v.t 28 ∧ ¬ v.l 28) → v.l 28 → False := fun a b => a.2 b
  have c627 : (v.x 2 13 ∧ ¬ v.l 13) → ¬ v.x 2 13 → False := fun a b => b a.1
  have c628 : (v.x 2 13 ∧ ¬ v.l 13) → v.l 13 → False := fun a b => a.2 b
  have c629 : (v.x 1 28 ∧ ¬ v.l 28) → ¬ v.x 1 28 → False := fun a b => b a.1
  have c630 : (v.x 1 28 ∧ ¬ v.l 28) → v.l 28 → False := fun a b => a.2 b
  have c631 : (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) → ¬ v.x 10 13 → False := fun a b => b a.1
  have c632 : (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) → v.l 10 → ¬ v.l 13 → False := fun a b c => c (a.2.mp b)
  have c634 : (v.x 17 13 ∧ ¬ v.l 13) → ¬ v.x 17 13 → False := fun a b => b a.1
  have c635 : (v.x 17 13 ∧ ¬ v.l 13) → v.l 13 → False := fun a b => a.2 b
  have c636 : ¬ (¬ v.t 10 ∧ ¬ v.l 10) → ¬ (¬ v.t 13 ∧ ¬ v.l 13) → ¬ (¬ v.t 25 ∧ ¬ v.l 25) → ¬ (¬ v.t 28 ∧ ¬ v.l 28) → ¬ (v.x 0 10 ∧ v.l 10) → ¬ (v.x 2 13 ∧ ¬ v.l 13) → ¬ v.x 11 7 → ¬ (v.x 12 10 ∧ ¬ v.l 10) → ¬ (v.x 1 25 ∧ v.l 25) → ¬ (v.x 1 28 ∧ ¬ v.l 28) → ¬ (v.x 4 25 ∧ v.l 25) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) → ¬ (v.x 10 22 ∧ v.l 10) → ¬ (v.x 15 10 ∧ v.l 10) → ¬ (v.x 17 13 ∧ ¬ v.l 13) → ¬ v.x 26 7 → ¬ (v.x 27 10 ∧ ¬ v.l 10) → False := h.path 10 13 (by decide) (by decide) false
  have c637 : (¬ v.t 13 ∧ v.l 13) → v.t 13 → False := fun a b => a.1 b
  have c638 : (¬ v.t 13 ∧ v.l 13) → ¬ v.l 13 → False := fun a b => b a.2
  have c640 : (¬ v.t 28 ∧ v.l 28) → ¬ v.l 28 → False := fun a b => b a.2
  have c642 : (v.x 2 13 ∧ v.l 13) → ¬ v.l 13 → False := fun a b => b a.2
  have c643 : (v.x 1 28 ∧ v.l 28) → ¬ v.x 1 28 → False := fun a b => b a.1
  have c644 : (v.x 1 28 ∧ v.l 28) → ¬ v.l 28 → False := fun a b => b a.2
  have c646 : (v.x 17 13 ∧ v.l 13) → ¬ v.l 13 → False := fun a b => b a.2
  have c647 : ¬ (¬ v.t 10 ∧ v.l 10) → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (¬ v.t 25 ∧ v.l 25) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ (v.x 0 10 ∧ ¬ v.l 10) → ¬ (v.x 2 13 ∧ v.l 13) → ¬ v.x 11 7 → ¬ (v.x 12 10 ∧ v.l 10) → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 1 28 ∧ v.l 28) → ¬ (v.x 4 25 ∧ ¬ v.l 25) → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) → ¬ (v.x 10 22 ∧ ¬ v.l 10) → ¬ (v.x 15 10 ∧ ¬ v.l 10) → ¬ (v.x 17 13 ∧ v.l 13) → ¬ v.x 26 7 → ¬ (v.x 27 10 ∧ v.l 10) → False := h.path 10 13 (by decide) (by decide) true
  have c648 : (¬ v.t 1 ∧ ¬ v.l 1) → v.t 1 → False := fun a b => a.1 b
  have c649 : (¬ v.t 1 ∧ ¬ v.l 1) → v.l 1 → False := fun a b => a.2 b
  have c650 : (¬ v.t 16 ∧ ¬ v.l 16) → v.t 16 → False := fun a b => a.1 b
  have c651 : (¬ v.t 16 ∧ ¬ v.l 16) → v.l 16 → False := fun a b => a.2 b
  have c652 : (v.x 3 1 ∧ ¬ v.l 1) → ¬ v.x 3 1 → False := fun a b => b a.1
  have c653 : (v.x 3 1 ∧ ¬ v.l 1) → v.l 1 → False := fun a b => a.2 b
  have c654 : (v.x 6 1 ∧ ¬ v.l 1) → ¬ v.x 6 1 → False := fun a b => b a.1
  have c655 : (v.x 6 1 ∧ ¬ v.l 1) → v.l 1 → False := fun a b => a.2 b
  have c656 : (v.x 14 1 ∧ v.l 1) → ¬ v.x 14 1 → False := fun a b => b a.1
  have c657 : (v.x 14 1 ∧ v.l 1) → ¬ v.l 1 → False := fun a b => b a.2
  have c658 : (v.x 1 7 ∧ ¬ v.l 1) → ¬ v.x 1 7 → False := fun a b => b a.1
  have c659 : (v.x 1 7 ∧ ¬ v.l 1) → v.l 1 → False := fun a b => a.2 b
  have c660 : (v.x 1 25 ∧ (v.l 1 ↔ v.l 25)) → ¬ v.x 1 25 → False := fun a b => b a.1
  have c661 : (v.x 1 25 ∧ (v.l 1 ↔ v.l 25)) → v.l 1 → ¬ v.l 25 → False := fun a b c => c (a.2.mp b)
  have c662 : (v.x 1 25 ∧ (v.l 1 ↔ v.l 25)) → ¬ v.l 1 → v.l 25 → False := fun a b c => b (a.2.mpr c)
  have c663 : (v.x 1 28 ∧ v.l 1) → ¬ v.x 1 28 → False := fun a b => b a.1
  have c664 : (v.x 1 28 ∧ v.l 1) → ¬ v.l 1 → False := fun a b => b a.2
  have c665 : (v.x 7 16 ∧ ¬ v.l 16) → ¬ v.x 7 16 → False := fun a b => b a.1
  have c666 : (v.x 7 16 ∧ ¬ v.l 16) → v.l 16 → False := fun a b => a.2 b
  have c667 : (v.x 18 1 ∧ ¬ v.l 1) → ¬ v.x 18 1 → False := fun a b => b a.1
  have c668 : (v.x 18 1 ∧ ¬ v.l 1) → v.l 1 → False := fun a b => a.2 b
  have c669 : (v.x 21 1 ∧ ¬ v.l 1) → ¬ v.x 21 1 → False := fun a b => b a.1
  have c670 : (v.x 21 1 ∧ ¬ v.l 1) → v.l 1 → False := fun a b => a.2 b
  have c671 : (v.x 29 1 ∧ v.l 1) → ¬ v.x 29 1 → False := fun a b => b a.1
  have c672 : (v.x 29 1 ∧ v.l 1) → ¬ v.l 1 → False := fun a b => b a.2
  have c673 : ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ (¬ v.t 10 ∧ ¬ v.l 10) → ¬ (¬ v.t 16 ∧ ¬ v.l 16) → ¬ (¬ v.t 25 ∧ ¬ v.l 25) → ¬ (v.x 0 10 ∧ ¬ v.l 10) → ¬ v.x 2 13 → ¬ (v.x 3 1 ∧ ¬ v.l 1) → ¬ (v.x 6 1 ∧ ¬ v.l 1) → ¬ v.x 11 7 → ¬ (v.x 12 10 ∧ ¬ v.l 10) → ¬ (v.x 14 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (v.x 1 25 ∧ (v.l 1 ↔ v.l 25)) → ¬ (v.x 1 28 ∧ v.l 1) → ¬ (v.x 4 25 ∧ v.l 25) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ (v.x 10 22 ∧ v.l 10) → ¬ (v.x 15 10 ∧ ¬ v.l 10) → ¬ v.x 17 13 → ¬ (v.x 18 1 ∧ ¬ v.l 1) → ¬ (v.x 21 1 ∧ ¬ v.l 1) → ¬ v.x 26 7 → ¬ (v.x 27 10 ∧ ¬ v.l 10) → ¬ (v.x 29 1 ∧ v.l 1) → False := h.path 1 10 (by decide) (by decide) false
  have c674 : (¬ v.t 1 ∧ v.l 1) → v.t 1 → False := fun a b => a.1 b
  have c675 : (¬ v.t 1 ∧ v.l 1) → ¬ v.l 1 → False := fun a b => b a.2
  have c676 : (¬ v.t 16 ∧ v.l 16) → v.t 16 → False := fun a b => a.1 b
  have c677 : (¬ v.t 16 ∧ v.l 16) → ¬ v.l 16 → False := fun a b => b a.2
  have c678 : (v.x 3 1 ∧ v.l 1) → ¬ v.x 3 1 → False := fun a b => b a.1
  have c679 : (v.x 3 1 ∧ v.l 1) → ¬ v.l 1 → False := fun a b => b a.2
  have c680 : (v.x 6 1 ∧ v.l 1) → ¬ v.x 6 1 → False := fun a b => b a.1
  have c681 : (v.x 6 1 ∧ v.l 1) → ¬ v.l 1 → False := fun a b => b a.2
  have c682 : (v.x 14 1 ∧ ¬ v.l 1) → ¬ v.x 14 1 → False := fun a b => b a.1
  have c683 : (v.x 14 1 ∧ ¬ v.l 1) → v.l 1 → False := fun a b => a.2 b
  have c684 : (v.x 1 7 ∧ v.l 1) → ¬ v.x 1 7 → False := fun a b => b a.1
  have c685 : (v.x 1 7 ∧ v.l 1) → ¬ v.l 1 → False := fun a b => b a.2
  have c686 : (v.x 1 28 ∧ ¬ v.l 1) → ¬ v.x 1 28 → False := fun a b => b a.1
  have c688 : (v.x 7 16 ∧ v.l 16) → ¬ v.x 7 16 → False := fun a b => b a.1
  have c689 : (v.x 7 16 ∧ v.l 16) → ¬ v.l 16 → False := fun a b => b a.2
  have c690 : (v.x 18 1 ∧ v.l 1) → ¬ v.x 18 1 → False := fun a b => b a.1
  have c691 : (v.x 18 1 ∧ v.l 1) → ¬ v.l 1 → False := fun a b => b a.2
  have c692 : (v.x 21 1 ∧ v.l 1) → ¬ v.x 21 1 → False := fun a b => b a.1
  have c693 : (v.x 21 1 ∧ v.l 1) → ¬ v.l 1 → False := fun a b => b a.2
  have c694 : (v.x 29 1 ∧ ¬ v.l 1) → ¬ v.x 29 1 → False := fun a b => b a.1
  have c695 : (v.x 29 1 ∧ ¬ v.l 1) → v.l 1 → False := fun a b => a.2 b
  have c696 : ¬ (¬ v.t 1 ∧ v.l 1) → ¬ (¬ v.t 10 ∧ v.l 10) → ¬ (¬ v.t 16 ∧ v.l 16) → ¬ (¬ v.t 25 ∧ v.l 25) → ¬ (v.x 0 10 ∧ v.l 10) → ¬ v.x 2 13 → ¬ (v.x 3 1 ∧ v.l 1) → ¬ (v.x 6 1 ∧ v.l 1) → ¬ v.x 11 7 → ¬ (v.x 12 10 ∧ v.l 10) → ¬ (v.x 14 1 ∧ ¬ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ (v.x 1 25 ∧ (v.l 1 ↔ v.l 25)) → ¬ (v.x 1 28 ∧ ¬ v.l 1) → ¬ (v.x 4 25 ∧ ¬ v.l 25) → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (v.x 10 13 ∧ v.l 10) → ¬ (v.x 10 22 ∧ ¬ v.l 10) → ¬ (v.x 15 10 ∧ v.l 10) → ¬ v.x 17 13 → ¬ (v.x 18 1 ∧ v.l 1) → ¬ (v.x 21 1 ∧ v.l 1) → ¬ v.x 26 7 → ¬ (v.x 27 10 ∧ v.l 10) → ¬ (v.x 29 1 ∧ ¬ v.l 1) → False := h.path 1 10 (by decide) (by decide) true
  have c697 : (¬ v.t 0 ∧ ¬ v.l 0) → v.t 0 → False := fun a b => a.1 b
  have c698 : (¬ v.t 0 ∧ ¬ v.l 0) → v.l 0 → False := fun a b => a.2 b
  have c699 : (¬ v.t 15 ∧ ¬ v.l 15) → v.t 15 → False := fun a b => a.1 b
  have c700 : (¬ v.t 15 ∧ ¬ v.l 15) → v.l 15 → False := fun a b => a.2 b
  have c701 : (v.x 0 10 ∧ (v.l 0 ↔ v.l 10)) → ¬ v.x 0 10 → False := fun a b => b a.1
  have c702 : (v.x 0 10 ∧ (v.l 0 ↔ v.l 10)) → v.l 0 → ¬ v.l 10 → False := fun a b c => c (a.2.mp b)
  have c703 : (v.x 0 10 ∧ (v.l 0 ↔ v.l 10)) → ¬ v.l 0 → v.l 10 → False := fun a b c => b (a.2.mpr c)
  have c704 : (v.x 15 10 ∧ (v.l 15 ↔ v.l 10)) → ¬ v.x 15 10 → False := fun a b => b a.1
  have c705 : (v.x 15 10 ∧ (v.l 15 ↔ v.l 10)) → v.l 15 → ¬ v.l 10 → False := fun a b c => c (a.2.mp b)
  have c706 : (v.x 15 10 ∧ (v.l 15 ↔ v.l 10)) → ¬ v.l 15 → v.l 10 → False := fun a b c => b (a.2.mpr c)
  have c707 : ¬ (¬ v.t 0 ∧ ¬ v.l 0) → ¬ (¬ v.t 10 ∧ ¬ v.l 10) → ¬ (¬ v.t 15 ∧ ¬ v.l 15) → ¬ (¬ v.t 25 ∧ ¬ v.l 25) → ¬ (v.x 0 10 ∧ (v.l 0 ↔ v.l 10)) → ¬ v.x 2 13 → ¬ v.x 11 7 → ¬ (v.x 12 10 ∧ ¬ v.l 10) → ¬ v.x 14 1 → ¬ (v.x 1 25 ∧ v.l 25) → ¬ v.x 1 28 → ¬ (v.x 4 25 ∧ v.l 25) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ (v.x 10 22 ∧ v.l 10) → ¬ (v.x 15 10 ∧ (v.l 15 ↔ v.l 10)) → ¬ v.x 17 13 → ¬ v.x 26 7 → ¬ (v.x 27 10 ∧ ¬ v.l 10) → ¬ v.x 29 1 → False := h.path 0 10 (by decide) (by decide) false
  have c708 : (¬ v.t 0 ∧ v.l 0) → v.t 0 → False := fun a b => a.1 b
  have c709 : (¬ v.t 0 ∧ v.l 0) → ¬ v.l 0 → False := fun a b => b a.2
  have c710 : (¬ v.t 15 ∧ v.l 15) → v.t 15 → False := fun a b => a.1 b
  have c711 : (¬ v.t 15 ∧ v.l 15) → ¬ v.l 15 → False := fun a b => b a.2
  have c712 : ¬ (¬ v.t 0 ∧ v.l 0) → ¬ (¬ v.t 10 ∧ v.l 10) → ¬ (¬ v.t 15 ∧ v.l 15) → ¬ (¬ v.t 25 ∧ v.l 25) → ¬ (v.x 0 10 ∧ (v.l 0 ↔ v.l 10)) → ¬ v.x 2 13 → ¬ v.x 11 7 → ¬ (v.x 12 10 ∧ v.l 10) → ¬ v.x 14 1 → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ v.x 1 28 → ¬ (v.x 4 25 ∧ ¬ v.l 25) → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ (v.x 10 13 ∧ v.l 10) → ¬ (v.x 10 22 ∧ ¬ v.l 10) → ¬ (v.x 15 10 ∧ (v.l 15 ↔ v.l 10)) → ¬ v.x 17 13 → ¬ v.x 26 7 → ¬ (v.x 27 10 ∧ v.l 10) → ¬ v.x 29 1 → False := h.path 0 10 (by decide) (by decide) true
  have c714 : (¬ v.t 2 ∧ ¬ v.l 2) → v.l 2 → False := fun a b => a.2 b
  have c715 : (¬ v.t 17 ∧ ¬ v.l 17) → v.t 17 → False := fun a b => a.1 b
  have c716 : (¬ v.t 17 ∧ ¬ v.l 17) → v.l 17 → False := fun a b => a.2 b
  have c717 : (v.x 2 13 ∧ (v.l 2 ↔ v.l 13)) → ¬ v.x 2 13 → False := fun a b => b a.1
  have c718 : (v.x 2 13 ∧ (v.l 2 ↔ v.l 13)) → v.l 2 → ¬ v.l 13 → False := fun a b c => c (a.2.mp b)
  have c719 : (v.x 2 13 ∧ (v.l 2 ↔ v.l 13)) → ¬ v.l 2 → v.l 13 → False := fun a b c => b (a.2.mpr c)
  have c720 : (v.x 10 13 ∧ v.l 13) → ¬ v.x 10 13 → False := fun a b => b a.1
  have c721 : (v.x 10 13 ∧ v.l 13) → ¬ v.l 13 → False := fun a b => b a.2
  have c722 : (v.x 17 13 ∧ (v.l 17 ↔ v.l 13)) → ¬ v.x 17 13 → False := fun a b => b a.1
  have c723 : (v.x 17 13 ∧ (v.l 17 ↔ v.l 13)) → v.l 17 → ¬ v.l 13 → False := fun a b c => c (a.2.mp b)
  have c724 : (v.x 17 13 ∧ (v.l 17 ↔ v.l 13)) → ¬ v.l 17 → v.l 13 → False := fun a b c => b (a.2.mpr c)
  have c725 : ¬ (¬ v.t 2 ∧ ¬ v.l 2) → ¬ (¬ v.t 13 ∧ ¬ v.l 13) → ¬ (¬ v.t 17 ∧ ¬ v.l 17) → ¬ (¬ v.t 28 ∧ ¬ v.l 28) → ¬ v.x 0 10 → ¬ (v.x 2 13 ∧ (v.l 2 ↔ v.l 13)) → ¬ v.x 3 1 → ¬ v.x 6 1 → ¬ v.x 1 7 → ¬ v.x 1 25 → ¬ (v.x 1 28 ∧ ¬ v.l 28) → ¬ v.x 7 16 → ¬ (v.x 10 13 ∧ v.l 13) → ¬ v.x 15 10 → ¬ (v.x 17 13 ∧ (v.l 17 ↔ v.l 13)) → ¬ v.x 18 1 → ¬ v.x 21 1 → False := h.path 2 13 (by decide) (by decide) false
  have c727 : (¬ v.t 2 ∧ v.l 2) → ¬ v.l 2 → False := fun a b => b a.2
  have c729 : (¬ v.t 17 ∧ v.l 17) → ¬ v.l 17 → False := fun a b => b a.2
  have c730 : (v.x 10 13 ∧ ¬ v.l 13) → ¬ v.x 10 13 → False := fun a b => b a.1
  have c731 : (v.x 10 13 ∧ ¬ v.l 13) → v.l 13 → False := fun a b => a.2 b
  have c732 : ¬ (¬ v.t 2 ∧ v.l 2) → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (¬ v.t 17 ∧ v.l 17) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ v.x 0 10 → ¬ (v.x 2 13 ∧ (v.l 2 ↔ v.l 13)) → ¬ v.x 3 1 → ¬ v.x 6 1 → ¬ v.x 1 7 → ¬ v.x 1 25 → ¬ (v.x 1 28 ∧ v.l 28) → ¬ v.x 7 16 → ¬ (v.x 10 13 ∧ ¬ v.l 13) → ¬ v.x 15 10 → ¬ (v.x 17 13 ∧ (v.l 17 ↔ v.l 13)) → ¬ v.x 18 1 → ¬ v.x 21 1 → False := h.path 2 13 (by decide) (by decide) true
  have c733 : (v.x 1 25 ∧ ¬ v.l 1) → ¬ v.x 1 25 → False := fun a b => b a.1
  have c734 : (v.x 1 25 ∧ ¬ v.l 1) → v.l 1 → False := fun a b => a.2 b
  have c736 : (v.x 1 28 ∧ (v.l 1 ↔ v.l 28)) → v.l 1 → ¬ v.l 28 → False := fun a b c => c (a.2.mp b)
  have c737 : (v.x 1 28 ∧ (v.l 1 ↔ v.l 28)) → ¬ v.l 1 → v.l 28 → False := fun a b c => b (a.2.mpr c)
  have c738 : ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ (¬ v.t 13 ∧ ¬ v.l 13) → ¬ (¬ v.t 16 ∧ ¬ v.l 16) → ¬ (¬ v.t 28 ∧ ¬ v.l 28) → ¬ v.x 0 10 → ¬ (v.x 2 13 ∧ v.l 13) → ¬ (v.x 3 1 ∧ ¬ v.l 1) → ¬ (v.x 6 1 ∧ ¬ v.l 1) → ¬ (v.x 14 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (v.x 1 25 ∧ ¬ v.l 1) → ¬ (v.x 1 28 ∧ (v.l 1 ↔ v.l 28)) → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ (v.x 10 13 ∧ v.l 13) → ¬ v.x 15 10 → ¬ (v.x 17 13 ∧ v.l 13) → ¬ (v.x 18 1 ∧ ¬ v.l 1) → ¬ (v.x 21 1 ∧ ¬ v.l 1) → ¬ (v.x 29 1 ∧ v.l 1) → False := h.path 1 13 (by decide) (by decide) false
  have c739 : (v.x 1 25 ∧ v.l 1) → ¬ v.x 1 25 → False := fun a b => b a.1
  have c740 : (v.x 1 25 ∧ v.l 1) → ¬ v.l 1 → False := fun a b => b a.2
  have c741 : ¬ (¬ v.t 1 ∧ v.l 1) → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (¬ v.t 16 ∧ v.l 16) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ v.x 0 10 → ¬ (v.x 2 13 ∧ ¬ v.l 13) → ¬ (v.x 3 1 ∧ v.l 1) → ¬ (v.x 6 1 ∧ v.l 1) → ¬ (v.x 14 1 ∧ ¬ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ (v.x 1 25 ∧ v.l 1) → ¬ (v.x 1 28 ∧ (v.l 1 ↔ v.l 28)) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (v.x 10 13 ∧ ¬ v.l 13) → ¬ v.x 15 10 → ¬ (v.x 17 13 ∧ ¬ v.l 13) → ¬ (v.x 18 1 ∧ v.l 1) → ¬ (v.x 21 1 ∧ v.l 1) → ¬ (v.x 29 1 ∧ ¬ v.l 1) → False := h.path 1 13 (by decide) (by decide) true
  have c742 : (¬ v.t 3 ∧ ¬ v.l 3) → v.t 3 → False := fun a b => a.1 b
  have c743 : (¬ v.t 3 ∧ ¬ v.l 3) → v.l 3 → False := fun a b => a.2 b
  have c744 : (¬ v.t 18 ∧ ¬ v.l 18) → v.t 18 → False := fun a b => a.1 b
  have c745 : (¬ v.t 18 ∧ ¬ v.l 18) → v.l 18 → False := fun a b => a.2 b
  have c746 : (v.x 3 1 ∧ (v.l 3 ↔ v.l 1)) → ¬ v.x 3 1 → False := fun a b => b a.1
  have c747 : (v.x 3 1 ∧ (v.l 3 ↔ v.l 1)) → v.l 3 → ¬ v.l 1 → False := fun a b c => c (a.2.mp b)
  have c748 : (v.x 3 1 ∧ (v.l 3 ↔ v.l 1)) → ¬ v.l 3 → v.l 1 → False := fun a b c => b (a.2.mpr c)
  have c749 : (v.x 18 1 ∧ (v.l 18 ↔ v.l 1)) → ¬ v.x 18 1 → False := fun a b => b a.1
  have c750 : (v.x 18 1 ∧ (v.l 18 ↔ v.l 1)) → v.l 18 → ¬ v.l 1 → False := fun a b c => c (a.2.mp b)
  have c751 : (v.x 18 1 ∧ (v.l 18 ↔ v.l 1)) → ¬ v.l 18 → v.l 1 → False := fun a b c => b (a.2.mpr c)
  have c752 : ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ (¬ v.t 3 ∧ ¬ v.l 3) → ¬ (¬ v.t 16 ∧ ¬ v.l 16) → ¬ (¬ v.t 18 ∧ ¬ v.l 18) → ¬ v.x 2 13 → ¬ (v.x 3 1 ∧ (v.l 3 ↔ v.l 1)) → ¬ (v.x 6 1 ∧ v.l 1) → ¬ (v.x 14 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ (v.x 1 25 ∧ v.l 1) → ¬ (v.x 1 28 ∧ v.l 1) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ v.x 17 13 → ¬ (v.x 18 1 ∧ (v.l 18 ↔ v.l 1)) → ¬ (v.x 21 1 ∧ v.l 1) → ¬ (v.x 29 1 ∧ v.l 1) → False := h.path 1 3 (by decide) (by decide) false
  have c753 : (¬ v.t 3 ∧ v.l 3) → v.t 3 → False := fun a b => a.1 b
  have c754 : (¬ v.t 3 ∧ v.l 3) → ¬ v.l 3 → False := fun a b => b a.2
  have c755 : (¬ v.t 18 ∧ v.l 18) → v.t 18 → False := fun a b => a.1 b
  have c756 : (¬ v.t 18 ∧ v.l 18) → ¬ v.l 18 → False := fun a b => b a.2
  have c757 : ¬ (¬ v.t 1 ∧ v.l 1) → ¬ (¬ v.t 3 ∧ v.l 3) → ¬ (¬ v.t 16 ∧ v.l 16) → ¬ (¬ v.t 18 ∧ v.l 18) → ¬ v.x 2 13 → ¬ (v.x 3 1 ∧ (v.l 3 ↔ v.l 1)) → ¬ (v.x 6 1 ∧ ¬ v.l 1) → ¬ (v.x 14 1 ∧ ¬ v.l 1) → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (v.x 1 25 ∧ ¬ v.l 1) → ¬ (v.x 1 28 ∧ ¬ v.l 1) → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ v.x 17 13 → ¬ (v.x 18 1 ∧ (v.l 18 ↔ v.l 1)) → ¬ (v.x 21 1 ∧ ¬ v.l 1) → ¬ (v.x 29 1 ∧ ¬ v.l 1) → False := h.path 1 3 (by decide) (by decide) true
  have c758 : ¬ (¬ v.t 4 ∧ ¬ v.l 4) → ¬ (¬ v.t 13 ∧ ¬ v.l 13) → ¬ (¬ v.t 19 ∧ ¬ v.l 19) → ¬ (¬ v.t 28 ∧ ¬ v.l 28) → ¬ v.x 0 10 → ¬ (v.x 2 13 ∧ ¬ v.l 13) → ¬ v.x 6 1 → ¬ (v.x 8 4 ∧ ¬ v.l 4) → ¬ v.x 1 7 → ¬ v.x 1 25 → ¬ (v.x 1 28 ∧ ¬ v.l 28) → ¬ (v.x 4 25 ∧ ¬ v.l 4) → ¬ v.x 7 16 → ¬ (v.x 7 19 ∧ ¬ v.l 19) → ¬ (v.x 10 13 ∧ v.l 13) → ¬ v.x 15 10 → ¬ (v.x 17 13 ∧ ¬ v.l 13) → ¬ v.x 21 1 → ¬ (v.x 23 4 ∧ ¬ v.l 4) → False := h.path 4 13 (by decide) (by decide) false
  have c759 : ¬ (¬ v.t 4 ∧ v.l 4) → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (¬ v.t 19 ∧ v.l 19) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ v.x 0 10 → ¬ (v.x 2 13 ∧ v.l 13) → ¬ v.x 6 1 → ¬ (v.x 8 4 ∧ v.l 4) → ¬ v.x 1 7 → ¬ v.x 1 25 → ¬ (v.x 1 28 ∧ v.l 28) → ¬ (v.x 4 25 ∧ v.l 4) → ¬ v.x 7 16 → ¬ (v.x 7 19 ∧ v.l 19) → ¬ (v.x 10 13 ∧ ¬ v.l 13) → ¬ v.x 15 10 → ¬ (v.x 17 13 ∧ v.l 13) → ¬ v.x 21 1 → ¬ (v.x 23 4 ∧ v.l 4) → False := h.path 4 13 (by decide) (by decide) true
  have c760 : (v.x 12 10 ∧ v.l 12) → ¬ v.x 12 10 → False := fun a b => b a.1
  have c761 : (v.x 12 10 ∧ v.l 12) → ¬ v.l 12 → False := fun a b => b a.2
  have c762 : (v.x 27 10 ∧ v.l 27) → ¬ v.x 27 10 → False := fun a b => b a.1
  have c763 : (v.x 27 10 ∧ v.l 27) → ¬ v.l 27 → False := fun a b => b a.2
  have c764 : ¬ (¬ v.t 4 ∧ ¬ v.l 4) → ¬ (¬ v.t 12 ∧ ¬ v.l 12) → ¬ (¬ v.t 19 ∧ ¬ v.l 19) → ¬ (¬ v.t 27 ∧ ¬ v.l 27) → ¬ v.x 0 10 → ¬ v.x 6 1 → ¬ (v.x 8 4 ∧ ¬ v.l 4) → ¬ (v.x 12 10 ∧ v.l 12) → ¬ v.x 1 7 → ¬ v.x 1 25 → ¬ (v.x 4 25 ∧ ¬ v.l 4) → ¬ v.x 7 16 → ¬ (v.x 7 19 ∧ ¬ v.l 19) → ¬ v.x 10 13 → ¬ v.x 15 10 → ¬ v.x 21 1 → ¬ (v.x 23 4 ∧ ¬ v.l 4) → ¬ (v.x 27 10 ∧ v.l 27) → False := h.path 4 12 (by decide) (by decide) false
  have c765 : (v.x 12 10 ∧ ¬ v.l 12) → ¬ v.x 12 10 → False := fun a b => b a.1
  have c766 : (v.x 12 10 ∧ ¬ v.l 12) → v.l 12 → False := fun a b => a.2 b
  have c767 : (v.x 27 10 ∧ ¬ v.l 27) → ¬ v.x 27 10 → False := fun a b => b a.1
  have c768 : (v.x 27 10 ∧ ¬ v.l 27) → v.l 27 → False := fun a b => a.2 b
  have c769 : ¬ (¬ v.t 4 ∧ v.l 4) → ¬ (¬ v.t 12 ∧ v.l 12) → ¬ (¬ v.t 19 ∧ v.l 19) → ¬ (¬ v.t 27 ∧ v.l 27) → ¬ v.x 0 10 → ¬ v.x 6 1 → ¬ (v.x 8 4 ∧ v.l 4) → ¬ (v.x 12 10 ∧ ¬ v.l 12) → ¬ v.x 1 7 → ¬ v.x 1 25 → ¬ (v.x 4 25 ∧ v.l 4) → ¬ v.x 7 16 → ¬ (v.x 7 19 ∧ v.l 19) → ¬ v.x 10 13 → ¬ v.x 15 10 → ¬ v.x 21 1 → ¬ (v.x 23 4 ∧ v.l 4) → ¬ (v.x 27 10 ∧ ¬ v.l 27) → False := h.path 4 12 (by decide) (by decide) true
  have c770 : ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ (¬ v.t 4 ∧ ¬ v.l 4) → ¬ (¬ v.t 16 ∧ ¬ v.l 16) → ¬ (¬ v.t 19 ∧ ¬ v.l 19) → ¬ v.x 2 13 → ¬ (v.x 3 1 ∧ ¬ v.l 1) → ¬ (v.x 6 1 ∧ v.l 1) → ¬ (v.x 8 4 ∧ ¬ v.l 4) → ¬ (v.x 14 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ (v.x 1 25 ∧ v.l 1) → ¬ (v.x 1 28 ∧ v.l 1) → ¬ (v.x 4 25 ∧ ¬ v.l 4) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (v.x 7 19 ∧ ¬ v.l 19) → ¬ v.x 17 13 → ¬ (v.x 18 1 ∧ ¬ v.l 1) → ¬ (v.x 21 1 ∧ v.l 1) → ¬ (v.x 23 4 ∧ ¬ v.l 4) → ¬ (v.x 29 1 ∧ v.l 1) → False := h.path 1 4 (by decide) (by decide) false
  have c771 : ¬ (¬ v.t 1 ∧ v.l 1) → ¬ (¬ v.t 4 ∧ v.l 4) → ¬ (¬ v.t 16 ∧ v.l 16) → ¬ (¬ v.t 19 ∧ v.l 19) → ¬ v.x 2 13 → ¬ (v.x 3 1 ∧ v.l 1) → ¬ (v.x 6 1 ∧ ¬ v.l 1) → ¬ (v.x 8 4 ∧ v.l 4) → ¬ (v.x 14 1 ∧ ¬ v.l 1) → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (v.x 1 25 ∧ ¬ v.l 1) → ¬ (v.x 1 28 ∧ ¬ v.l 1) → ¬ (v.x 4 25 ∧ v.l 4) → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ (v.x 7 19 ∧ v.l 19) → ¬ v.x 17 13 → ¬ (v.x 18 1 ∧ v.l 1) → ¬ (v.x 21 1 ∧ ¬ v.l 1) → ¬ (v.x 23 4 ∧ v.l 4) → ¬ (v.x 29 1 ∧ ¬ v.l 1) → False := h.path 1 4 (by decide) (by decide) true
  have c772 : ¬ (¬ v.t 7 ∧ ¬ v.l 7) → ¬ (¬ v.t 13 ∧ ¬ v.l 13) → ¬ (¬ v.t 22 ∧ ¬ v.l 22) → ¬ (¬ v.t 28 ∧ ¬ v.l 28) → ¬ v.x 0 10 → ¬ (v.x 2 13 ∧ ¬ v.l 13) → ¬ (v.x 5 7 ∧ v.l 7) → ¬ v.x 8 4 → ¬ (v.x 9 7 ∧ ¬ v.l 7) → ¬ (v.x 11 7 ∧ ¬ v.l 7) → ¬ (v.x 1 7 ∧ v.l 7) → ¬ v.x 1 25 → ¬ (v.x 1 28 ∧ ¬ v.l 28) → ¬ v.x 4 25 → ¬ (v.x 7 10 ∧ ¬ v.l 7) → ¬ (v.x 7 16 ∧ v.l 7) → ¬ (v.x 7 19 ∧ v.l 7) → ¬ (v.x 10 13 ∧ v.l 13) → ¬ (v.x 10 22 ∧ ¬ v.l 22) → ¬ v.x 15 10 → ¬ (v.x 17 13 ∧ ¬ v.l 13) → ¬ (v.x 20 7 ∧ v.l 7) → ¬ v.x 23 4 → ¬ (v.x 24 7 ∧ ¬ v.l 7) → ¬ (v.x 26 7 ∧ ¬ v.l 7) → False := h.path 7 13 (by decide) (by decide) false
  have c773 : ¬ (¬ v.t 7 ∧ v.l 7) → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (¬ v.t 22 ∧ v.l 22) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ v.x 0 10 → ¬ (v.x 2 13 ∧ v.l 13) → ¬ (v.x 5 7 ∧ ¬ v.l 7) → ¬ v.x 8 4 → ¬ (v.x 9 7 ∧ v.l 7) → ¬ (v.x 11 7 ∧ v.l 7) → ¬ (v.x 1 7 ∧ ¬ v.l 7) → ¬ v.x 1 25 → ¬ (v.x 1 28 ∧ v.l 28) → ¬ v.x 4 25 → ¬ (v.x 7 10 ∧ v.l 7) → ¬ (v.x 7 16 ∧ ¬ v.l 7) → ¬ (v.x 7 19 ∧ ¬ v.l 7) → ¬ (v.x 10 13 ∧ ¬ v.l 13) → ¬ (v.x 10 22 ∧ v.l 22) → ¬ v.x 15 10 → ¬ (v.x 17 13 ∧ v.l 13) → ¬ (v.x 20 7 ∧ ¬ v.l 7) → ¬ v.x 23 4 → ¬ (v.x 24 7 ∧ v.l 7) → ¬ (v.x 26 7 ∧ v.l 7) → False := h.path 7 13 (by decide) (by decide) true
  have c774 : ¬ (¬ v.t 7 ∧ ¬ v.l 7) → ¬ (¬ v.t 12 ∧ ¬ v.l 12) → ¬ (¬ v.t 22 ∧ ¬ v.l 22) → ¬ (¬ v.t 27 ∧ ¬ v.l 27) → ¬ v.x 0 10 → ¬ (v.x 5 7 ∧ v.l 7) → ¬ v.x 8 4 → ¬ (v.x 9 7 ∧ ¬ v.l 7) → ¬ (v.x 11 7 ∧ ¬ v.l 7) → ¬ (v.x 12 10 ∧ v.l 12) → ¬ (v.x 1 7 ∧ v.l 7) → ¬ v.x 1 25 → ¬ v.x 4 25 → ¬ (v.x 7 10 ∧ ¬ v.l 7) → ¬ (v.x 7 16 ∧ v.l 7) → ¬ (v.x 7 19 ∧ v.l 7) → ¬ v.x 10 13 → ¬ (v.x 10 22 ∧ ¬ v.l 22) → ¬ v.x 15 10 → ¬ (v.x 20 7 ∧ v.l 7) → ¬ v.x 23 4 → ¬ (v.x 24 7 ∧ ¬ v.l 7) → ¬ (v.x 26 7 ∧ ¬ v.l 7) → ¬ (v.x 27 10 ∧ v.l 27) → False := h.path 7 12 (by decide) (by decide) false
  have c775 : ¬ (¬ v.t 7 ∧ v.l 7) → ¬ (¬ v.t 12 ∧ v.l 12) → ¬ (¬ v.t 22 ∧ v.l 22) → ¬ (¬ v.t 27 ∧ v.l 27) → ¬ v.x 0 10 → ¬ (v.x 5 7 ∧ ¬ v.l 7) → ¬ v.x 8 4 → ¬ (v.x 9 7 ∧ v.l 7) → ¬ (v.x 11 7 ∧ v.l 7) → ¬ (v.x 12 10 ∧ ¬ v.l 12) → ¬ (v.x 1 7 ∧ ¬ v.l 7) → ¬ v.x 1 25 → ¬ v.x 4 25 → ¬ (v.x 7 10 ∧ v.l 7) → ¬ (v.x 7 16 ∧ ¬ v.l 7) → ¬ (v.x 7 19 ∧ ¬ v.l 7) → ¬ v.x 10 13 → ¬ (v.x 10 22 ∧ v.l 22) → ¬ v.x 15 10 → ¬ (v.x 20 7 ∧ ¬ v.l 7) → ¬ v.x 23 4 → ¬ (v.x 24 7 ∧ v.l 7) → ¬ (v.x 26 7 ∧ v.l 7) → ¬ (v.x 27 10 ∧ ¬ v.l 27) → False := h.path 7 12 (by decide) (by decide) true
  have c776 : (v.x 1 7 ∧ (v.l 1 ↔ v.l 7)) → ¬ v.x 1 7 → False := fun a b => b a.1
  have c779 : (v.x 7 16 ∧ (v.l 7 ↔ v.l 16)) → ¬ v.x 7 16 → False := fun a b => b a.1
  have c780 : (v.x 7 16 ∧ (v.l 7 ↔ v.l 16)) → v.l 7 → ¬ v.l 16 → False := fun a b c => c (a.2.mp b)
  have c781 : (v.x 7 16 ∧ (v.l 7 ↔ v.l 16)) → ¬ v.l 7 → v.l 16 → False := fun a b c => b (a.2.mpr c)
  have c782 : ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ (¬ v.t 7 ∧ ¬ v.l 7) → ¬ (¬ v.t 16 ∧ ¬ v.l 16) → ¬ (¬ v.t 22 ∧ ¬ v.l 22) → ¬ v.x 2 13 → ¬ (v.x 3 1 ∧ ¬ v.l 1) → ¬ (v.x 5 7 ∧ v.l 7) → ¬ (v.x 6 1 ∧ ¬ v.l 1) → ¬ v.x 8 4 → ¬ (v.x 9 7 ∧ ¬ v.l 7) → ¬ (v.x 11 7 ∧ ¬ v.l 7) → ¬ (v.x 14 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ (v.l 1 ↔ v.l 7)) → ¬ (v.x 1 25 ∧ v.l 1) → ¬ (v.x 1 28 ∧ v.l 1) → ¬ v.x 4 25 → ¬ (v.x 7 10 ∧ ¬ v.l 7) → ¬ (v.x 7 16 ∧ (v.l 7 ↔ v.l 16)) → ¬ (v.x 7 19 ∧ v.l 7) → ¬ (v.x 10 22 ∧ ¬ v.l 22) → ¬ v.x 17 13 → ¬ (v.x 18 1 ∧ ¬ v.l 1) → ¬ (v.x 20 7 ∧ v.l 7) → ¬ (v.x 21 1 ∧ ¬ v.l 1) → ¬ v.x 23 4 → ¬ (v.x 24 7 ∧ ¬ v.l 7) → ¬ (v.x 26 7 ∧ ¬ v.l 7) → ¬ (v.x 29 1 ∧ v.l 1) → False := h.path 1 7 (by decide) (by decide) false
  have c783 : ¬ (¬ v.t 1 ∧ v.l 1) → ¬ (¬ v.t 7 ∧ v.l 7) → ¬ (¬ v.t 16 ∧ v.l 16) → ¬ (¬ v.t 22 ∧ v.l 22) → ¬ v.x 2 13 → ¬ (v.x 3 1 ∧ v.l 1) → ¬ (v.x 5 7 ∧ ¬ v.l 7) → ¬ (v.x 6 1 ∧ v.l 1) → ¬ v.x 8 4 → ¬ (v.x 9 7 ∧ v.l 7) → ¬ (v.x 11 7 ∧ v.l 7) → ¬ (v.x 14 1 ∧ ¬ v.l 1) → ¬ (v.x 1 7 ∧ (v.l 1 ↔ v.l 7)) → ¬ (v.x 1 25 ∧ ¬ v.l 1) → ¬ (v.x 1 28 ∧ ¬ v.l 1) → ¬ v.x 4 25 → ¬ (v.x 7 10 ∧ v.l 7) → ¬ (v.x 7 16 ∧ (v.l 7 ↔ v.l 16)) → ¬ (v.x 7 19 ∧ ¬ v.l 7) → ¬ (v.x 10 22 ∧ v.l 22) → ¬ v.x 17 13 → ¬ (v.x 18 1 ∧ v.l 1) → ¬ (v.x 20 7 ∧ ¬ v.l 7) → ¬ (v.x 21 1 ∧ v.l 1) → ¬ v.x 23 4 → ¬ (v.x 24 7 ∧ v.l 7) → ¬ (v.x 26 7 ∧ v.l 7) → ¬ (v.x 29 1 ∧ ¬ v.l 1) → False := h.path 1 7 (by decide) (by decide) true
  have c784 : (¬ v.t 6 ∧ ¬ v.l 6) → v.t 6 → False := fun a b => a.1 b
  have c785 : (¬ v.t 6 ∧ ¬ v.l 6) → v.l 6 → False := fun a b => a.2 b
  have c786 : (¬ v.t 21 ∧ ¬ v.l 21) → v.t 21 → False := fun a b => a.1 b
  have c787 : (¬ v.t 21 ∧ ¬ v.l 21) → v.l 21 → False := fun a b => a.2 b
  have c788 : (v.x 6 1 ∧ (v.l 6 ↔ v.l 1)) → ¬ v.x 6 1 → False := fun a b => b a.1
  have c789 : (v.x 6 1 ∧ (v.l 6 ↔ v.l 1)) → v.l 6 → ¬ v.l 1 → False := fun a b c => c (a.2.mp b)
  have c790 : (v.x 6 1 ∧ (v.l 6 ↔ v.l 1)) → ¬ v.l 6 → v.l 1 → False := fun a b c => b (a.2.mpr c)
  have c791 : (v.x 21 1 ∧ (v.l 21 ↔ v.l 1)) → ¬ v.x 21 1 → False := fun a b => b a.1
  have c792 : (v.x 21 1 ∧ (v.l 21 ↔ v.l 1)) → v.l 21 → ¬ v.l 1 → False := fun a b c => c (a.2.mp b)
  have c793 : (v.x 21 1 ∧ (v.l 21 ↔ v.l 1)) → ¬ v.l 21 → v.l 1 → False := fun a b c => b (a.2.mpr c)
  have c794 : ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ (¬ v.t 6 ∧ ¬ v.l 6) → ¬ (¬ v.t 16 ∧ ¬ v.l 16) → ¬ (¬ v.t 21 ∧ ¬ v.l 21) → ¬ v.x 2 13 → ¬ (v.x 3 1 ∧ ¬ v.l 1) → ¬ v.x 5 7 → ¬ (v.x 6 1 ∧ (v.l 6 ↔ v.l 1)) → ¬ v.x 8 4 → ¬ (v.x 14 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ (v.x 1 25 ∧ v.l 1) → ¬ (v.x 1 28 ∧ v.l 1) → ¬ v.x 4 25 → ¬ (v.x 7 16 ∧ v.l 16) → ¬ v.x 7 19 → ¬ v.x 17 13 → ¬ (v.x 18 1 ∧ ¬ v.l 1) → ¬ v.x 20 7 → ¬ (v.x 21 1 ∧ (v.l 21 ↔ v.l 1)) → ¬ v.x 23 4 → ¬ (v.x 29 1 ∧ v.l 1) → False := h.path 1 6 (by decide) (by decide) false
  have c795 : (¬ v.t 6 ∧ v.l 6) → v.t 6 → False := fun a b => a.1 b
  have c796 : (¬ v.t 6 ∧ v.l 6) → ¬ v.l 6 → False := fun a b => b a.2
  have c797 : (¬ v.t 21 ∧ v.l 21) → v.t 21 → False := fun a b => a.1 b
  have c798 : (¬ v.t 21 ∧ v.l 21) → ¬ v.l 21 → False := fun a b => b a.2
  have c799 : ¬ (¬ v.t 1 ∧ v.l 1) → ¬ (¬ v.t 6 ∧ v.l 6) → ¬ (¬ v.t 16 ∧ v.l 16) → ¬ (¬ v.t 21 ∧ v.l 21) → ¬ v.x 2 13 → ¬ (v.x 3 1 ∧ v.l 1) → ¬ v.x 5 7 → ¬ (v.x 6 1 ∧ (v.l 6 ↔ v.l 1)) → ¬ v.x 8 4 → ¬ (v.x 14 1 ∧ ¬ v.l 1) → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (v.x 1 25 ∧ ¬ v.l 1) → ¬ (v.x 1 28 ∧ ¬ v.l 1) → ¬ v.x 4 25 → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ v.x 7 19 → ¬ v.x 17 13 → ¬ (v.x 18 1 ∧ v.l 1) → ¬ v.x 20 7 → ¬ (v.x 21 1 ∧ (v.l 21 ↔ v.l 1)) → ¬ v.x 23 4 → ¬ (v.x 29 1 ∧ ¬ v.l 1) → False := h.path 1 6 (by decide) (by decide) true
  have c800 : (¬ v.t 9 ∧ ¬ v.l 9) → v.t 9 → False := fun a b => a.1 b
  have c801 : (¬ v.t 9 ∧ ¬ v.l 9) → v.l 9 → False := fun a b => a.2 b
  have c802 : (¬ v.t 24 ∧ ¬ v.l 24) → v.t 24 → False := fun a b => a.1 b
  have c803 : (¬ v.t 24 ∧ ¬ v.l 24) → v.l 24 → False := fun a b => a.2 b
  have c804 : (v.x 9 7 ∧ (v.l 9 ↔ v.l 7)) → ¬ v.x 9 7 → False := fun a b => b a.1
  have c805 : (v.x 9 7 ∧ (v.l 9 ↔ v.l 7)) → v.l 9 → ¬ v.l 7 → False := fun a b c => c (a.2.mp b)
  have c806 : (v.x 9 7 ∧ (v.l 9 ↔ v.l 7)) → ¬ v.l 9 → v.l 7 → False := fun a b c => b (a.2.mpr c)
  have c807 : (v.x 24 7 ∧ (v.l 24 ↔ v.l 7)) → ¬ v.x 24 7 → False := fun a b => b a.1
  have c808 : (v.x 24 7 ∧ (v.l 24 ↔ v.l 7)) → v.l 24 → ¬ v.l 7 → False := fun a b c => c (a.2.mp b)
  have c809 : (v.x 24 7 ∧ (v.l 24 ↔ v.l 7)) → ¬ v.l 24 → v.l 7 → False := fun a b c => b (a.2.mpr c)
  have c810 : ¬ (¬ v.t 7 ∧ ¬ v.l 7) → ¬ (¬ v.t 9 ∧ ¬ v.l 9) → ¬ (¬ v.t 22 ∧ ¬ v.l 22) → ¬ (¬ v.t 24 ∧ ¬ v.l 24) → ¬ (v.x 5 7 ∧ v.l 7) → ¬ v.x 8 4 → ¬ (v.x 9 7 ∧ (v.l 9 ↔ v.l 7)) → ¬ (v.x 11 7 ∧ v.l 7) → ¬ (v.x 1 7 ∧ v.l 7) → ¬ (v.x 7 10 ∧ v.l 7) → ¬ (v.x 7 16 ∧ v.l 7) → ¬ (v.x 7 19 ∧ v.l 7) → ¬ (v.x 10 22 ∧ v.l 22) → ¬ (v.x 20 7 ∧ v.l 7) → ¬ v.x 23 4 → ¬ (v.x 24 7 ∧ (v.l 24 ↔ v.l 7)) → ¬ (v.x 26 7 ∧ v.l 7) → False := h.path 7 9 (by decide) (by decide) false
  have c811 : (¬ v.t 9 ∧ v.l 9) → v.t 9 → False := fun a b => a.1 b
  have c812 : (¬ v.t 9 ∧ v.l 9) → ¬ v.l 9 → False := fun a b => b a.2
  have c813 : (¬ v.t 24 ∧ v.l 24) → v.t 24 → False := fun a b => a.1 b
  have c814 : (¬ v.t 24 ∧ v.l 24) → ¬ v.l 24 → False := fun a b => b a.2
  have c815 : ¬ (¬ v.t 7 ∧ v.l 7) → ¬ (¬ v.t 9 ∧ v.l 9) → ¬ (¬ v.t 22 ∧ v.l 22) → ¬ (¬ v.t 24 ∧ v.l 24) → ¬ (v.x 5 7 ∧ ¬ v.l 7) → ¬ v.x 8 4 → ¬ (v.x 9 7 ∧ (v.l 9 ↔ v.l 7)) → ¬ (v.x 11 7 ∧ ¬ v.l 7) → ¬ (v.x 1 7 ∧ ¬ v.l 7) → ¬ (v.x 7 10 ∧ ¬ v.l 7) → ¬ (v.x 7 16 ∧ ¬ v.l 7) → ¬ (v.x 7 19 ∧ ¬ v.l 7) → ¬ (v.x 10 22 ∧ ¬ v.l 22) → ¬ (v.x 20 7 ∧ ¬ v.l 7) → ¬ v.x 23 4 → ¬ (v.x 24 7 ∧ (v.l 24 ↔ v.l 7)) → ¬ (v.x 26 7 ∧ ¬ v.l 7) → False := h.path 7 9 (by decide) (by decide) true
  have c816 : (¬ v.t 11 ∧ ¬ v.l 11) → v.t 11 → False := fun a b => a.1 b
  have c817 : (¬ v.t 11 ∧ ¬ v.l 11) → v.l 11 → False := fun a b => a.2 b
  have c818 : (¬ v.t 26 ∧ ¬ v.l 26) → v.t 26 → False := fun a b => a.1 b
  have c819 : (¬ v.t 26 ∧ ¬ v.l 26) → v.l 26 → False := fun a b => a.2 b
  have c820 : (v.x 11 7 ∧ (v.l 11 ↔ v.l 7)) → ¬ v.x 11 7 → False := fun a b => b a.1
  have c821 : (v.x 11 7 ∧ (v.l 11 ↔ v.l 7)) → v.l 11 → ¬ v.l 7 → False := fun a b c => c (a.2.mp b)
  have c822 : (v.x 11 7 ∧ (v.l 11 ↔ v.l 7)) → ¬ v.l 11 → v.l 7 → False := fun a b c => b (a.2.mpr c)
  have c823 : (v.x 26 7 ∧ (v.l 26 ↔ v.l 7)) → ¬ v.x 26 7 → False := fun a b => b a.1
  have c824 : (v.x 26 7 ∧ (v.l 26 ↔ v.l 7)) → v.l 26 → ¬ v.l 7 → False := fun a b c => c (a.2.mp b)
  have c825 : (v.x 26 7 ∧ (v.l 26 ↔ v.l 7)) → ¬ v.l 26 → v.l 7 → False := fun a b c => b (a.2.mpr c)
  have c826 : ¬ (¬ v.t 7 ∧ ¬ v.l 7) → ¬ (¬ v.t 11 ∧ ¬ v.l 11) → ¬ (¬ v.t 22 ∧ ¬ v.l 22) → ¬ (¬ v.t 26 ∧ ¬ v.l 26) → ¬ v.x 0 10 → ¬ (v.x 5 7 ∧ v.l 7) → ¬ v.x 8 4 → ¬ (v.x 9 7 ∧ ¬ v.l 7) → ¬ (v.x 11 7 ∧ (v.l 11 ↔ v.l 7)) → ¬ v.x 12 10 → ¬ (v.x 1 7 ∧ v.l 7) → ¬ v.x 1 25 → ¬ v.x 4 25 → ¬ (v.x 7 10 ∧ ¬ v.l 7) → ¬ (v.x 7 16 ∧ v.l 7) → ¬ (v.x 7 19 ∧ v.l 7) → ¬ v.x 10 13 → ¬ (v.x 10 22 ∧ ¬ v.l 22) → ¬ v.x 15 10 → ¬ (v.x 20 7 ∧ v.l 7) → ¬ v.x 23 4 → ¬ (v.x 24 7 ∧ ¬ v.l 7) → ¬ (v.x 26 7 ∧ (v.l 26 ↔ v.l 7)) → ¬ v.x 27 10 → False := h.path 7 11 (by decide) (by decide) false
  have c827 : (¬ v.t 11 ∧ v.l 11) → v.t 11 → False := fun a b => a.1 b
  have c828 : (¬ v.t 11 ∧ v.l 11) → ¬ v.l 11 → False := fun a b => b a.2
  have c829 : (¬ v.t 26 ∧ v.l 26) → v.t 26 → False := fun a b => a.1 b
  have c830 : (¬ v.t 26 ∧ v.l 26) → ¬ v.l 26 → False := fun a b => b a.2
  have c831 : ¬ (¬ v.t 7 ∧ v.l 7) → ¬ (¬ v.t 11 ∧ v.l 11) → ¬ (¬ v.t 22 ∧ v.l 22) → ¬ (¬ v.t 26 ∧ v.l 26) → ¬ v.x 0 10 → ¬ (v.x 5 7 ∧ ¬ v.l 7) → ¬ v.x 8 4 → ¬ (v.x 9 7 ∧ v.l 7) → ¬ (v.x 11 7 ∧ (v.l 11 ↔ v.l 7)) → ¬ v.x 12 10 → ¬ (v.x 1 7 ∧ ¬ v.l 7) → ¬ v.x 1 25 → ¬ v.x 4 25 → ¬ (v.x 7 10 ∧ v.l 7) → ¬ (v.x 7 16 ∧ ¬ v.l 7) → ¬ (v.x 7 19 ∧ ¬ v.l 7) → ¬ v.x 10 13 → ¬ (v.x 10 22 ∧ v.l 22) → ¬ v.x 15 10 → ¬ (v.x 20 7 ∧ ¬ v.l 7) → ¬ v.x 23 4 → ¬ (v.x 24 7 ∧ v.l 7) → ¬ (v.x 26 7 ∧ (v.l 26 ↔ v.l 7)) → ¬ v.x 27 10 → False := h.path 7 11 (by decide) (by decide) true
  have c834 : v.x 27 10 → ¬ (¬ v.t 28 ∧ ¬ v.l 28) → ¬ (¬ v.t 13 ∧ ¬ v.l 13) → ¬ (v.x 2 13 ∧ v.l 13) → ¬ (v.x 17 13 ∧ v.l 13) → ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ (¬ v.t 16 ∧ ¬ v.l 16) → ¬ (v.x 3 1 ∧ ¬ v.l 1) → ¬ (v.x 6 1 ∧ ¬ v.l 1) → ¬ (v.x 14 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ (v.x 18 1 ∧ ¬ v.l 1) → ¬ (v.x 21 1 ∧ ¬ v.l 1) → ¬ (v.x 29 1 ∧ v.l 1) → ¬ (v.x 10 13 ∧ v.l 13) → ¬ (v.x 1 25 ∧ ¬ v.l 1) → ¬ (v.x 1 28 ∧ (v.l 1 ↔ v.l 28)) → False := fun y28 z182 z181 z189 z191 z192 z193 z194 z195 z196 z197 z200 z201 z202 z203 z224 z229 z230 =>
    c738 z192 z181 z193 z182 (fun w => c6 w y28) z189 z194 z195 z196 z197 z229 z230 z200 z224 (fun w => c103 w y28) z191 z201 z202 z203
  have c835 : v.x 6 1 → ¬ v.g 13 → v.t 13 → False := fun y5 z103 y43 =>
    c436 (fun w => c165 w (fun w => c26 y5 w)) (fun w => c196 w (fun w => c32 y5 w)) (obtainBit (fun w => c424 y43 (fun w => c194 w (fun w => c29 y5 w)) z103 w))
  have c836 : ¬ v.t 14 → v.g 14 → ¬ v.t 17 → v.t 2 → ¬ v.t 15 → v.t 0 → v.t 10 → False := fun z44 y104 z47 y32 z45 y30 y40 =>
    let y59 : v.t 29 := obtainBit (fun w => c436 z44 w y104)
    let y29 : v.x 29 1 := obtainBit (fun w => c196 y59 w)
    let z33 : ¬ v.t 3 := (fun w => c124 w (fun w => c16 w y29))
    let z48 : ¬ v.t 18 := (fun w => c173 w (fun w => c105 w y29))
    let z93 : ¬ v.g 3 := (fun w => c249 z33 z48 w)
    let y16 : v.x 7 16 := obtainBit (fun w => c169 (obtainBit (fun w => c221 (obtainBit (fun w => c121 y29 w)) w (obtainBit (fun w => c203 y30 z45 (fun w => c440 z44 y59 y104 w) w)) (obtainBit (fun w => c237 y32 z47 w z93)))) w)
    let z39 : ¬ v.t 9 := (fun w => c147 w (fun w => c38 w y16))
    let z54 : ¬ v.t 24 := (fun w => c185 w (fun w => c92 y16 w))
    c187 (obtainBit (fun w => c373 y40 w (fun w => c352 z39 z54 (fun w => c351 z39 z54 w) w) (fun w => c385 (fun w => c157 w (fun w => c45 w y16)) (fun w => c190 w (fun w => c93 y16 w)) w))) (fun w => c76 w y29) (fun w => c128 w (fun w => c271 w (fun w => c175 w (fun w => c90 y16 w)) (fun w => c250 z33 z48 z93 w) (fun w => c283 (fun w => c130 w (fun w => c21 w y16)) (fun w => c177 w (fun w => c91 y16 w)) w)))
  have c837 : v.g 14 → v.t 10 → ¬ v.t 15 → v.t 0 → ¬ v.t 17 → v.t 2 → False := fun y104 y40 z45 y30 z47 y32 =>
    let y44 : v.t 14 := obtainBit (fun w => c836 w y104 z47 y32 z45 y30 y40)
    let y10 : v.x 14 1 := obtainBit (fun w => c165 y44 w)
    let z33 : ¬ v.t 3 := (fun w => c124 w (fun w => c10 w y10))
    let z48 : ¬ v.t 18 := (fun w => c173 w (fun w => c58 y10 w))
    let z93 : ¬ v.g 3 := (fun w => c249 z33 z48 w)
    let y16 : v.x 7 16 := obtainBit (fun w => c169 (obtainBit (fun w => c221 (obtainBit (fun w => c115 y10 w)) w (obtainBit (fun w => c203 y30 z45 (fun w => c442 y44 (fun w => c196 w (fun w => c60 y10 w)) y104 w) w)) (obtainBit (fun w => c237 y32 z47 w z93)))) w)
    let z39 : ¬ v.t 9 := (fun w => c147 w (fun w => c38 w y16))
    let z54 : ¬ v.t 24 := (fun w => c185 w (fun w => c92 y16 w))
    c187 (obtainBit (fun w => c373 y40 w (fun w => c352 z39 z54 (fun w => c351 z39 z54 w) w) (fun w => c385 (fun w => c157 w (fun w => c45 w y16)) (fun w => c190 w (fun w => c93 y16 w)) w))) (fun w => c56 y10 w) (fun w => c128 w (fun w => c271 w (fun w => c175 w (fun w => c90 y16 w)) (fun w => c250 z33 z48 z93 w) (fun w => c283 (fun w => c130 w (fun w => c21 w y16)) (fun w => c177 w (fun w => c91 y16 w)) w)))
  have c838 : ¬ v.x 15 10 → ¬ (¬ v.t 28 ∧ ¬ v.l 28) → v.t 2 → v.t 13 → ¬ v.t 17 → ¬ (v.x 2 13 ∧ v.l 13) → ¬ (v.x 17 13 ∧ v.l 13) → ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ (¬ v.t 16 ∧ ¬ v.l 16) → ¬ (v.x 3 1 ∧ ¬ v.l 1) → ¬ (v.x 6 1 ∧ ¬ v.l 1) → ¬ (v.x 14 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ (v.x 18 1 ∧ ¬ v.l 1) → ¬ (v.x 21 1 ∧ ¬ v.l 1) → ¬ (v.x 29 1 ∧ v.l 1) → ¬ (v.x 10 13 ∧ v.l 13) → ¬ (v.x 1 25 ∧ ¬ v.l 1) → ¬ (v.x 1 28 ∧ (v.l 1 ↔ v.l 28)) → False := fun z20 z182 y32 y43 z47 z189 z191 z192 z193 z194 z195 z196 z197 z200 z201 z202 z203 z224 z229 z230 =>
    let z181 : ¬ (¬ v.t 13 ∧ ¬ v.l 13) := (fun w => c623 w y43)
    let y1 : v.x 0 10 := obtainBit (fun w => c738 z192 z181 z193 z182 w z189 z194 z195 z196 z197 z229 z230 z200 z224 z20 z191 z201 z202 z203)
    let y40 : v.t 10 := obtainBit (fun w => c150 y1 w)
    let z42 : ¬ v.t 12 := (fun w => c159 w (fun w => c1 y1 w))
    let z57 : ¬ v.t 27 := (fun w => c192 w (fun w => c834 w z182 z181 z189 z191 z192 z193 z194 z195 z196 z197 z200 z201 z202 z203 z224 z229 z230))
    let z45 : ¬ v.t 15 := (fun w => c167 w z20)
    let y30 : v.t 0 := obtainBit (fun w => c111 y1 w)
    let z104 : ¬ v.g 14 := (fun w => c837 w y40 z45 y30 z47 y32)
    let y13 : v.x 1 28 := obtainBit (fun w => c194 (obtainBit (fun w => c424 y43 w (fun w => c403 z42 z57 (fun w => c402 z42 z57 w) w) z104)) w)
    let z33 : ¬ v.t 3 := (fun w => c124 w (fun w => c13 w y13))
    let z48 : ¬ v.t 18 := (fun w => c173 w (fun w => c77 y13 w))
    let z93 : ¬ v.g 3 := (fun w => c249 z33 z48 w)
    let y16 : v.x 7 16 := obtainBit (fun w => c169 (obtainBit (fun w => c221 (obtainBit (fun w => c118 y13 w)) w (obtainBit (fun w => c203 y30 z45 (fun w => c437 (fun w => c165 w (fun w => c57 w y13)) (fun w => c196 w (fun w => c79 y13 w)) z104 w) w)) (obtainBit (fun w => c237 y32 z47 w z93)))) w)
    let z39 : ¬ v.t 9 := (fun w => c147 w (fun w => c38 w y16))
    let z54 : ¬ v.t 24 := (fun w => c185 w (fun w => c92 y16 w))
    c187 (obtainBit (fun w => c373 y40 w (fun w => c352 z39 z54 (fun w => c351 z39 z54 w) w) (fun w => c385 (fun w => c157 w (fun w => c45 w y16)) (fun w => c190 w (fun w => c93 y16 w)) w))) (fun w => c72 w y13) (fun w => c128 w (fun w => c271 w (fun w => c175 w (fun w => c90 y16 w)) (fun w => c250 z33 z48 z93 w) (fun w => c283 (fun w => c130 w (fun w => c21 w y16)) (fun w => c177 w (fun w => c91 y16 w)) w)))
  have c839 : ¬ v.g 14 → v.t 10 → v.t 15 → ¬ v.t 0 → ¬ v.t 17 → v.t 2 → v.t 13 → ¬ v.g 13 → False := fun z104 y40 y45 z30 z47 y32 y43 z103 =>
    let y13 : v.x 1 28 := obtainBit (fun w => c194 (obtainBit (fun w => c424 y43 w z103 z104)) w)
    let z33 : ¬ v.t 3 := (fun w => c124 w (fun w => c13 w y13))
    let z48 : ¬ v.t 18 := (fun w => c173 w (fun w => c77 y13 w))
    let z93 : ¬ v.g 3 := (fun w => c249 z33 z48 w)
    let y16 : v.x 7 16 := obtainBit (fun w => c169 (obtainBit (fun w => c221 (obtainBit (fun w => c118 y13 w)) w (obtainBit (fun w => c201 z30 y45 (fun w => c437 (fun w => c165 w (fun w => c57 w y13)) (fun w => c196 w (fun w => c79 y13 w)) z104 w) w)) (obtainBit (fun w => c237 y32 z47 w z93)))) w)
    let z39 : ¬ v.t 9 := (fun w => c147 w (fun w => c38 w y16))
    let z54 : ¬ v.t 24 := (fun w => c185 w (fun w => c92 y16 w))
    c187 (obtainBit (fun w => c373 y40 w (fun w => c352 z39 z54 (fun w => c351 z39 z54 w) w) (fun w => c385 (fun w => c157 w (fun w => c45 w y16)) (fun w => c190 w (fun w => c93 y16 w)) w))) (fun w => c72 w y13) (fun w => c128 w (fun w => c271 w (fun w => c175 w (fun w => c90 y16 w)) (fun w => c250 z33 z48 z93 w) (fun w => c283 (fun w => c130 w (fun w => c21 w y16)) (fun w => c177 w (fun w => c91 y16 w)) w)))
  have c840 : ¬ v.t 29 → v.t 10 → ¬ v.t 17 → v.t 2 → v.t 15 → ¬ v.t 0 → v.g 14 → False := fun z59 y40 z47 y32 y45 z30 y104 =>
    let y44 : v.t 14 := obtainBit (fun w => c436 w z59 y104)
    let y10 : v.x 14 1 := obtainBit (fun w => c165 y44 w)
    let z33 : ¬ v.t 3 := (fun w => c124 w (fun w => c10 w y10))
    let z48 : ¬ v.t 18 := (fun w => c173 w (fun w => c58 y10 w))
    let z93 : ¬ v.g 3 := (fun w => c249 z33 z48 w)
    let y16 : v.x 7 16 := obtainBit (fun w => c169 (obtainBit (fun w => c221 (obtainBit (fun w => c115 y10 w)) w (obtainBit (fun w => c201 z30 y45 (fun w => c442 y44 z59 y104 w) w)) (obtainBit (fun w => c237 y32 z47 w z93)))) w)
    let z39 : ¬ v.t 9 := (fun w => c147 w (fun w => c38 w y16))
    let z54 : ¬ v.t 24 := (fun w => c185 w (fun w => c92 y16 w))
    c187 (obtainBit (fun w => c373 y40 w (fun w => c352 z39 z54 (fun w => c351 z39 z54 w) w) (fun w => c385 (fun w => c157 w (fun w => c45 w y16)) (fun w => c190 w (fun w => c93 y16 w)) w))) (fun w => c56 y10 w) (fun w => c128 w (fun w => c271 w (fun w => c175 w (fun w => c90 y16 w)) (fun w => c250 z33 z48 z93 w) (fun w => c283 (fun w => c130 w (fun w => c21 w y16)) (fun w => c177 w (fun w => c91 y16 w)) w)))
  have c841 : ¬ (¬ v.t 28 ∧ ¬ v.l 28) → ¬ (v.x 2 13 ∧ v.l 13) → v.t 2 → v.t 13 → ¬ v.t 17 → ¬ (v.x 17 13 ∧ v.l 13) → ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ (¬ v.t 16 ∧ ¬ v.l 16) → ¬ (v.x 3 1 ∧ ¬ v.l 1) → ¬ (v.x 6 1 ∧ ¬ v.l 1) → ¬ (v.x 14 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ (v.x 18 1 ∧ ¬ v.l 1) → ¬ (v.x 21 1 ∧ ¬ v.l 1) → ¬ (v.x 29 1 ∧ v.l 1) → ¬ (v.x 10 13 ∧ v.l 13) → ¬ (v.x 1 25 ∧ ¬ v.l 1) → ¬ (v.x 1 28 ∧ (v.l 1 ↔ v.l 28)) → False := fun z182 z189 y32 y43 z47 z191 z192 z193 z194 z195 z196 z197 z200 z201 z202 z203 z224 z229 z230 =>
    let y20 : v.x 15 10 := obtainBit (fun w => c838 w z182 y32 y43 z47 z189 z191 z192 z193 z194 z195 z196 z197 z200 z201 z202 z203 z224 z229 z230)
    let y40 : v.t 10 := obtainBit (fun w => c155 y20 w)
    let y45 : v.t 15 := obtainBit (fun w => c168 y20 w)
    let z30 : ¬ v.t 0 := (fun w => c110 w (fun w => c5 w y20))
    let z42 : ¬ v.t 12 := (fun w => c159 w (fun w => c53 w y20))
    let z57 : ¬ v.t 27 := (fun w => c192 w (fun w => c834 w z182 (fun w => c623 w y43) z189 z191 z192 z193 z194 z195 z196 z197 z200 z201 z202 z203 z224 z229 z230))
    let y104 : v.g 14 := obtainBit (fun w => c839 w y40 y45 z30 z47 y32 y43 (fun w => c403 z42 z57 (fun w => c402 z42 z57 w) w))
    let y59 : v.t 29 := obtainBit (fun w => c840 w y40 z47 y32 y45 z30 y104)
    let y29 : v.x 29 1 := obtainBit (fun w => c196 y59 w)
    let z33 : ¬ v.t 3 := (fun w => c124 w (fun w => c16 w y29))
    let z48 : ¬ v.t 18 := (fun w => c173 w (fun w => c105 w y29))
    let z93 : ¬ v.g 3 := (fun w => c249 z33 z48 w)
    let y16 : v.x 7 16 := obtainBit (fun w => c169 (obtainBit (fun w => c221 (obtainBit (fun w => c121 y29 w)) w (obtainBit (fun w => c201 z30 y45 (fun w => c440 (fun w => c165 w (fun w => c60 w y29)) y59 y104 w) w)) (obtainBit (fun w => c237 y32 z47 w z93)))) w)
    let z39 : ¬ v.t 9 := (fun w => c147 w (fun w => c38 w y16))
    let z54 : ¬ v.t 24 := (fun w => c185 w (fun w => c92 y16 w))
    c187 (obtainBit (fun w => c373 y40 w (fun w => c352 z39 z54 (fun w => c351 z39 z54 w) w) (fun w => c385 (fun w => c157 w (fun w => c45 w y16)) (fun w => c190 w (fun w => c93 y16 w)) w))) (fun w => c76 w y29) (fun w => c128 w (fun w => c271 w (fun w => c175 w (fun w => c90 y16 w)) (fun w => c250 z33 z48 z93 w) (fun w => c283 (fun w => c130 w (fun w => c21 w y16)) (fun w => c177 w (fun w => c91 y16 w)) w)))
  have c842 : ¬ v.t 10 → ¬ (v.x 2 13 ∧ ¬ v.l 13) → ¬ (v.x 17 13 ∧ ¬ v.l 13) → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ (¬ v.t 1 ∧ v.l 1) → ¬ (¬ v.t 16 ∧ v.l 16) → ¬ (v.x 3 1 ∧ v.l 1) → ¬ (v.x 6 1 ∧ v.l 1) → ¬ (v.x 14 1 ∧ ¬ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (v.x 18 1 ∧ v.l 1) → ¬ (v.x 21 1 ∧ v.l 1) → ¬ (v.x 29 1 ∧ ¬ v.l 1) → ¬ (v.x 10 13 ∧ ¬ v.l 13) → ¬ (v.x 1 28 ∧ (v.l 1 ↔ v.l 28)) → ¬ (v.x 1 25 ∧ v.l 1) → False := fun z40 z183 z186 z187 z188 z204 z205 z206 z207 z208 z209 z211 z212 z213 z214 z228 z230 z231 =>
    c741 z204 z187 z205 z188 (fun w => c150 w z40) z183 z206 z207 z208 z209 z231 z230 z211 z228 (fun w => c155 w z40) z186 z212 z213 z214
  have c843 : v.x 7 16 → ¬ v.t 25 → v.t 10 → ¬ v.t 11 → ¬ v.g 9 → False := fun y16 z55 y40 z41 z99 =>
    c385 z41 (fun w => c190 w (fun w => c93 y16 w)) (obtainBit (fun w => c373 y40 z55 (fun w => c352 (fun w => c147 w (fun w => c38 w y16)) (fun w => c185 w (fun w => c92 y16 w)) z99 w) w))
  have c844 : v.x 10 22 → ¬ (v.x 2 13 ∧ ¬ v.l 13) → ¬ (v.x 17 13 ∧ ¬ v.l 13) → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ (¬ v.t 1 ∧ v.l 1) → ¬ (¬ v.t 16 ∧ v.l 16) → ¬ (v.x 3 1 ∧ v.l 1) → ¬ (v.x 6 1 ∧ v.l 1) → ¬ (v.x 14 1 ∧ ¬ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (v.x 18 1 ∧ v.l 1) → ¬ (v.x 21 1 ∧ v.l 1) → ¬ (v.x 29 1 ∧ ¬ v.l 1) → ¬ (v.x 10 13 ∧ ¬ v.l 13) → ¬ (v.x 1 28 ∧ (v.l 1 ↔ v.l 28)) → ¬ (v.x 1 25 ∧ v.l 1) → False := fun y19 z183 z186 z187 z188 z204 z205 z206 z207 z208 z209 z211 z212 z213 z214 z228 z230 z231 =>
    c741 z204 z187 z205 z188 (fun w => c4 w y19) z183 z206 z207 z208 z209 z231 z230 z211 z228 (fun w => c101 y19 w) z186 z212 z213 z214
  have c845 : v.x 29 1 → ¬ v.g 5 → ¬ v.t 19 → ¬ v.t 22 → v.t 7 → ¬ v.t 6 → ¬ v.g 6 → False := fun y29 z95 z49 z52 y37 z36 z96 =>
    let z33 : ¬ v.t 3 := (fun w => c124 w (fun w => c16 w y29))
    let z48 : ¬ v.t 18 := (fun w => c173 w (fun w => c105 w y29))
    let z34 : ¬ v.t 4 := (fun w => c271 w z49 (fun w => c250 z33 z48 (fun w => c249 z33 z48 w) w) z95)
    c334 (fun w => c145 w (fun w => c127 w z34)) (fun w => c183 w (fun w => c129 w z34)) (obtainBit (fun w => c322 y37 z52 (fun w => c301 z36 (fun w => c179 w (fun w => c108 w y29)) z96 w) w))
  have c846 : v.x 24 7 → ¬ v.t 22 → ¬ v.t 6 → v.g 14 → False := fun y26 z52 z36 y104 =>
    let z49 : ¬ v.t 19 := (fun w => c175 w (fun w => c95 w y26))
    let z35 : ¬ v.t 5 := (fun w => c130 w (fun w => c24 w y26))
    let z50 : ¬ v.t 20 := (fun w => c177 w (fun w => c106 w y26))
    let z95 : ¬ v.g 5 := (fun w => c283 z35 z50 w)
    let y37 : v.t 7 := obtainBit (fun w => c143 y26 w)
    let z96 : ¬ v.g 6 := (fun w => c284 z35 z50 z95 w)
    let y10 : v.x 14 1 := obtainBit (fun w => c165 (obtainBit (fun w => c436 w (fun w => c196 w (fun w => c845 w z95 z49 z52 y37 z36 z96)) y104)) w)
    let z33 : ¬ v.t 3 := (fun w => c124 w (fun w => c10 w y10))
    let z48 : ¬ v.t 18 := (fun w => c173 w (fun w => c58 y10 w))
    let z34 : ¬ v.t 4 := (fun w => c271 w z49 (fun w => c250 z33 z48 (fun w => c249 z33 z48 w) w) z95)
    c334 (fun w => c145 w (fun w => c127 w z34)) (fun w => c183 w (fun w => c129 w z34)) (obtainBit (fun w => c322 y37 z52 (fun w => c301 z36 (fun w => c179 w (fun w => c59 y10 w)) z96 w) w))
  have c847 : v.x 14 1 → ¬ v.g 9 → ¬ v.t 24 → v.t 10 → ¬ v.t 22 → ¬ v.g 8 → ¬ v.t 6 → ¬ v.x 4 25 → False := fun y10 z99 z54 y40 z52 z98 z36 z14 =>
    let z51 : ¬ v.t 21 := (fun w => c179 w (fun w => c59 y10 w))
    let z37 : ¬ v.t 7 := (fun w => c322 w z52 (fun w => c301 z36 z51 (fun w => c300 z36 z51 w) w) z98)
    c385 (fun w => c157 w (fun w => c137 w z37)) (fun w => c190 w (fun w => c144 w z37)) (obtainBit (fun w => c373 y40 (fun w => c187 w (fun w => c56 y10 w) z14) (fun w => c352 (fun w => c147 w (fun w => c136 w z37)) z54 z99 w) w))
  have c848 : ¬ v.t 4 → v.t 10 → ¬ v.t 22 → ¬ v.t 6 → v.g 14 → False := fun z34 y40 z52 z36 y104 =>
    let z38 : ¬ v.t 8 := (fun w => c145 w (fun w => c127 w z34))
    let z53 : ¬ v.t 23 := (fun w => c183 w (fun w => c129 w z34))
    let z98 : ¬ v.g 8 := (fun w => c334 z38 z53 w)
    let z99 : ¬ v.g 9 := (fun w => c335 z38 z53 z98 w)
    let z54 : ¬ v.t 24 := (fun w => c185 w (fun w => c846 w z52 z36 y104))
    let z14 : ¬ v.x 4 25 := (fun w => c128 w z34)
    let y29 : v.x 29 1 := obtainBit (fun w => c196 (obtainBit (fun w => c436 (fun w => c165 w (fun w => c847 w z99 z54 y40 z52 z98 z36 z14)) w y104)) w)
    let z51 : ¬ v.t 21 := (fun w => c179 w (fun w => c108 w y29))
    let z37 : ¬ v.t 7 := (fun w => c322 w z52 (fun w => c301 z36 z51 (fun w => c300 z36 z51 w) w) z98)
    c385 (fun w => c157 w (fun w => c137 w z37)) (fun w => c190 w (fun w => c144 w z37)) (obtainBit (fun w => c373 y40 (fun w => c187 w (fun w => c76 w y29) z14) (fun w => c352 (fun w => c147 w (fun w => c136 w z37)) z54 z99 w) w))
  have c849 : ¬ v.t 7 → ¬ v.g 4 → v.t 4 → False := fun z37 z94 y34 =>
    c130 (obtainBit (fun w => c283 w (fun w => c177 w (fun w => c142 w z37)) (obtainBit (fun w => c271 y34 (fun w => c175 w (fun w => c141 w z37)) z94 w)))) (fun w => c135 w z37)
  have c850 : v.x 4 25 → v.g 8 → False := fun y14 y98 =>
    c334 (fun w => c145 w (fun w => c33 w y14)) (fun w => c183 w (fun w => c80 y14 w)) y98
  have c851 : v.x 11 7 → v.g 5 → False := fun y8 y95 =>
    c283 (fun w => c130 w (fun w => c18 w y8)) (fun w => c177 w (fun w => c47 y8 w)) y95
  have c852 : v.x 5 7 → ¬ v.t 11 → ¬ v.t 25 → v.t 10 → ¬ v.t 24 → ¬ v.g 9 → False := fun y4 z41 z55 y40 z54 z99 =>
    c385 z41 (fun w => c190 w (fun w => c25 y4 w)) (obtainBit (fun w => c373 y40 z55 (fun w => c352 (fun w => c147 w (fun w => c17 y4 w)) z54 z99 w) w))
  have c853 : v.g 5 → ¬ v.g 9 → ¬ v.t 25 → ¬ v.t 24 → v.t 10 → False := fun y95 z99 z55 z54 y40 =>
    let z41 : ¬ v.t 11 := (fun w => c157 w (fun w => c851 w y95))
    let y23 : v.x 20 7 := obtainBit (fun w => c177 (obtainBit (fun w => c283 (fun w => c130 w (fun w => c852 w z41 z55 y40 z54 z99)) w y95)) w)
    c385 z41 (fun w => c190 w (fun w => c107 y23 w)) (obtainBit (fun w => c373 y40 z55 (fun w => c352 (fun w => c147 w (fun w => c40 w y23)) z54 z99 w) w))
  have c854 : ¬ v.g 9 → v.x 29 1 → ¬ v.t 24 → v.t 10 → ¬ v.t 22 → v.t 7 → ¬ v.t 6 → False := fun z99 y29 z54 y40 z52 y37 z36 =>
    let z51 : ¬ v.t 21 := (fun w => c179 w (fun w => c108 w y29))
    let z96 : ¬ v.g 6 := (fun w => c300 z36 z51 w)
    let z55 : ¬ v.t 25 := (fun w => c187 w (fun w => c76 w y29) (fun w => c850 w (obtainBit (fun w => c322 y37 z52 (fun w => c301 z36 z51 z96 w) w))))
    let y17 : v.x 7 19 := obtainBit (fun w => c175 (obtainBit (fun w => c845 y29 (fun w => c853 w z99 z55 z54 y40) w z52 y37 z36 z96)) w)
    c385 (fun w => c157 w (fun w => c46 w y17)) (fun w => c190 w (fun w => c96 y17 w)) (obtainBit (fun w => c373 y40 z55 (fun w => c352 (fun w => c147 w (fun w => c39 w y17)) z54 z99 w) w))
  have c855 : v.x 29 1 → v.t 10 → ¬ v.t 24 → ¬ v.t 22 → ¬ v.t 6 → v.t 4 → False := fun y29 y40 z54 z52 z36 y34 =>
    let z33 : ¬ v.t 3 := (fun w => c124 w (fun w => c16 w y29))
    let z48 : ¬ v.t 18 := (fun w => c173 w (fun w => c105 w y29))
    let z94 : ¬ v.g 4 := (fun w => c250 z33 z48 (fun w => c249 z33 z48 w) w)
    let y7 : v.x 9 7 := obtainBit (fun w => c147 (obtainBit (fun w => c351 w z54 (obtainBit (fun w => c854 w y29 z54 y40 z52 (obtainBit (fun w => c849 w z94 y34)) z36)))) w)
    c283 (fun w => c130 w (fun w => c17 w y7)) (fun w => c177 w (fun w => c40 y7 w)) (obtainBit (fun w => c271 y34 (fun w => c175 w (fun w => c39 y7 w)) z94 w))
  have c856 : v.t 9 → v.g 10 → ¬ v.g 4 → ¬ v.t 25 → ¬ v.t 24 → v.t 10 → v.t 4 → False := fun y39 y100 z94 z55 z54 y40 y34 =>
    c271 y34 (fun w => c175 w (fun w => c39 (obtainBit (fun w => c147 y39 w)) w)) z94 (fun w => c853 w (fun w => c357 y39 z54 w y100) z55 z54 y40)
  have c857 : v.g 10 → ¬ v.t 24 → ¬ v.g 4 → ¬ v.t 25 → v.t 10 → v.t 4 → False := fun y100 z54 z94 z55 y40 y34 =>
    let z39 : ¬ v.t 9 := (fun w => c856 w y100 z94 z55 z54 y40 y34)
    c352 z39 z54 (fun w => c351 z39 z54 w) y100
  have c858 : v.x 7 19 → v.g 11 → False := fun y17 y101 =>
    c385 (fun w => c157 w (fun w => c46 w y17)) (fun w => c190 w (fun w => c96 y17 w)) y101
  have c859 : v.g 14 → ¬ v.l 28 → ¬ (¬ v.t 1 ∧ v.l 1) → ¬ (¬ v.t 16 ∧ v.l 16) → ¬ (v.x 3 1 ∧ v.l 1) → ¬ (v.x 6 1 ∧ v.l 1) → ¬ (v.x 14 1 ∧ ¬ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (v.x 18 1 ∧ v.l 1) → ¬ (v.x 21 1 ∧ v.l 1) → ¬ (v.x 29 1 ∧ ¬ v.l 1) → ¬ (v.x 10 13 ∧ ¬ v.l 13) → ¬ (v.x 1 28 ∧ (v.l 1 ↔ v.l 28)) → ¬ (v.x 1 25 ∧ v.l 1) → ¬ (v.x 17 13 ∧ ¬ v.l 13) → v.t 13 → ¬ v.t 28 → False := fun y104 z88 z204 z205 z206 z207 z208 z209 z211 z212 z213 z214 z228 z230 z231 z186 y43 z58 =>
    let z103 : ¬ v.g 13 := (fun w => c425 y43 z58 w y104)
    let z183 : ¬ (v.x 2 13 ∧ ¬ v.l 13) := (fun w => c628 w (obtainBit (fun w => c429 w z88 z103)))
    let z187 : ¬ (¬ v.t 13 ∧ v.l 13) := (fun w => c637 w y43)
    let z188 : ¬ (¬ v.t 28 ∧ v.l 28) := (fun w => c640 w z88)
    let z52 : ¬ v.t 22 := (fun w => c181 w (fun w => c844 w z183 z186 z187 z188 z204 z205 z206 z207 z208 z209 z211 z212 z213 z214 z228 z230 z231))
    let z36 : ¬ v.t 6 := (fun w => c132 w (fun w => c835 w z103 y43))
    let z54 : ¬ v.t 24 := (fun w => c185 w (fun w => c846 w z52 z36 y104))
    let y40 : v.t 10 := obtainBit (fun w => c842 w z183 z186 z187 z188 z204 z205 z206 z207 z208 z209 z211 z212 z213 z214 z228 z230 z231)
    let y34 : v.t 4 := obtainBit (fun w => c848 w y40 z52 z36 y104)
    let y10 : v.x 14 1 := obtainBit (fun w => c165 (obtainBit (fun w => c436 w (fun w => c196 w (fun w => c855 w y40 z54 z52 z36 y34)) y104)) w)
    let z33 : ¬ v.t 3 := (fun w => c124 w (fun w => c10 w y10))
    let z48 : ¬ v.t 18 := (fun w => c173 w (fun w => c58 y10 w))
    let z94 : ¬ v.g 4 := (fun w => c250 z33 z48 (fun w => c249 z33 z48 w) w)
    let z51 : ¬ v.t 21 := (fun w => c179 w (fun w => c59 y10 w))
    let z55 : ¬ v.t 25 := (fun w => c187 w (fun w => c56 y10 w) (fun w => c850 w (obtainBit (fun w => c322 (obtainBit (fun w => c849 w z94 y34)) z52 (fun w => c301 z36 z51 (fun w => c300 z36 z51 w) w) w))))
    let y101 : v.g 11 := obtainBit (fun w => c373 y40 z55 (fun w => c857 w z54 z94 z55 y40 y34) w)
    let y95 : v.g 5 := obtainBit (fun w => c271 y34 (fun w => c175 w (fun w => c858 w y101)) z94 w)
    c42 (obtainBit (fun w => c147 (obtainBit (fun w => c351 w z54 (obtainBit (fun w => c853 y95 w z55 z54 y40)))) w)) (obtainBit (fun w => c190 (obtainBit (fun w => c385 (fun w => c157 w (fun w => c851 w y95)) w y101)) w))
  have c860 : v.x 1 25 → v.g 4 → False := fun y12 y94 =>
    let z33 : ¬ v.t 3 := (fun w => c124 w (fun w => c12 w y12))
    let z48 : ¬ v.t 18 := (fun w => c173 w (fun w => c74 y12 w))
    c250 z33 z48 (fun w => c249 z33 z48 w) y94
  have c861 : v.x 4 25 → v.g 9 → False := fun y14 y99 =>
    let z38 : ¬ v.t 8 := (fun w => c145 w (fun w => c33 w y14))
    let z53 : ¬ v.t 23 := (fun w => c183 w (fun w => c80 y14 w))
    c335 z38 z53 (fun w => c334 z38 z53 w) y99
  have c862 : v.x 26 7 → v.g 9 → False := fun y27 y99 =>
    c351 (fun w => c147 w (fun w => c42 w y27)) (fun w => c185 w (fun w => c109 w y27)) y99
  have c863 : ¬ v.t 10 → ¬ v.g 12 → v.g 13 → False := fun z40 z102 y103 =>
    c403 (fun w => c159 w (fun w => c151 w z40)) (fun w => c192 w (fun w => c156 w z40)) z102 y103
  have c864 : ¬ v.t 4 → v.g 9 → False := fun z34 y99 =>
    let z38 : ¬ v.t 8 := (fun w => c145 w (fun w => c127 w z34))
    let z53 : ¬ v.t 23 := (fun w => c183 w (fun w => c129 w z34))
    c335 z38 z53 (fun w => c334 z38 z53 w) y99
  have c865 : v.t 9 → v.t 10 → v.g 9 → False := fun y39 y40 y99 =>
    let y7 : v.x 9 7 := obtainBit (fun w => c147 y39 w)
    c187 (obtainBit (fun w => c373 y40 w (fun w => c357 y39 (fun w => c185 w (fun w => c41 y7 w)) y99 w) (fun w => c385 (fun w => c157 w (fun w => c35 y7 w)) (fun w => c190 w (fun w => c862 w y99)) w))) (fun w => c860 w (obtainBit (fun w => c271 (obtainBit (fun w => c864 w y99)) (fun w => c175 w (fun w => c39 y7 w)) w (fun w => c283 (fun w => c130 w (fun w => c17 w y7)) (fun w => c177 w (fun w => c40 y7 w)) w)))) (fun w => c861 w y99)
  have c866 : v.t 10 → v.g 9 → False := fun y40 y99 =>
    let z39 : ¬ v.t 9 := (fun w => c865 w y40 y99)
    let y54 : v.t 24 := obtainBit (fun w => c351 z39 w y99)
    let y26 : v.x 24 7 := obtainBit (fun w => c185 y54 w)
    c187 (obtainBit (fun w => c373 y40 w (fun w => c355 z39 y54 y99 w) (fun w => c385 (fun w => c157 w (fun w => c48 w y26)) (fun w => c190 w (fun w => c862 w y99)) w))) (fun w => c860 w (obtainBit (fun w => c271 (obtainBit (fun w => c864 w y99)) (fun w => c175 w (fun w => c95 w y26)) w (fun w => c283 (fun w => c130 w (fun w => c24 w y26)) (fun w => c177 w (fun w => c106 w y26)) w)))) (fun w => c861 w y99)
  have c867 : ¬ v.t 10 → v.g 13 → False := fun z40 y103 =>
    let z42 : ¬ v.t 12 := (fun w => c159 w (fun w => c151 w z40))
    let z57 : ¬ v.t 27 := (fun w => c192 w (fun w => c156 w z40))
    c403 z42 z57 (fun w => c402 z42 z57 w) y103
  have c868 : v.t 24 → ¬ v.t 9 → v.t 25 → v.t 10 → False := fun y54 z39 y55 y40 =>
    let y26 : v.x 24 7 := obtainBit (fun w => c185 y54 w)
    c385 (fun w => c157 w (fun w => c48 w y26)) (fun w => c190 w (fun w => c109 y26 w)) (obtainBit (fun w => c376 y40 y55 (obtainBit (fun w => c354 z39 y54 (fun w => c866 y40 w) w)) w))
  have c877 : v.x 10 22 → ¬ v.g 12 → v.g 13 → False := fun y19 z102 y103 =>
    c403 (fun w => c159 w (fun w => c52 w y19)) (fun w => c192 w (fun w => c102 y19 w)) z102 y103
  have c878 : v.l 19 → ¬ v.l 7 → ¬ (¬ v.t 4 ∧ ¬ v.l 4) → ¬ v.x 21 1 → ¬ (¬ v.t 7 ∧ ¬ v.l 7) → ¬ (v.x 9 7 ∧ ¬ v.l 7) → ¬ (v.x 11 7 ∧ ¬ v.l 7) → ¬ (v.x 1 7 ∧ ¬ v.l 7) → ¬ (v.x 4 25 ∧ v.l 4) → ¬ (v.x 7 10 ∧ ¬ v.l 7) → ¬ (v.x 7 16 ∧ ¬ v.l 7) → ¬ (v.x 10 22 ∧ ¬ v.l 22) → ¬ (v.x 24 7 ∧ ¬ v.l 7) → ¬ (v.x 26 7 ∧ ¬ v.l 7) → ¬ v.x 6 1 → ¬ v.g 4 → False := fun y79 z67 z105 z24 z106 z111 z112 z113 z114 z115 z116 z118 z121 z122 z5 z94 =>
    let z36 : ¬ v.t 6 := (fun w => c132 w z5)
    let z51 : ¬ v.t 21 := (fun w => c179 w z24)
    let z64 : ¬ v.l 4 := (fun w => c282 w y79 z94)
    c490 z105 z106 (fun w => c458 w y79) (fun w => c460 w (obtainBit (fun w => c327 z67 w (fun w => c301 z36 z51 (fun w => c300 z36 z51 w) w)))) (fun w => c462 w z67) z5 (fun w => c464 w z64) z111 z112 z113 z114 z115 z116 (fun w => c479 w z67 y79) z118 (fun w => c483 w z67) z24 (fun w => c485 w z64) z121 z122
  have c879 : ¬ v.l 8 → ¬ v.x 7 10 → ¬ v.x 10 22 → ¬ v.x 24 7 → ¬ (¬ v.t 4 ∧ v.l 4) → ¬ v.x 1 7 → ¬ v.x 21 1 → ¬ (v.x 4 25 ∧ ¬ v.l 4) → ¬ v.x 11 7 → ¬ v.x 6 1 → ¬ v.x 7 16 → ¬ v.x 9 7 → ¬ v.x 26 7 → ¬ v.g 4 → ¬ (¬ v.t 4 ∧ ¬ v.l 4) → ¬ (v.x 4 25 ∧ v.l 4) → v.t 7 → False := fun z68 z15 z19 z26 z123 z11 z24 z132 z8 z5 z16 z7 z27 z94 z105 z114 y37 =>
    let z36 : ¬ v.t 6 := (fun w => c132 w z5)
    let z51 : ¬ v.t 21 := (fun w => c179 w z24)
    let y98 : v.g 8 := obtainBit (fun w => c322 y37 (fun w => c181 w z19) (fun w => c301 z36 z51 (fun w => c300 z36 z51 w) w) w)
    let z79 : ¬ v.l 19 := (fun w => c878 w (fun w => c332 y98 w y37 z68) z105 z24 (fun w => c455 w y37) (fun w => c465 w z7) (fun w => c467 w z8) (fun w => c469 w z11) z114 (fun w => c473 w z15) (fun w => c475 w z16) (fun w => c480 w z19) (fun w => c486 w z26) (fun w => c488 w z27) z5 z94)
    let z83 : ¬ v.l 23 := (fun w => c346 z68 w y98)
    let y64 : v.l 4 := obtainBit (fun w => c276 w z79 z94)
    c593 z123 (fun w => c588 w z68) (fun w => c496 w z79) (fun w => c590 w z83) z5 (fun w => c580 w z68 y64) z7 z8 z11 z132 z15 z16 (fun w => c592 w z79) z19 z24 (fun w => c585 w z83 y64) z26 z27
  have c880 : v.l 4 → ¬ (v.x 7 10 ∧ v.l 7) → ¬ v.x 21 1 → ¬ (¬ v.t 7 ∧ v.l 7) → ¬ (v.x 9 7 ∧ v.l 7) → ¬ (v.x 11 7 ∧ v.l 7) → ¬ (v.x 1 7 ∧ v.l 7) → ¬ (v.x 4 25 ∧ ¬ v.l 4) → ¬ (¬ v.t 4 ∧ v.l 4) → ¬ (v.x 7 16 ∧ v.l 7) → ¬ (v.x 10 22 ∧ v.l 22) → ¬ v.x 6 1 → ¬ (v.x 24 7 ∧ v.l 7) → ¬ (v.x 26 7 ∧ v.l 7) → v.l 7 → ¬ v.g 4 → False := fun y64 z133 z24 z124 z129 z130 z131 z132 z123 z134 z135 z5 z138 z139 y67 z94 =>
    let z79 : ¬ v.l 19 := (fun w => c282 y64 w z94)
    let z36 : ¬ v.t 6 := (fun w => c132 w z5)
    let z51 : ¬ v.t 21 := (fun w => c179 w z24)
    c525 z123 z124 (fun w => c496 w z79) (fun w => c498 w (fun w => c333 y67 w (fun w => c301 z36 z51 (fun w => c300 z36 z51 w) w))) (fun w => c500 w y67) z5 (fun w => c502 w y64) z129 z130 z131 z132 z133 z134 (fun w => c478 w y67 z79) z135 (fun w => c518 w y67) z24 (fun w => c520 w y64) z138 z139
  have c881 : ¬ v.x 7 10 → ¬ v.x 7 16 → ¬ v.x 24 7 → ¬ (¬ v.t 4 ∧ ¬ v.l 4) → ¬ v.x 1 7 → ¬ v.x 21 1 → ¬ (v.x 4 25 ∧ v.l 4) → ¬ v.x 11 7 → ¬ v.x 6 1 → ¬ v.x 9 7 → ¬ v.x 26 7 → ¬ v.x 10 22 → ¬ v.g 4 → ¬ (v.x 4 25 ∧ ¬ v.l 4) → ¬ (¬ v.t 4 ∧ v.l 4) → v.t 7 → False := fun z15 z16 z26 z105 z11 z24 z114 z8 z5 z7 z27 z19 z94 z132 z123 y37 =>
    let y68 : v.l 8 := obtainBit (fun w => c879 w z15 z19 z26 z123 z11 z24 z132 z8 z5 z16 z7 z27 z94 z105 z114 y37)
    let z36 : ¬ v.t 6 := (fun w => c132 w z5)
    let z51 : ¬ v.t 21 := (fun w => c179 w z24)
    let y98 : v.g 8 := obtainBit (fun w => c322 y37 (fun w => c181 w z19) (fun w => c301 z36 z51 (fun w => c300 z36 z51 w) w) w)
    let z64 : ¬ v.l 4 := (fun w => c880 w (fun w => c511 w z15) z24 (fun w => c493 w y37) (fun w => c503 w z7) (fun w => c505 w z8) (fun w => c507 w z11) z132 z123 (fun w => c513 w z16) (fun w => c515 w z19) z5 (fun w => c521 w z26) (fun w => c523 w z27) (obtainBit (fun w => c328 y98 w y37 y68)) z94)
    let y79 : v.l 19 := obtainBit (fun w => c276 z64 w z94)
    let y83 : v.l 23 := obtainBit (fun w => c348 y68 w y98)
    c586 z105 (fun w => c575 w y68) (fun w => c458 w y79) (fun w => c577 w y83) z5 (fun w => c579 w y68 z64) z7 z8 z11 z114 z15 z16 (fun w => c582 w y79) z19 z24 (fun w => c584 w y83 z64) z26 z27
  have c882 : v.x 7 10 → ¬ v.g 12 → v.g 13 → False := fun y15 z102 y103 =>
    c403 (fun w => c159 w (fun w => c50 w y15)) (fun w => c192 w (fun w => c89 y15 w)) z102 y103
  have c883 : v.x 7 16 → ¬ v.g 4 → v.t 4 → False := fun y16 z94 y34 =>
    c283 (fun w => c130 w (fun w => c21 w y16)) (fun w => c177 w (fun w => c91 y16 w)) (obtainBit (fun w => c271 y34 (fun w => c175 w (fun w => c90 y16 w)) z94 w))
  have c884 : ¬ v.x 26 7 → ¬ v.x 24 7 → v.t 25 → ¬ v.x 7 16 → ¬ (¬ v.t 4 ∧ ¬ v.l 4) → ¬ v.x 1 7 → ¬ v.x 21 1 → ¬ (v.x 4 25 ∧ v.l 4) → ¬ v.x 7 10 → ¬ v.x 6 1 → ¬ v.x 11 7 → v.t 10 → ¬ v.x 10 22 → ¬ v.g 4 → ¬ (v.x 4 25 ∧ ¬ v.l 4) → ¬ (¬ v.t 4 ∧ v.l 4) → v.t 7 → False := fun z27 z26 y55 z16 z105 z11 z24 z114 z15 z5 z8 y40 z19 z94 z132 z123 y37 =>
    c376 y40 y55 (obtainBit (fun w => c356 (obtainBit (fun w => c148 (obtainBit (fun w => c881 z15 z16 z26 z105 z11 z24 z114 z8 z5 w z27 z19 z94 z132 z123 y37)) w)) (fun w => c185 w z26) (fun w => c866 y40 w) w)) (fun w => c385 (fun w => c157 w z8) (fun w => c190 w z27) w)
  have c885 : v.x 26 7 → ¬ v.g 4 → v.t 4 → False := fun y27 z94 y34 =>
    c283 (fun w => c130 w (fun w => c25 w y27)) (fun w => c177 w (fun w => c107 w y27)) (obtainBit (fun w => c271 y34 (fun w => c175 w (fun w => c96 w y27)) z94 w))
  have c886 : v.x 11 7 → ¬ v.g 4 → v.t 4 → False := fun y8 z94 y34 =>
    c283 (fun w => c130 w (fun w => c18 w y8)) (fun w => c177 w (fun w => c47 y8 w)) (obtainBit (fun w => c271 y34 (fun w => c175 w (fun w => c46 y8 w)) z94 w))
  have c887 : v.x 1 25 → v.t 4 → v.g 13 → False := fun y12 y34 y103 =>
    let z33 : ¬ v.t 3 := (fun w => c124 w (fun w => c12 w y12))
    let z48 : ¬ v.t 18 := (fun w => c173 w (fun w => c74 y12 w))
    let z94 : ¬ v.g 4 := (fun w => c250 z33 z48 (fun w => c249 z33 z48 w) w)
    let z27 : ¬ v.x 26 7 := (fun w => c885 w z94 y34)
    let z14 : ¬ v.x 4 25 := (fun w => c73 y12 w)
    let z8 : ¬ v.x 11 7 := (fun w => c886 w z94 y34)
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z56 : ¬ v.t 26 := (fun w => c190 w z27)
    let z102 : ¬ v.g 12 := (fun w => c386 z41 z56 (fun w => c385 z41 z56 w) w)
    let y26 : v.x 24 7 := obtainBit (fun w => c884 z27 w (obtainBit (fun w => c188 y12 w)) (fun w => c883 w z94 y34) (fun w => c453 w y34) (fun w => c61 w y12) (fun w => c75 y12 w) (fun w => c471 w z14) (fun w => c882 w z102 y103) (fun w => c28 w y12) z8 (obtainBit (fun w => c867 w y103)) (fun w => c877 w z102 y103) z94 (fun w => c509 w z14) (fun w => c491 w y34) (obtainBit (fun w => c849 w z94 y34)))
    c283 (fun w => c130 w (fun w => c24 w y26)) (fun w => c177 w (fun w => c106 w y26)) (obtainBit (fun w => c271 y34 (fun w => c175 w (fun w => c95 w y26)) z94 w))
  have c888 : v.l 10 → ¬ (v.x 27 10 ∧ (v.l 27 ↔ v.l 10)) → ¬ (¬ v.t 10 ∧ ¬ v.l 10) → ¬ v.x 26 7 → ¬ (¬ v.t 25 ∧ ¬ v.l 25) → ¬ v.x 11 7 → ¬ (v.x 10 13 ∧ v.l 10) → ¬ (v.x 1 25 ∧ v.l 25) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (v.x 10 22 ∧ v.l 10) → ¬ (¬ v.t 12 ∧ ¬ v.l 12) → ¬ (v.x 15 10 ∧ v.l 10) → ¬ (v.x 0 10 ∧ v.l 10) → ¬ v.l 12 → ¬ v.g 10 → False := fun y70 z178 z140 z27 z141 z8 z159 z156 z171 z172 z175 z160 z154 z72 z100 =>
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z56 : ¬ v.t 26 := (fun w => c190 w z27)
    c617 z140 z175 z141 (fun w => c610 w (obtainBit (fun w => c412 z72 w (fun w => c386 z41 z56 (fun w => c385 z41 z56 w) w)))) z154 z8 (fun w => c613 w z72 y70) z156 (fun w => c564 w (fun w => c384 y70 w z100)) z171 z159 z172 z160 z27 z178
  have c889 : ¬ v.t 27 → ¬ v.g 10 → ¬ v.x 26 7 → ¬ v.x 11 7 → ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ (v.x 2 13 ∧ v.l 13) → ¬ (v.x 1 28 ∧ v.l 28) → ¬ (v.x 17 13 ∧ v.l 13) → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 10 13 ∧ v.l 10) → ¬ (v.x 1 25 ∧ v.l 25) → ¬ v.l 13 → v.g 13 → False := fun z57 z100 z27 z8 z185 z187 z188 z189 z190 z191 z144 z159 z156 z73 y103 =>
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z56 : ¬ v.t 26 := (fun w => c190 w z27)
    let z101 : ¬ v.g 11 := (fun w => c385 z41 z56 w)
    let z102 : ¬ v.g 12 := (fun w => c386 z41 z56 z101 w)
    let y40 : v.t 10 := obtainBit (fun w => c863 w z102 y103)
    let y55 : v.t 25 := obtainBit (fun w => c373 y40 w z100 z101)
    let y42 : v.t 12 := obtainBit (fun w => c403 w z57 z102 y103)
    let y9 : v.x 12 10 := obtainBit (fun w => c159 y42 w)
    let z1 : ¬ v.x 0 10 := (fun w => c1 w y9)
    let z28 : ¬ v.x 27 10 := (fun w => c193 w z57)
    let z15 : ¬ v.x 7 10 := (fun w => c882 w z102 y103)
    let z19 : ¬ v.x 10 22 := (fun w => c877 w z102 y103)
    let z20 : ¬ v.x 15 10 := (fun w => c53 y9 w)
    let z70 : ¬ v.l 10 := (fun w => c888 w (fun w => c614 w z28) (fun w => c526 w y40) z27 (fun w => c528 w y55) z8 z159 z156 (fun w => c597 w z15) (fun w => c599 w z19) (fun w => c607 w y42) (fun w => c569 w z20) (fun w => c557 w z1) (fun w => c417 y103 w y42 z73) z100)
    c647 (fun w => c553 w y40) z187 (fun w => c555 w y55) z188 (fun w => c530 w z1) z189 z8 (fun w => c560 w z70) z144 z190 (fun w => c537 w (obtainBit (fun w => c378 z70 w z100))) (fun w => c602 w z15) z185 (fun w => c604 w z19) (fun w => c548 w z20) z191 z27 (fun w => c571 w z28)
  have c890 : v.l 25 → ¬ (v.x 12 10 ∧ v.l 10) → ¬ (¬ v.t 10 ∧ v.l 10) → ¬ v.x 26 7 → ¬ v.x 11 7 → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (¬ v.t 25 ∧ v.l 25) → ¬ (v.x 0 10 ∧ ¬ v.l 10) → ¬ (v.x 15 10 ∧ ¬ v.l 10) → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ (v.x 10 22 ∧ ¬ v.l 10) → ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ (v.x 2 13 ∧ v.l 13) → ¬ (v.x 1 28 ∧ v.l 28) → ¬ (v.x 17 13 ∧ v.l 13) → ¬ v.g 10 → False := fun y85 z155 z152 z27 z8 z144 z153 z142 z150 z173 z174 z185 z187 z188 z189 z190 z191 z100 =>
    c647 z152 z187 z153 z188 z142 z189 z8 z155 z144 z190 (fun w => c537 w y85) z173 z185 z174 z150 z191 z27 (fun w => c572 w (fun w => c384 w y85 z100))
  have c891 : ¬ v.g 10 → ¬ v.x 26 7 → ¬ (v.x 1 25 ∧ v.l 25) → ¬ v.x 11 7 → ¬ (v.x 10 13 ∧ v.l 10) → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ (v.x 2 13 ∧ v.l 13) → ¬ (v.x 1 28 ∧ v.l 28) → ¬ (v.x 17 13 ∧ v.l 13) → ¬ v.l 13 → v.g 13 → False := fun z100 z27 z156 z8 z159 z144 z185 z187 z188 z189 z190 z191 z73 y103 =>
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z56 : ¬ v.t 26 := (fun w => c190 w z27)
    let z101 : ¬ v.g 11 := (fun w => c385 z41 z56 w)
    let z102 : ¬ v.g 12 := (fun w => c386 z41 z56 z101 w)
    let y40 : v.t 10 := obtainBit (fun w => c863 w z102 y103)
    let y57 : v.t 27 := obtainBit (fun w => c889 w z100 z27 z8 z185 z187 z188 z189 z190 z191 z144 z159 z156 z73 y103)
    let y72 : v.l 12 := obtainBit (fun w => c411 y103 w (fun w => c409 w y57 z102 y103) z73)
    let y55 : v.t 25 := obtainBit (fun w => c373 y40 w z100 z101)
    let y28 : v.x 27 10 := obtainBit (fun w => c192 y57 w)
    let z1 : ¬ v.x 0 10 := (fun w => c6 w y28)
    let z9 : ¬ v.x 12 10 := (fun w => c54 w y28)
    let z20 : ¬ v.x 15 10 := (fun w => c103 w y28)
    let z15 : ¬ v.x 7 10 := (fun w => c882 w z102 y103)
    let z19 : ¬ v.x 10 22 := (fun w => c877 w z102 y103)
    let z85 : ¬ v.l 25 := (fun w => c890 w (fun w => c559 w z9) (fun w => c553 w y40) z27 z8 z144 (fun w => c555 w y55) (fun w => c530 w z1) (fun w => c548 w z20) (fun w => c602 w z15) (fun w => c604 w z19) z185 z187 z188 z189 z190 z191 z100)
    c617 (fun w => c526 w y40) (fun w => c608 w y72) (fun w => c528 w y55) (fun w => c609 w y57) (fun w => c557 w z1) z8 (fun w => c611 w z9) z156 (fun w => c564 w z85) (fun w => c597 w z15) z159 (fun w => c599 w z19) (fun w => c569 w z20) z27 (fun w => c616 w (fun w => c418 y72 w z102) (obtainBit (fun w => c378 w z85 z100)))
  have c892 : ¬ v.g 4 → v.t 4 → ¬ (v.x 10 13 ∧ v.l 10) → ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ (v.x 2 13 ∧ v.l 13) → ¬ (v.x 1 28 ∧ v.l 28) → ¬ (v.x 17 13 ∧ v.l 13) → ¬ v.l 13 → v.g 13 → False := fun z94 y34 z159 z185 z187 z188 z189 z190 z191 z73 y103 =>
    let z27 : ¬ v.x 26 7 := (fun w => c885 w z94 y34)
    let z12 : ¬ v.x 1 25 := (fun w => c887 w y34 y103)
    let z8 : ¬ v.x 11 7 := (fun w => c886 w z94 y34)
    let y100 : v.g 10 := obtainBit (fun w => c891 w z27 (fun w => c561 w z12) z8 z159 (fun w => c534 w z12) z185 z187 z188 z189 z190 z191 z73 y103)
    let y40 : v.t 10 := obtainBit (fun w => c867 w y103)
    let y26 : v.x 24 7 := obtainBit (fun w => c185 (obtainBit (fun w => c857 y100 w z94 (fun w => c376 y40 w y100 (fun w => c385 (fun w => c157 w z8) (fun w => c190 w z27) w)) y40 y34)) w)
    c283 (fun w => c130 w (fun w => c24 w y26)) (fun w => c177 w (fun w => c106 w y26)) (obtainBit (fun w => c271 y34 (fun w => c175 w (fun w => c95 w y26)) z94 w))
  have c893 : v.x 15 10 → ¬ v.g 12 → v.g 13 → False := fun y20 z102 y103 =>
    c403 (fun w => c159 w (fun w => c53 w y20)) (fun w => c192 w (fun w => c103 y20 w)) z102 y103
  have c894 : ¬ v.l 10 → ¬ (v.x 0 10 ∧ ¬ v.l 10) → ¬ (¬ v.t 10 ∧ v.l 10) → ¬ v.x 26 7 → ¬ v.x 11 7 → ¬ (v.x 4 25 ∧ ¬ v.l 25) → ¬ (v.x 15 10 ∧ ¬ v.l 10) → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 27 10 ∧ v.l 10) → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ (v.x 10 22 ∧ ¬ v.l 10) → ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ (v.x 2 13 ∧ v.l 13) → ¬ (v.x 1 28 ∧ v.l 28) → ¬ (v.x 17 13 ∧ v.l 13) → v.g 10 → False := fun z70 z142 z152 z27 z8 z145 z150 z144 z161 z173 z174 z185 z187 z188 z189 z190 z191 y100 =>
    c647 z152 z187 (fun w => c556 w (fun w => c380 z70 w y100)) z188 z142 z189 z8 (fun w => c560 w z70) z144 z190 z145 z173 z185 z174 z150 z191 z27 z161
  have c895 : ¬ v.t 27 → ¬ v.x 26 7 → ¬ (v.x 1 25 ∧ v.l 25) → ¬ v.x 11 7 → ¬ (v.x 10 13 ∧ v.l 10) → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ (v.x 2 13 ∧ v.l 13) → ¬ (v.x 1 28 ∧ v.l 28) → ¬ (v.x 17 13 ∧ v.l 13) → ¬ v.l 13 → v.g 13 → False := fun z57 z27 z156 z8 z159 z144 z185 z187 z188 z189 z190 z191 z73 y103 =>
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z56 : ¬ v.t 26 := (fun w => c190 w z27)
    let z101 : ¬ v.g 11 := (fun w => c385 z41 z56 w)
    let z102 : ¬ v.g 12 := (fun w => c386 z41 z56 z101 w)
    let y40 : v.t 10 := obtainBit (fun w => c863 w z102 y103)
    let y42 : v.t 12 := obtainBit (fun w => c403 w z57 z102 y103)
    let z1 : ¬ v.x 0 10 := (fun w => c1 w (obtainBit (fun w => c159 y42 w)))
    let y100 : v.g 10 := obtainBit (fun w => c889 z57 w z27 z8 z185 z187 z188 z189 z190 z191 z144 z159 z156 z73 y103)
    let z14 : ¬ v.x 4 25 := (fun w => c189 w (fun w => c376 y40 w y100 z101))
    let z20 : ¬ v.x 15 10 := (fun w => c893 w z102 y103)
    let z28 : ¬ v.x 27 10 := (fun w => c193 w z57)
    let z15 : ¬ v.x 7 10 := (fun w => c882 w z102 y103)
    let z19 : ¬ v.x 10 22 := (fun w => c877 w z102 y103)
    let y70 : v.l 10 := obtainBit (fun w => c894 w (fun w => c530 w z1) (fun w => c553 w y40) z27 z8 (fun w => c536 w z14) (fun w => c548 w z20) z144 (fun w => c571 w z28) (fun w => c602 w z15) (fun w => c604 w z19) z185 z187 z188 z189 z190 z191 y100)
    let z72 : ¬ v.l 12 := (fun w => c417 y103 w y42 z73)
    c617 (fun w => c526 w y40) (fun w => c607 w y42) (fun w => c529 w (obtainBit (fun w => c382 y70 w y100))) (fun w => c610 w (obtainBit (fun w => c412 z72 w z102))) (fun w => c557 w z1) z8 (fun w => c613 w z72 y70) z156 (fun w => c563 w z14) (fun w => c597 w z15) z159 (fun w => c599 w z19) (fun w => c569 w z20) z27 (fun w => c614 w z28)
  have c896 : v.l 25 → ¬ v.l 27 → ¬ (v.x 1 25 ∧ v.l 25) → ¬ (¬ v.t 10 ∧ ¬ v.l 10) → ¬ v.x 26 7 → ¬ (v.x 4 25 ∧ v.l 25) → ¬ v.x 11 7 → ¬ (v.x 10 13 ∧ v.l 10) → ¬ (v.x 12 10 ∧ (v.l 12 ↔ v.l 10)) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (v.x 10 22 ∧ v.l 10) → ¬ (¬ v.t 12 ∧ ¬ v.l 12) → ¬ (¬ v.t 27 ∧ ¬ v.l 27) → ¬ (v.x 15 10 ∧ v.l 10) → ¬ (v.x 0 10 ∧ v.l 10) → v.g 10 → False := fun y85 z87 z156 z140 z27 z157 z8 z159 z177 z171 z172 z175 z176 z160 z154 y100 =>
    c617 z140 z175 (fun w => c529 w y85) z176 z154 z8 z177 z156 z157 z171 z159 z172 z160 z27 (fun w => c616 w z87 (obtainBit (fun w => c380 w y85 y100)))
  have c897 : ¬ v.x 26 7 → ¬ v.x 11 7 → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ (v.x 2 13 ∧ v.l 13) → ¬ (v.x 1 28 ∧ v.l 28) → ¬ (v.x 17 13 ∧ v.l 13) → ¬ (v.x 1 25 ∧ v.l 25) → ¬ (v.x 10 13 ∧ v.l 10) → ¬ v.l 13 → v.g 13 → False := fun z27 z8 z144 z185 z187 z188 z189 z190 z191 z156 z159 z73 y103 =>
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z56 : ¬ v.t 26 := (fun w => c190 w z27)
    let z101 : ¬ v.g 11 := (fun w => c385 z41 z56 w)
    let z102 : ¬ v.g 12 := (fun w => c386 z41 z56 z101 w)
    let y40 : v.t 10 := obtainBit (fun w => c863 w z102 y103)
    let y57 : v.t 27 := obtainBit (fun w => c895 w z27 z156 z8 z159 z144 z185 z187 z188 z189 z190 z191 z73 y103)
    let y72 : v.l 12 := obtainBit (fun w => c411 y103 w (fun w => c409 w y57 z102 y103) z73)
    let y100 : v.g 10 := obtainBit (fun w => c891 w z27 z156 z8 z159 z144 z185 z187 z188 z189 z190 z191 z73 y103)
    let z14 : ¬ v.x 4 25 := (fun w => c189 w (fun w => c376 y40 w y100 z101))
    let y28 : v.x 27 10 := obtainBit (fun w => c192 y57 w)
    let z9 : ¬ v.x 12 10 := (fun w => c54 w y28)
    let z15 : ¬ v.x 7 10 := (fun w => c882 w z102 y103)
    let z19 : ¬ v.x 10 22 := (fun w => c877 w z102 y103)
    let z20 : ¬ v.x 15 10 := (fun w => c893 w z102 y103)
    let z1 : ¬ v.x 0 10 := (fun w => c6 w y28)
    let z85 : ¬ v.l 25 := (fun w => c896 w (fun w => c418 y72 w z102) z156 (fun w => c526 w y40) z27 (fun w => c563 w z14) z8 z159 (fun w => c611 w z9) (fun w => c597 w z15) (fun w => c599 w z19) (fun w => c608 w y72) (fun w => c609 w y57) (fun w => c569 w z20) (fun w => c557 w z1) y100)
    c647 (fun w => c553 w y40) z187 (fun w => c556 w z85) z188 (fun w => c530 w z1) z189 z8 (fun w => c559 w z9) z144 z190 (fun w => c536 w z14) (fun w => c602 w z15) z185 (fun w => c604 w z19) (fun w => c548 w z20) z191 z27 (fun w => c572 w (fun w => c382 w z85 y100))
  have c898 : v.x 21 1 → v.g 4 → False := fun y24 y94 =>
    let z33 : ¬ v.t 3 := (fun w => c124 w (fun w => c15 w y24))
    let z48 : ¬ v.t 18 := (fun w => c173 w (fun w => c104 w y24))
    c250 z33 z48 (fun w => c249 z33 z48 w) y94
  have c899 : ¬ v.t 3 → ¬ v.t 18 → v.g 4 → False := fun z33 z48 y94 =>
    c250 z33 z48 (fun w => c249 z33 z48 w) y94
  have c900 : ¬ v.l 4 → ¬ v.x 6 1 → ¬ v.x 1 7 → ¬ v.x 7 16 → ¬ v.x 15 10 → ¬ v.x 0 10 → ¬ (v.x 4 25 ∧ v.l 4) → ¬ v.x 1 25 → ¬ (¬ v.t 4 ∧ v.l 4) → ¬ (v.x 7 19 ∧ v.l 19) → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ (v.x 2 13 ∧ v.l 13) → ¬ (v.x 1 28 ∧ v.l 28) → ¬ (v.x 17 13 ∧ v.l 13) → ¬ (v.x 10 13 ∧ ¬ v.l 13) → v.g 4 → False := fun z64 z5 z11 z16 z20 z1 z114 z12 z123 z169 z187 z188 z189 z190 z191 z228 y94 =>
    c898 (obtainBit (fun w => c759 z123 z187 (fun w => c496 w (fun w => c278 z64 w y94)) z188 z1 z189 z5 (fun w => c464 w z64) z11 z12 z190 z114 z16 z169 z228 z20 z191 w (fun w => c485 w z64))) y94
  have c901 : ¬ v.x 6 1 → ¬ v.x 0 10 → ¬ v.x 1 7 → ¬ v.x 10 13 → ¬ v.x 7 16 → ¬ v.x 15 10 → ¬ (¬ v.t 4 ∧ ¬ v.l 4) → ¬ v.x 1 25 → ¬ (v.x 4 25 ∧ ¬ v.l 4) → ¬ (v.x 7 19 ∧ ¬ v.l 19) → ¬ (¬ v.t 12 ∧ ¬ v.l 12) → ¬ (¬ v.t 27 ∧ ¬ v.l 27) → ¬ (v.x 12 10 ∧ v.l 12) → ¬ (v.x 27 10 ∧ v.l 27) → v.g 4 → ¬ (v.x 4 25 ∧ v.l 4) → ¬ (¬ v.t 4 ∧ v.l 4) → ¬ (v.x 7 19 ∧ v.l 19) → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ (v.x 2 13 ∧ v.l 13) → ¬ (v.x 1 28 ∧ v.l 28) → ¬ (v.x 17 13 ∧ v.l 13) → ¬ (v.x 10 13 ∧ ¬ v.l 13) → False := fun z5 z1 z11 z18 z16 z20 z105 z12 z132 z165 z175 z176 z238 z239 y94 z114 z123 z169 z187 z188 z189 z190 z191 z228 =>
    let y64 : v.l 4 := obtainBit (fun w => c900 w z5 z11 z16 z20 z1 z114 z12 z123 z169 z187 z188 z189 z190 z191 z228 y94)
    c764 z105 z175 (fun w => c458 w (obtainBit (fun w => c280 y64 w y94))) z176 z1 z5 (fun w => c502 w y64) z238 z11 z12 z132 z16 z165 z18 z20 (fun w => c898 w y94) (fun w => c520 w y64) z239
  have c902 : v.x 6 1 → v.g 4 → False := fun y5 y94 =>
    let z33 : ¬ v.t 3 := (fun w => c124 w (fun w => c9 w y5))
    let z48 : ¬ v.t 18 := (fun w => c173 w (fun w => c30 y5 w))
    c250 z33 z48 (fun w => c249 z33 z48 w) y94
  have c903 : ¬ v.g 12 → ¬ v.t 27 → v.g 13 → ¬ v.l 13 → ¬ v.l 27 → False := fun z102 z57 y103 z73 z87 =>
    c417 y103 (obtainBit (fun w => c412 w z87 z102)) (obtainBit (fun w => c403 w z57 z102 y103)) z73
  have c904 : (¬ v.t 27 ∧ ¬ v.l 27) → v.g 13 → ¬ v.l 13 → False := fun y176 y103 z73 =>
    let z57 : ¬ v.t 27 := (fun w => c609 y176 w)
    let y102 : v.g 12 := obtainBit (fun w => c903 w z57 y103 z73 (fun w => c610 y176 w))
    c408 (obtainBit (fun w => c402 w z57 y102)) z57 y102 y103
  have c905 : v.g 12 → ¬ v.l 27 → ¬ v.l 13 → v.g 13 → False := fun y102 z87 z73 y103 =>
    let y42 : v.t 12 := obtainBit (fun w => c411 y103 (fun w => c416 w z87 y102) w z73)
    c192 (obtainBit (fun w => c408 y42 w y102 y103)) (fun w => c54 (obtainBit (fun w => c159 y42 w)) w)
  have c908 : v.t 3 → v.g 3 → v.g 4 → False := fun y33 y93 y94 =>
    c173 (obtainBit (fun w => c255 y33 w y93 y94)) (fun w => c14 (obtainBit (fun w => c124 y33 w)) w)
  have c909 : v.g 3 → v.g 4 → False := fun y93 y94 =>
    let z33 : ¬ v.t 3 := (fun w => c908 w y93 y94)
    c253 z33 (obtainBit (fun w => c249 z33 w y93)) y93 y94
  have c910 : (¬ v.t 19 ∧ ¬ v.l 19) → ¬ v.x 1 7 → ¬ v.x 15 10 → ¬ v.x 0 10 → ¬ v.x 7 16 → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ (v.x 2 13 ∧ v.l 13) → ¬ (v.x 1 28 ∧ v.l 28) → ¬ (v.x 17 13 ∧ v.l 13) → ¬ (v.x 10 13 ∧ ¬ v.l 13) → v.g 4 → False := fun y107 z11 z20 z1 z16 z187 z188 z189 z190 z191 z228 y94 =>
    let z79 : ¬ v.l 19 := (fun w => c458 y107 w)
    let z64 : ¬ v.l 4 := (fun w => c280 w z79 y94)
    c759 (fun w => c491 w (obtainBit (fun w => c266 w (fun w => c457 y107 w) y94))) z187 (fun w => c496 w z79) z188 z1 z189 (fun w => c902 w y94) (fun w => c464 w z64) z11 (fun w => c860 w y94) z190 (fun w => c472 w z64) z16 (fun w => c592 w z79) z228 z20 z191 (fun w => c898 w y94) (fun w => c485 w z64)
  have c911 : ¬ v.l 4 → ¬ v.x 1 7 → ¬ v.x 15 10 → ¬ v.x 0 10 → ¬ v.x 7 16 → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ (v.x 2 13 ∧ v.l 13) → ¬ (v.x 1 28 ∧ v.l 28) → ¬ (v.x 17 13 ∧ v.l 13) → ¬ (v.x 10 13 ∧ ¬ v.l 13) → v.g 4 → False := fun z64 z11 z20 z1 z16 z187 z188 z189 z190 z191 z228 y94 =>
    c902 (obtainBit (fun w => c900 z64 w z11 z16 z20 z1 (fun w => c472 w z64) (fun w => c860 w y94) (fun w => c492 w z64) (fun w => c592 w (fun w => c278 z64 w y94)) z187 z188 z189 z190 z191 z228 y94)) y94
  have c914 : v.x 7 19 → ¬ v.g 4 → ¬ v.t 4 → False := fun y17 z94 z34 =>
    c283 (fun w => c130 w (fun w => c22 w y17)) (fun w => c177 w (fun w => c94 y17 w)) (obtainBit (fun w => c269 z34 (obtainBit (fun w => c176 y17 w)) z94 w))
  have c916 : v.l 7 → ¬ (v.x 11 7 ∧ ¬ v.l 7) → ¬ v.x 4 25 → ¬ v.x 10 13 → ¬ v.x 0 10 → ¬ v.x 15 10 → ¬ v.x 23 4 → ¬ v.x 1 25 → ¬ (v.x 5 7 ∧ v.l 7) → ¬ (¬ v.t 7 ∧ ¬ v.l 7) → ¬ v.x 8 4 → ¬ (v.x 7 10 ∧ ¬ v.l 7) → ¬ (v.x 10 22 ∧ ¬ v.l 22) → ¬ (v.x 20 7 ∧ v.l 7) → ¬ (v.x 24 7 ∧ ¬ v.l 7) → ¬ (v.x 9 7 ∧ ¬ v.l 7) → ¬ (v.x 1 7 ∧ v.l 7) → ¬ (v.x 7 16 ∧ v.l 7) → ¬ (v.x 7 19 ∧ v.l 7) → ¬ (¬ v.t 12 ∧ ¬ v.l 12) → ¬ (¬ v.t 27 ∧ ¬ v.l 27) → ¬ (v.x 12 10 ∧ v.l 12) → ¬ (v.x 27 10 ∧ v.l 27) → v.g 7 → False := fun y67 z112 z14 z18 z1 z20 z25 z12 z109 z106 z6 z115 z118 z119 z121 z111 z131 z134 z147 z175 z176 z238 z239 y97 =>
    c774 z106 z175 (fun w => c460 w (obtainBit (fun w => c331 y67 w y97))) z176 z1 z109 z6 z111 z112 z238 z131 z12 z14 z115 z134 z147 z18 z118 z20 z119 z25 z121 (fun w => c489 w y67) z239
  have c917 : ¬ v.x 11 7 → ¬ (¬ v.t 7 ∧ v.l 7) → ¬ v.x 4 25 → ¬ v.x 0 10 → ¬ v.x 15 10 → ¬ v.x 23 4 → ¬ (v.x 7 16 ∧ ¬ v.l 7) → ¬ v.x 1 25 → ¬ (v.x 1 7 ∧ ¬ v.l 7) → ¬ (v.x 5 7 ∧ ¬ v.l 7) → ¬ v.x 8 4 → ¬ (v.x 7 10 ∧ v.l 7) → ¬ (v.x 10 22 ∧ v.l 22) → ¬ (v.x 20 7 ∧ ¬ v.l 7) → ¬ (v.x 7 19 ∧ ¬ v.l 7) → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ (v.x 2 13 ∧ v.l 13) → ¬ (v.x 1 28 ∧ v.l 28) → ¬ (v.x 17 13 ∧ v.l 13) → ¬ (v.x 10 13 ∧ ¬ v.l 13) → v.g 7 → ¬ v.x 10 13 → ¬ (v.x 5 7 ∧ v.l 7) → ¬ (¬ v.t 7 ∧ ¬ v.l 7) → ¬ (v.x 7 10 ∧ ¬ v.l 7) → ¬ (v.x 10 22 ∧ ¬ v.l 22) → ¬ (v.x 20 7 ∧ v.l 7) → ¬ (v.x 1 7 ∧ v.l 7) → ¬ (v.x 7 16 ∧ v.l 7) → ¬ (v.x 7 19 ∧ v.l 7) → ¬ (¬ v.t 12 ∧ ¬ v.l 12) → ¬ (v.x 12 10 ∧ v.l 12) → ¬ (v.x 27 10 ∧ v.l 27) → ¬ v.l 13 → v.g 13 → False := fun z8 z124 z14 z1 z20 z25 z116 z12 z113 z127 z6 z133 z135 z136 z158 z187 z188 z189 z190 z191 z228 y97 z18 z109 z106 z115 z118 z119 z131 z134 z147 z175 z238 z239 z73 y103 =>
    let y27 : v.x 26 7 := obtainBit (fun w => c897 w z8 (fun w => c534 w z12) (fun w => c631 w z18) z187 z188 z189 z190 z191 (fun w => c561 w z12) (fun w => c567 w z18) z73 y103)
    let z26 : ¬ v.x 24 7 := (fun w => c109 w y27)
    let z7 : ¬ v.x 9 7 := (fun w => c42 w y27)
    let z67 : ¬ v.l 7 := (fun w => c916 w (fun w => c467 w z8) z14 z18 z1 z20 z25 z12 z109 z106 z6 z115 z118 z119 (fun w => c486 w z26) (fun w => c465 w z7) z131 z134 z147 z175 (fun w => c904 w y103 z73) z238 z239 y97)
    c773 z124 z187 (fun w => c498 w (fun w => c329 z67 w y97)) z188 z1 z189 z127 z6 (fun w => c503 w z7) (fun w => c505 w z8) z113 z12 z190 z14 z133 z116 z158 z228 z135 z20 z191 z136 z25 (fun w => c521 w z26) (fun w => c524 w z67)
  have c918 : ¬ v.l 7 → ¬ (¬ v.t 7 ∧ v.l 7) → ¬ v.x 4 25 → ¬ v.x 0 10 → ¬ v.x 15 10 → ¬ v.x 23 4 → ¬ (v.x 7 16 ∧ ¬ v.l 7) → ¬ v.x 1 25 → ¬ (v.x 1 7 ∧ ¬ v.l 7) → ¬ (v.x 5 7 ∧ ¬ v.l 7) → ¬ v.x 8 4 → ¬ (v.x 26 7 ∧ v.l 7) → ¬ (v.x 7 10 ∧ v.l 7) → ¬ (v.x 10 22 ∧ v.l 22) → ¬ (v.x 20 7 ∧ ¬ v.l 7) → ¬ (v.x 24 7 ∧ v.l 7) → ¬ (v.x 9 7 ∧ v.l 7) → ¬ (v.x 7 19 ∧ ¬ v.l 7) → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ (v.x 2 13 ∧ v.l 13) → ¬ (v.x 1 28 ∧ v.l 28) → ¬ (v.x 17 13 ∧ v.l 13) → ¬ (v.x 10 13 ∧ ¬ v.l 13) → v.g 7 → False := fun z67 z124 z14 z1 z20 z25 z116 z12 z113 z127 z6 z139 z133 z135 z136 z138 z129 z158 z187 z188 z189 z190 z191 z228 y97 =>
    c773 z124 z187 (fun w => c498 w (fun w => c329 z67 w y97)) z188 z1 z189 z127 z6 z129 (fun w => c506 w z67) z113 z12 z190 z14 z133 z116 z158 z228 z135 z20 z191 z136 z25 z138 z139
  have c920 : v.x 20 7 → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ (v.x 2 13 ∧ v.l 13) → ¬ (v.x 1 28 ∧ v.l 28) → ¬ (v.x 17 13 ∧ v.l 13) → ¬ (v.x 1 25 ∧ v.l 25) → ¬ (v.x 10 13 ∧ v.l 10) → ¬ v.l 13 → v.g 13 → False := fun y23 z144 z185 z187 z188 z189 z190 z191 z156 z159 z73 y103 =>
    let z39 : ¬ v.t 9 := (fun w => c147 w (fun w => c40 w y23))
    let z54 : ¬ v.t 24 := (fun w => c185 w (fun w => c106 y23 w))
    c891 (fun w => c352 z39 z54 (fun w => c351 z39 z54 w) w) (fun w => c107 y23 w) z156 (fun w => c47 w y23) z159 z144 z185 z187 z188 z189 z190 z191 z73 y103
  have c922 : v.x 5 7 → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ (v.x 2 13 ∧ v.l 13) → ¬ (v.x 1 28 ∧ v.l 28) → ¬ (v.x 17 13 ∧ v.l 13) → ¬ (v.x 1 25 ∧ v.l 25) → ¬ (v.x 10 13 ∧ v.l 10) → ¬ v.l 13 → v.g 13 → False := fun y4 z144 z185 z187 z188 z189 z190 z191 z156 z159 z73 y103 =>
    let z39 : ¬ v.t 9 := (fun w => c147 w (fun w => c17 y4 w))
    let z54 : ¬ v.t 24 := (fun w => c185 w (fun w => c24 y4 w))
    c891 (fun w => c352 z39 z54 (fun w => c351 z39 z54 w) w) (fun w => c25 y4 w) z156 (fun w => c18 y4 w) z159 z144 z185 z187 z188 z189 z190 z191 z73 y103
  have c924 : ¬ (v.x 1 25 ∧ v.l 25) → ¬ v.g 10 → ¬ v.l 27 → ¬ v.x 11 7 → ¬ v.x 26 7 → ¬ (v.x 10 13 ∧ v.l 10) → ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ (v.x 2 13 ∧ v.l 13) → ¬ (v.x 1 28 ∧ v.l 28) → ¬ (v.x 17 13 ∧ v.l 13) → ¬ v.l 13 → v.g 13 → ¬ (¬ v.t 25 ∧ ¬ v.l 25) → ¬ (v.x 4 25 ∧ v.l 25) → False := fun z156 z100 z87 z8 z27 z159 z185 z187 z188 z189 z190 z191 z73 y103 z141 z157 =>
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z56 : ¬ v.t 26 := (fun w => c190 w z27)
    let z102 : ¬ v.g 12 := (fun w => c386 z41 z56 (fun w => c385 z41 z56 w) w)
    let y72 : v.l 12 := obtainBit (fun w => c412 w z87 z102)
    c617 (fun w => c526 w (obtainBit (fun w => c863 w z102 y103))) (fun w => c608 w y72) z141 (fun w => c904 w y103 z73) (fun w => c557 w (fun w => c6 w (obtainBit (fun w => c192 (obtainBit (fun w => c903 z102 w y103 z73 z87)) w)))) z8 (fun w => c611 w (fun w => c160 w (fun w => c417 y103 y72 w z73))) z156 z157 (fun w => c597 w (fun w => c882 w z102 y103)) z159 (fun w => c599 w (fun w => c877 w z102 y103)) (fun w => c569 w (fun w => c893 w z102 y103)) z27 (fun w => c616 w z87 (obtainBit (fun w => c378 w (fun w => c535 (obtainBit (fun w => c891 z100 z27 z156 z8 z159 w z185 z187 z188 z189 z190 z191 z73 y103)) w) z100)))
  have c927 : v.x 1 7 → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) → ¬ (v.x 2 13 ∧ v.l 13) → ¬ (v.x 1 28 ∧ v.l 28) → ¬ (v.x 17 13 ∧ v.l 13) → ¬ (v.x 10 13 ∧ v.l 10) → ¬ v.l 13 → v.g 13 → False := fun y11 z188 z187 z185 z189 z190 z191 z159 z73 y103 =>
    let z39 : ¬ v.t 9 := (fun w => c147 w (fun w => c36 w y11))
    let z54 : ¬ v.t 24 := (fun w => c185 w (fun w => c69 y11 w))
    let z12 : ¬ v.x 1 25 := (fun w => c61 y11 w)
    c891 (fun w => c352 z39 z54 (fun w => c351 z39 z54 w) w) (fun w => c70 y11 w) (fun w => c561 w z12) (fun w => c43 w y11) z159 (fun w => c534 w z12) z185 z187 z188 z189 z190 z191 z73 y103
  have c929 : v.x 0 10 → v.g 13 → False := fun y1 y103 =>
    let z42 : ¬ v.t 12 := (fun w => c159 w (fun w => c1 y1 w))
    let z57 : ¬ v.t 27 := (fun w => c192 w (fun w => c6 y1 w))
    c403 z42 z57 (fun w => c402 z42 z57 w) y103
  have c930 : v.x 15 10 → v.g 13 → False := fun y20 y103 =>
    let z42 : ¬ v.t 12 := (fun w => c159 w (fun w => c53 w y20))
    let z57 : ¬ v.t 27 := (fun w => c192 w (fun w => c103 y20 w))
    c403 z42 z57 (fun w => c402 z42 z57 w) y103
  have c931 : (¬ v.t 12 ∧ ¬ v.l 12) → ¬ v.l 13 → v.g 13 → False := fun y175 z73 y103 =>
    c411 y103 (fun w => c608 y175 w) (fun w => c607 y175 w) z73
  have c937 : v.x 11 7 → ¬ v.x 0 10 → ¬ v.x 10 13 → ¬ v.x 15 10 → ¬ v.x 23 4 → ¬ v.x 4 25 → ¬ v.x 8 4 → ¬ (v.x 7 10 ∧ ¬ v.l 7) → ¬ (v.x 10 22 ∧ ¬ v.l 22) → ¬ (v.x 1 7 ∧ v.l 7) → ¬ (v.x 7 19 ∧ v.l 7) → ¬ (¬ v.t 12 ∧ ¬ v.l 12) → ¬ (¬ v.t 27 ∧ ¬ v.l 27) → ¬ (v.x 12 10 ∧ v.l 12) → ¬ (v.x 27 10 ∧ v.l 27) → ¬ (v.x 26 7 ∧ v.l 7) → ¬ (v.x 1 7 ∧ ¬ v.l 7) → ¬ (v.x 7 10 ∧ v.l 7) → ¬ (v.x 10 22 ∧ v.l 22) → ¬ (v.x 7 19 ∧ ¬ v.l 7) → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ (v.x 2 13 ∧ v.l 13) → ¬ (v.x 1 28 ∧ v.l 28) → ¬ (v.x 17 13 ∧ v.l 13) → ¬ (v.x 10 13 ∧ ¬ v.l 13) → v.t 10 → ¬ v.g 12 → ¬ v.t 26 → ¬ v.t 22 → False := fun y8 z1 z18 z20 z25 z14 z6 z115 z118 z131 z147 z175 z176 z238 z239 z139 z113 z133 z135 z158 z187 z188 z189 z190 z191 z228 y40 z102 z56 z52 =>
    let y37 : v.t 7 := obtainBit (fun w => c137 y8 w)
    let z16 : ¬ v.x 7 16 := (fun w => c45 y8 w)
    let z7 : ¬ v.x 9 7 := (fun w => c35 w y8)
    let z26 : ¬ v.x 24 7 := (fun w => c48 y8 w)
    let z38 : ¬ v.t 8 := (fun w => c145 w z6)
    let z53 : ¬ v.t 23 := (fun w => c183 w z25)
    let z98 : ¬ v.g 8 := (fun w => c334 z38 z53 w)
    let z12 : ¬ v.x 1 25 := (fun w => c188 w (fun w => c375 y40 w (fun w => c352 (fun w => c147 w z7) (fun w => c185 w z26) (fun w => c335 z38 z53 z98 w) w) (obtainBit (fun w => c390 (obtainBit (fun w => c158 y8 w)) z56 w z102))))
    let z4 : ¬ v.x 5 7 := (fun w => c18 w y8)
    let z23 : ¬ v.x 20 7 := (fun w => c47 y8 w)
    let y97 : v.g 7 := obtainBit (fun w => c322 y37 z52 w z98)
    let y67 : v.l 7 := obtainBit (fun w => c918 w (fun w => c493 w y37) z14 z1 z20 z25 (fun w => c475 w z16) z12 z113 (fun w => c499 w z4) z6 z139 z133 z135 (fun w => c517 w z23) (fun w => c521 w z26) (fun w => c503 w z7) z158 z187 z188 z189 z190 z191 z228 y97)
    c774 (fun w => c455 w y37) z175 (fun w => c460 w (obtainBit (fun w => c331 y67 w y97))) z176 z1 (fun w => c461 w z4) z6 (fun w => c465 w z7) (fun w => c468 w y67) z238 z131 z12 z14 z115 (fun w => c513 w z16) z147 z18 z118 z20 (fun w => c482 w z23) z25 (fun w => c486 w z26) (fun w => c488 w (fun w => c49 y8 w)) z239
  have c938 : ¬ (v.x 1 25 ∧ v.l 25) → ¬ v.g 10 → ¬ (v.x 27 10 ∧ (v.l 27 ↔ v.l 10)) → ¬ v.x 26 7 → ¬ v.x 11 7 → ¬ (v.x 10 13 ∧ v.l 10) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (v.x 10 22 ∧ v.l 10) → ¬ v.l 12 → ¬ (¬ v.t 25 ∧ ¬ v.l 25) → ¬ v.t 27 → ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ (v.x 2 13 ∧ v.l 13) → ¬ (v.x 1 28 ∧ v.l 28) → ¬ (v.x 17 13 ∧ v.l 13) → ¬ v.l 13 → v.g 13 → False := fun z156 z100 z178 z27 z8 z159 z171 z172 z72 z141 z57 z185 z187 z188 z189 z190 z191 z73 y103 =>
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z56 : ¬ v.t 26 := (fun w => c190 w z27)
    let z102 : ¬ v.g 12 := (fun w => c386 z41 z56 (fun w => c385 z41 z56 w) w)
    c378 (fun w => c888 w z178 (fun w => c526 w (obtainBit (fun w => c863 w z102 y103))) z27 z141 z8 z159 z156 z171 z172 (fun w => c607 w (obtainBit (fun w => c403 w z57 z102 y103))) (fun w => c569 w (fun w => c893 w z102 y103)) (fun w => c557 w (fun w => c929 w y103)) z72 z100) (fun w => c535 (obtainBit (fun w => c889 z57 z100 z27 z8 z185 z187 z188 z189 z190 z191 w z159 z156 z73 y103)) w) z100
  have c940 : v.t 12 → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ v.x 11 7 → ¬ (¬ v.t 25 ∧ v.l 25) → ¬ (v.x 4 25 ∧ ¬ v.l 25) → ¬ v.x 26 7 → ¬ v.l 10 → v.l 13 → v.g 13 → False := fun y42 z144 z148 z8 z153 z145 z27 z70 y73 y103 =>
    let y72 : v.l 12 := obtainBit (fun w => c413 y103 w y42 y73)
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z56 : ¬ v.t 26 := (fun w => c190 w z27)
    let z102 : ¬ v.g 12 := (fun w => c386 z41 z56 (fun w => c385 z41 z56 w) w)
    c622 (fun w => c554 w z70) (fun w => c618 w y42) z153 (fun w => c621 w (fun w => c418 y72 w z102)) (fun w => c530 w (fun w => c929 w y103)) z8 (fun w => c612 w y72 z70) z144 z145 (fun w => c602 w (fun w => c882 w z102 y103)) z148 (fun w => c604 w (fun w => c877 w z102 y103)) (fun w => c548 w (fun w => c893 w z102 y103)) z27 (fun w => c614 w (fun w => c54 (obtainBit (fun w => c159 y42 w)) w))
  have c941 : v.l 25 → ¬ (¬ v.t 25 ∧ v.l 25) → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ v.x 11 7 → ¬ v.x 26 7 → ¬ v.g 10 → v.g 13 → v.l 13 → False := fun y85 z153 z148 z8 z27 z100 y103 y73 =>
    let z70 : ¬ v.l 10 := (fun w => c384 w y85 z100)
    let z144 : ¬ (v.x 1 25 ∧ ¬ v.l 25) := (fun w => c535 w y85)
    let z145 : ¬ (v.x 4 25 ∧ ¬ v.l 25) := (fun w => c537 w y85)
    let z42 : ¬ v.t 12 := (fun w => c940 w z144 z148 z8 z153 z145 z27 z70 y73 y103)
    let z72 : ¬ v.l 12 := (fun w => c415 y103 w z42 y73)
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z56 : ¬ v.t 26 := (fun w => c190 w z27)
    let z102 : ¬ v.g 12 := (fun w => c386 z41 z56 (fun w => c385 z41 z56 w) w)
    c615 (obtainBit (fun w => c622 (fun w => c554 w z70) (fun w => c619 w z72) z153 (fun w => c620 w (obtainBit (fun w => c403 z42 w z102 y103))) (fun w => c530 w (fun w => c929 w y103)) z8 (fun w => c611 w (fun w => c160 w z42)) z144 z145 (fun w => c602 w (fun w => c882 w z102 y103)) z148 (fun w => c604 w (fun w => c877 w z102 y103)) (fun w => c548 w (fun w => c893 w z102 y103)) z27 w)) (obtainBit (fun w => c412 z72 w z102)) z70
  have c942 : v.x 1 25 → ¬ v.x 26 7 → ¬ v.x 11 7 → ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) → ¬ (v.x 17 13 ∧ ¬ v.l 13) → ¬ (v.x 10 13 ∧ ¬ v.l 10) → v.l 13 → v.t 13 → False := fun y12 z27 z8 z185 z186 z148 y73 y43 =>
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z56 : ¬ v.t 26 := (fun w => c190 w z27)
    let z101 : ¬ v.g 11 := (fun w => c385 z41 z56 w)
    let z102 : ¬ v.g 12 := (fun w => c386 z41 z56 z101 w)
    let z13 : ¬ v.x 1 28 := (fun w => c72 y12 w)
    let y103 : v.g 13 := obtainBit (fun w => c424 y43 (fun w => c194 w z13) w (fun w => c436 (fun w => c165 w (fun w => c56 w y12)) (fun w => c196 w (fun w => c76 y12 w)) w))
    let y40 : v.t 10 := obtainBit (fun w => c863 w z102 y103)
    let y55 : v.t 25 := obtainBit (fun w => c188 y12 w)
    let z100 : ¬ v.g 10 := (fun w => c376 y40 y55 w z101)
    let z85 : ¬ v.l 25 := (fun w => c941 w (fun w => c555 w y55) z148 z8 z27 z100 y103 y73)
    let y70 : v.l 10 := obtainBit (fun w => c378 w z85 z100)
    c636 (fun w => c526 w y40) (fun w => c623 w y43) (fun w => c528 w y55) (fun w => c626 w (obtainBit (fun w => c433 y73 w y103))) (fun w => c557 w (fun w => c929 w y103)) (fun w => c628 w y73) z8 (fun w => c533 w y70) (fun w => c562 w z85) (fun w => c629 w z13) (fun w => c563 w (fun w => c73 y12 w)) (fun w => c597 w (fun w => c882 w z102 y103)) z185 (fun w => c599 w (fun w => c877 w z102 y103)) (fun w => c569 w (fun w => c893 w z102 y103)) z186 z27 (fun w => c551 w y70)
  have c943 : ¬ v.g 10 → v.l 10 → ¬ v.x 26 7 → ¬ (v.x 0 10 ∧ v.l 10) → ¬ v.x 11 7 → ¬ (v.x 15 10 ∧ v.l 10) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (v.x 10 22 ∧ v.l 10) → ¬ (¬ v.t 13 ∧ ¬ v.l 13) → ¬ (v.x 1 25 ∧ v.l 25) → ¬ (v.x 2 13 ∧ ¬ v.l 13) → ¬ (v.x 1 28 ∧ ¬ v.l 28) → ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) → ¬ (v.x 17 13 ∧ ¬ v.l 13) → ¬ (¬ v.t 28 ∧ ¬ v.l 28) → v.t 10 → False := fun z100 y70 z27 z154 z8 z160 z171 z172 z181 z156 z183 z184 z185 z186 z182 y40 =>
    c528 (obtainBit (fun w => c636 (fun w => c526 w y40) z181 w z182 z154 z183 z8 (fun w => c533 w y70) z156 z184 (fun w => c564 w (fun w => c384 y70 w z100)) z171 z185 z172 z160 z186 z27 (fun w => c551 w y70))) (obtainBit (fun w => c373 y40 w z100 (fun w => c385 (fun w => c157 w z8) (fun w => c190 w z27) w)))
  have c944 : v.l 10 → ¬ (¬ v.t 28 ∧ ¬ v.l 28) → ¬ v.x 26 7 → ¬ (v.x 0 10 ∧ v.l 10) → ¬ v.x 11 7 → ¬ (v.x 15 10 ∧ v.l 10) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (v.x 10 22 ∧ v.l 10) → ¬ (¬ v.t 13 ∧ ¬ v.l 13) → ¬ (v.x 1 25 ∧ v.l 25) → ¬ (v.x 2 13 ∧ ¬ v.l 13) → ¬ (v.x 1 28 ∧ ¬ v.l 28) → ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) → ¬ (v.x 17 13 ∧ ¬ v.l 13) → v.t 10 → False := fun y70 z182 z27 z154 z8 z160 z171 z172 z181 z156 z183 z184 z185 z186 y40 =>
    let y100 : v.g 10 := obtainBit (fun w => c943 w y70 z27 z154 z8 z160 z171 z172 z181 z156 z183 z184 z185 z186 z182 y40)
    c563 (obtainBit (fun w => c636 (fun w => c526 w y40) z181 (fun w => c529 w (obtainBit (fun w => c382 y70 w y100))) z182 z154 z183 z8 (fun w => c533 w y70) z156 z184 w z171 z185 z172 z160 z186 z27 (fun w => c551 w y70))) (fun w => c189 w (fun w => c376 y40 w y100 (fun w => c385 (fun w => c157 w z8) (fun w => c190 w z27) w)))
  have c945 : v.g 10 → ¬ v.l 10 → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ v.x 11 7 → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ v.x 26 7 → v.g 13 → v.l 13 → False := fun y100 z70 z148 z8 z144 z27 y103 y73 =>
    let z153 : ¬ (¬ v.t 25 ∧ v.l 25) := (fun w => c556 w (fun w => c380 z70 w y100))
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z56 : ¬ v.t 26 := (fun w => c190 w z27)
    let z101 : ¬ v.g 11 := (fun w => c385 z41 z56 w)
    let z102 : ¬ v.g 12 := (fun w => c386 z41 z56 z101 w)
    let z145 : ¬ (v.x 4 25 ∧ ¬ v.l 25) := (fun w => c536 w (fun w => c189 w (fun w => c376 (obtainBit (fun w => c863 w z102 y103)) w y100 z101)))
    let z42 : ¬ v.t 12 := (fun w => c940 w z144 z148 z8 z153 z145 z27 z70 y73 y103)
    let z72 : ¬ v.l 12 := (fun w => c415 y103 w z42 y73)
    c615 (obtainBit (fun w => c622 (fun w => c554 w z70) (fun w => c619 w z72) z153 (fun w => c620 w (obtainBit (fun w => c403 z42 w z102 y103))) (fun w => c530 w (fun w => c929 w y103)) z8 (fun w => c611 w (fun w => c160 w z42)) z144 z145 (fun w => c602 w (fun w => c882 w z102 y103)) z148 (fun w => c604 w (fun w => c877 w z102 y103)) (fun w => c548 w (fun w => c893 w z102 y103)) z27 w)) (obtainBit (fun w => c412 z72 w z102)) z70
  have c946 : v.g 13 → ¬ v.x 26 7 → ¬ v.x 11 7 → ¬ (v.x 10 13 ∧ ¬ v.l 10) → v.l 13 → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (¬ v.t 13 ∧ ¬ v.l 13) → ¬ (v.x 1 25 ∧ v.l 25) → ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) → ¬ (v.x 17 13 ∧ ¬ v.l 13) → False := fun y103 z27 z8 z148 y73 z144 z181 z156 z185 z186 =>
    let y88 : v.l 28 := obtainBit (fun w => c433 y73 w y103)
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z56 : ¬ v.t 26 := (fun w => c190 w z27)
    let z101 : ¬ v.g 11 := (fun w => c385 z41 z56 w)
    let z102 : ¬ v.g 12 := (fun w => c386 z41 z56 z101 w)
    let y40 : v.t 10 := obtainBit (fun w => c863 w z102 y103)
    let z70 : ¬ v.l 10 := (fun w => c944 w (fun w => c626 w y88) z27 (fun w => c557 w (fun w => c929 w y103)) z8 (fun w => c569 w (fun w => c893 w z102 y103)) (fun w => c597 w (fun w => c882 w z102 y103)) (fun w => c599 w (fun w => c877 w z102 y103)) z181 z156 (fun w => c628 w y73) (fun w => c630 w y88) z185 z186 y40)
    let z100 : ¬ v.g 10 := (fun w => c945 w z70 z148 z8 z144 z27 y103 y73)
    c941 (obtainBit (fun w => c378 z70 w z100)) (fun w => c555 w (obtainBit (fun w => c373 y40 w z100 z101))) z148 z8 z27 z100 y103 y73
  have c947 : v.x 1 28 → ¬ v.g 8 → ¬ v.t 22 → ¬ v.t 6 → v.t 4 → False := fun y13 z98 z52 z36 y34 =>
    let z51 : ¬ v.t 21 := (fun w => c179 w (fun w => c78 y13 w))
    let z33 : ¬ v.t 3 := (fun w => c124 w (fun w => c13 w y13))
    let z48 : ¬ v.t 18 := (fun w => c173 w (fun w => c77 y13 w))
    c849 (fun w => c322 w z52 (fun w => c301 z36 z51 (fun w => c300 z36 z51 w) w) z98) (fun w => c250 z33 z48 (fun w => c249 z33 z48 w) w) y34
  have c948 : ¬ v.t 28 → ¬ v.l 28 → ¬ (¬ v.t 16 ∧ v.l 16) → ¬ (v.x 3 1 ∧ v.l 1) → ¬ (v.x 6 1 ∧ v.l 1) → ¬ (v.x 14 1 ∧ ¬ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (v.x 18 1 ∧ v.l 1) → ¬ (v.x 21 1 ∧ v.l 1) → ¬ (v.x 29 1 ∧ ¬ v.l 1) → ¬ (v.x 10 13 ∧ ¬ v.l 13) → ¬ (v.x 1 28 ∧ (v.l 1 ↔ v.l 28)) → ¬ (v.x 1 25 ∧ v.l 1) → ¬ (v.x 17 13 ∧ ¬ v.l 13) → v.t 13 → ¬ (¬ v.t 1 ∧ v.l 1) → ¬ v.g 13 → False := fun z58 z88 z205 z206 z207 z208 z209 z211 z212 z213 z214 z228 z230 z231 z186 y43 z204 z103 =>
    c859 (obtainBit (fun w => c424 y43 z58 z103 w)) z88 z204 z205 z206 z207 z208 z209 z211 z212 z213 z214 z228 z230 z231 z186 y43 z58
  have c949 : v.x 4 25 → ¬ v.t 22 → ¬ v.t 6 → v.x 1 28 → False := fun y14 z52 z36 y13 =>
    c947 y13 (fun w => c334 (fun w => c145 w (fun w => c33 w y14)) (fun w => c183 w (fun w => c80 y14 w)) w) z52 z36 (obtainBit (fun w => c128 y14 w))
  have c950 : v.t 4 → ¬ v.g 4 → ¬ v.t 25 → v.t 10 → v.g 10 → False := fun y34 z94 z55 y40 y100 =>
    let y26 : v.x 24 7 := obtainBit (fun w => c185 (obtainBit (fun w => c857 y100 w z94 z55 y40 y34)) w)
    c283 (fun w => c130 w (fun w => c24 w y26)) (fun w => c177 w (fun w => c106 w y26)) (obtainBit (fun w => c271 y34 (fun w => c175 w (fun w => c95 w y26)) z94 w))
  have c951 : ¬ v.x 26 7 → ¬ v.x 11 7 → ¬ (v.x 3 1 ∧ v.l 1) → ¬ (v.x 6 1 ∧ v.l 1) → ¬ (v.x 14 1 ∧ ¬ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (v.x 18 1 ∧ v.l 1) → ¬ (v.x 21 1 ∧ v.l 1) → ¬ (v.x 29 1 ∧ ¬ v.l 1) → ¬ (v.x 10 13 ∧ ¬ v.l 13) → ¬ (v.x 1 28 ∧ (v.l 1 ↔ v.l 28)) → ¬ (v.x 1 25 ∧ v.l 1) → ¬ (v.x 17 13 ∧ ¬ v.l 13) → v.t 13 → ¬ (¬ v.t 1 ∧ v.l 1) → v.l 13 → ¬ (¬ v.t 16 ∧ v.l 16) → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) → False := fun z27 z8 z206 z207 z208 z209 z211 z212 z213 z214 z228 z230 z231 z186 y43 z204 y73 z205 z148 z185 =>
    let z183 : ¬ (v.x 2 13 ∧ ¬ v.l 13) := (fun w => c628 w y73)
    let z187 : ¬ (¬ v.t 13 ∧ v.l 13) := (fun w => c637 w y43)
    let z12 : ¬ v.x 1 25 := (fun w => c942 w z27 z8 z185 z186 z148 y73 y43)
    let z103 : ¬ v.g 13 := (fun w => c946 w z27 z8 z148 y73 (fun w => c534 w z12) (fun w => c623 w y43) (fun w => c561 w z12) z185 z186)
    let z88 : ¬ v.l 28 := (fun w => c435 y73 w z103)
    let z188 : ¬ (¬ v.t 28 ∧ v.l 28) := (fun w => c640 w z88)
    let z52 : ¬ v.t 22 := (fun w => c181 w (fun w => c844 w z183 z186 z187 z188 z204 z205 z206 z207 z208 z209 z211 z212 z213 z214 z228 z230 z231))
    let z36 : ¬ v.t 6 := (fun w => c132 w (fun w => c835 w z103 y43))
    let y13 : v.x 1 28 := obtainBit (fun w => c194 (obtainBit (fun w => c948 w z88 z205 z206 z207 z208 z209 z211 z212 z213 z214 z228 z230 z231 z186 y43 z204 z103)) w)
    let z51 : ¬ v.t 21 := (fun w => c179 w (fun w => c78 y13 w))
    let z33 : ¬ v.t 3 := (fun w => c124 w (fun w => c13 w y13))
    let z48 : ¬ v.t 18 := (fun w => c173 w (fun w => c77 y13 w))
    let z55 : ¬ v.t 25 := (fun w => c187 w z12 (fun w => c949 w z52 z36 y13))
    let y40 : v.t 10 := obtainBit (fun w => c842 w z183 z186 z187 z188 z204 z205 z206 z207 z208 z209 z211 z212 z213 z214 z228 z230 z231)
    let y100 : v.g 10 := obtainBit (fun w => c373 y40 z55 w (fun w => c385 (fun w => c157 w z8) (fun w => c190 w z27) w))
    let z34 : ¬ v.t 4 := (fun w => c950 w (fun w => c250 z33 z48 (fun w => c249 z33 z48 w) w) z55 y40 y100)
    let z37 : ¬ v.t 7 := (fun w => c322 w z52 (fun w => c301 z36 z51 (fun w => c300 z36 z51 w) w) (fun w => c334 (fun w => c145 w (fun w => c127 w z34)) (fun w => c183 w (fun w => c129 w z34)) w))
    c352 (fun w => c147 w (fun w => c136 w z37)) (fun w => c185 w (fun w => c143 w z37)) (fun w => c866 y40 w) y100
  have c952 : ¬ v.g 13 → ¬ v.g 8 → v.t 7 → ¬ v.g 6 → ¬ (v.x 17 13 ∧ ¬ v.l 13) → ¬ (¬ v.t 1 ∧ v.l 1) → ¬ (¬ v.t 16 ∧ v.l 16) → ¬ (v.x 3 1 ∧ v.l 1) → ¬ (v.x 6 1 ∧ v.l 1) → ¬ (v.x 14 1 ∧ ¬ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (v.x 18 1 ∧ v.l 1) → ¬ (v.x 21 1 ∧ v.l 1) → ¬ (v.x 29 1 ∧ ¬ v.l 1) → ¬ (v.x 10 13 ∧ ¬ v.l 13) → ¬ (v.x 1 28 ∧ (v.l 1 ↔ v.l 28)) → ¬ (v.x 1 25 ∧ v.l 1) → v.t 13 → v.l 13 → False := fun z103 z98 y37 z96 z186 z204 z205 z206 z207 z208 z209 z211 z212 z213 z214 z228 z230 z231 y43 y73 =>
    let z88 : ¬ v.l 28 := (fun w => c435 y73 w z103)
    c301 (fun w => c132 w (fun w => c835 w z103 y43)) (fun w => c179 w (fun w => c78 (obtainBit (fun w => c194 (obtainBit (fun w => c948 w z88 z205 z206 z207 z208 z209 z211 z212 z213 z214 z228 z230 z231 z186 y43 z204 z103)) w)) w)) z96 (obtainBit (fun w => c322 y37 (fun w => c181 w (fun w => c844 w (fun w => c628 w y73) z186 (fun w => c637 w y43) (fun w => c640 w z88) z204 z205 z206 z207 z208 z209 z211 z212 z213 z214 z228 z230 z231)) w z98))
  have c953 : ¬ v.l 7 → ¬ (¬ v.t 12 ∧ v.l 12) → ¬ v.x 1 25 → ¬ v.x 10 13 → ¬ v.x 23 4 → ¬ v.x 15 10 → ¬ v.x 4 25 → ¬ (v.x 11 7 ∧ v.l 7) → ¬ (v.x 7 16 ∧ ¬ v.l 7) → ¬ (v.x 1 7 ∧ ¬ v.l 7) → ¬ (v.x 5 7 ∧ ¬ v.l 7) → ¬ (¬ v.t 7 ∧ v.l 7) → ¬ v.x 8 4 → ¬ (v.x 7 10 ∧ v.l 7) → ¬ (v.x 10 22 ∧ v.l 22) → ¬ (v.x 20 7 ∧ ¬ v.l 7) → ¬ (v.x 24 7 ∧ v.l 7) → ¬ (v.x 9 7 ∧ v.l 7) → ¬ (v.x 7 19 ∧ ¬ v.l 7) → ¬ v.x 0 10 → ¬ (¬ v.t 27 ∧ v.l 27) → ¬ (v.x 12 10 ∧ ¬ v.l 12) → ¬ (v.x 27 10 ∧ ¬ v.l 27) → v.g 7 → False := fun z67 z179 z12 z18 z25 z20 z14 z130 z116 z113 z127 z124 z6 z133 z135 z136 z138 z129 z158 z1 z180 z240 z241 y97 =>
    c775 z124 z179 (fun w => c498 w (fun w => c329 z67 w y97)) z180 z1 z127 z6 z129 z130 z240 z113 z12 z14 z133 z116 z158 z18 z135 z20 z136 z25 z138 (fun w => c524 w z67) z241
  have c954 : v.l 7 → ¬ v.x 1 25 → ¬ v.x 4 25 → ¬ v.x 8 4 → ¬ v.x 15 10 → ¬ v.x 23 4 → ¬ (¬ v.t 28 ∧ ¬ v.l 28) → ¬ (v.x 5 7 ∧ v.l 7) → ¬ (¬ v.t 7 ∧ ¬ v.l 7) → ¬ (v.x 11 7 ∧ ¬ v.l 7) → ¬ (v.x 7 10 ∧ ¬ v.l 7) → ¬ (v.x 10 22 ∧ ¬ v.l 22) → ¬ (v.x 20 7 ∧ v.l 7) → ¬ (v.x 24 7 ∧ ¬ v.l 7) → ¬ (v.x 9 7 ∧ ¬ v.l 7) → ¬ (v.x 1 7 ∧ v.l 7) → ¬ (v.x 7 16 ∧ v.l 7) → ¬ (v.x 7 19 ∧ v.l 7) → ¬ (¬ v.t 13 ∧ ¬ v.l 13) → ¬ v.x 0 10 → ¬ (v.x 2 13 ∧ ¬ v.l 13) → ¬ (v.x 1 28 ∧ ¬ v.l 28) → ¬ (v.x 17 13 ∧ ¬ v.l 13) → ¬ (v.x 10 13 ∧ v.l 13) → v.g 7 → False := fun y67 z12 z14 z6 z20 z25 z182 z109 z106 z112 z115 z118 z119 z121 z111 z131 z134 z147 z181 z1 z183 z184 z186 z224 y97 =>
    c772 z106 z181 (fun w => c460 w (obtainBit (fun w => c331 y67 w y97))) z182 z1 z183 z109 z6 z111 z112 z131 z12 z184 z14 z115 z134 z147 z224 z118 z20 z186 z119 z25 z121 (fun w => c489 w y67)
  have c955 : (¬ v.t 12 ∧ v.l 12) → v.g 13 → v.l 13 → False := fun y179 y103 y73 =>
    c415 y103 (obtainBit (fun w => c619 y179 w)) (fun w => c618 y179 w) y73
  have c959 : ¬ v.l 4 → ¬ (¬ v.t 27 ∧ v.l 27) → ¬ v.x 10 13 → ¬ (v.x 7 19 ∧ v.l 19) → ¬ v.x 0 10 → ¬ v.x 15 10 → ¬ v.x 7 16 → ¬ (¬ v.t 4 ∧ v.l 4) → ¬ (v.x 4 25 ∧ v.l 4) → ¬ (v.x 8 4 ∧ v.l 4) → ¬ (¬ v.t 12 ∧ v.l 12) → ¬ v.x 1 7 → ¬ (v.x 12 10 ∧ ¬ v.l 12) → ¬ (v.x 27 10 ∧ ¬ v.l 27) → v.g 4 → False := fun z64 z180 z18 z169 z1 z20 z16 z123 z114 z110 z179 z11 z240 z241 y94 =>
    c769 z123 z179 (fun w => c496 w (fun w => c278 z64 w y94)) z180 z1 (fun w => c902 w y94) z110 z240 z11 (fun w => c860 w y94) z114 z16 z169 z18 z20 (fun w => c898 w y94) (fun w => c485 w z64) z241
  have c960 : v.l 4 → ¬ (v.x 8 4 ∧ ¬ v.l 4) → ¬ v.x 1 7 → ¬ v.x 7 16 → ¬ (¬ v.t 4 ∧ ¬ v.l 4) → ¬ v.x 0 10 → ¬ (¬ v.t 28 ∧ ¬ v.l 28) → ¬ (v.x 4 25 ∧ ¬ v.l 4) → ¬ (v.x 7 19 ∧ ¬ v.l 19) → ¬ (¬ v.t 13 ∧ ¬ v.l 13) → ¬ v.x 15 10 → ¬ (v.x 2 13 ∧ ¬ v.l 13) → ¬ (v.x 1 28 ∧ ¬ v.l 28) → ¬ (v.x 17 13 ∧ ¬ v.l 13) → ¬ (v.x 10 13 ∧ v.l 13) → v.g 4 → False := fun y64 z128 z11 z16 z105 z1 z182 z132 z165 z181 z20 z183 z184 z186 z224 y94 =>
    c758 z105 z181 (fun w => c458 w (obtainBit (fun w => c280 y64 w y94))) z182 z1 z183 (fun w => c902 w y94) z128 z11 (fun w => c860 w y94) z184 z132 z16 z165 z224 z20 z186 (fun w => c898 w y94) (fun w => c520 w y64)
  have c961 : (¬ v.t 27 ∧ v.l 27) → ¬ v.g 12 → v.g 13 → v.l 13 → False := fun y180 z102 y103 y73 =>
    c418 (obtainBit (fun w => c413 y103 w (obtainBit (fun w => c403 w (fun w => c620 y180 w) z102 y103)) y73)) (obtainBit (fun w => c621 y180 w)) z102
  have c963 : v.l 4 → ¬ (v.x 4 25 ∧ ¬ v.l 4) → ¬ v.x 7 16 → ¬ (¬ v.t 4 ∧ ¬ v.l 4) → ¬ v.x 0 10 → ¬ (¬ v.t 28 ∧ ¬ v.l 28) → ¬ v.x 1 7 → ¬ (v.x 7 19 ∧ ¬ v.l 19) → ¬ (¬ v.t 13 ∧ ¬ v.l 13) → ¬ v.x 15 10 → ¬ (v.x 2 13 ∧ ¬ v.l 13) → ¬ (v.x 1 28 ∧ ¬ v.l 28) → ¬ (v.x 17 13 ∧ ¬ v.l 13) → ¬ (v.x 10 13 ∧ v.l 13) → v.g 4 → False := fun y64 z132 z16 z105 z1 z182 z11 z165 z181 z20 z183 z184 z186 z224 y94 =>
    c960 y64 (fun w => c502 w y64) z11 z16 z105 z1 z182 z132 z165 z181 z20 z183 z184 z186 z224 y94
  have c964 : ¬ v.x 4 25 → v.g 13 → ¬ (v.x 7 19 ∧ v.l 19) → ¬ v.x 7 16 → ¬ (¬ v.t 4 ∧ v.l 4) → ¬ v.x 1 7 → ¬ (v.x 12 10 ∧ ¬ v.l 12) → ¬ (v.x 27 10 ∧ ¬ v.l 27) → v.g 4 → ¬ (¬ v.t 4 ∧ ¬ v.l 4) → ¬ (v.x 7 19 ∧ ¬ v.l 19) → ¬ (¬ v.t 13 ∧ ¬ v.l 13) → ¬ (v.x 17 13 ∧ ¬ v.l 13) → ¬ (v.x 10 13 ∧ v.l 13) → ¬ v.x 10 13 → v.l 13 → v.t 26 → ¬ v.t 11 → ¬ v.g 10 → v.t 10 → False := fun z14 y103 z169 z16 z123 z11 z240 z241 y94 z105 z165 z181 z186 z224 z18 y73 y56 z41 z100 y40 =>
    let z1 : ¬ v.x 0 10 := (fun w => c929 w y103)
    let y88 : v.l 28 := obtainBit (fun w => c433 y73 w y103)
    let z20 : ¬ v.x 15 10 := (fun w => c930 w y103)
    let z64 : ¬ v.l 4 := (fun w => c963 w (fun w => c509 w z14) z16 z105 z1 (fun w => c626 w y88) z11 z165 z181 z20 (fun w => c628 w y73) (fun w => c630 w y88) z186 z224 y94)
    let z12 : ¬ v.x 1 25 := (fun w => c860 w y94)
    c961 (obtainBit (fun w => c769 z123 (fun w => c955 w y103 y73) (fun w => c496 w (fun w => c278 z64 w y94)) w z1 (fun w => c902 w y94) (fun w => c464 w z64) z240 z11 z12 (fun w => c471 w z14) z16 z169 z18 z20 (fun w => c898 w y94) (fun w => c485 w z64) z241)) (fun w => c389 z41 y56 (obtainBit (fun w => c373 y40 (fun w => c187 w z12 z14) z100 w)) w) y103 y73
  have c971 : v.x 10 22 → v.g 13 → False := fun y19 y103 =>
    let z42 : ¬ v.t 12 := (fun w => c159 w (fun w => c52 w y19))
    let z57 : ¬ v.t 27 := (fun w => c192 w (fun w => c102 y19 w))
    c403 z42 z57 (fun w => c402 z42 z57 w) y103
  have c975 : v.t 4 → v.t 25 → v.g 13 → v.x 11 7 → False := fun y34 y55 y103 y8 =>
    let y94 : v.g 4 := obtainBit (fun w => c886 y8 w y34)
    let z35 : ¬ v.t 5 := (fun w => c130 w (fun w => c18 w y8))
    let z50 : ¬ v.t 20 := (fun w => c177 w (fun w => c47 y8 w))
    c850 (obtainBit (fun w => c187 y55 (fun w => c887 w y34 y103) w)) (obtainBit (fun w => c322 (obtainBit (fun w => c137 y8 w)) (fun w => c181 w (fun w => c971 w y103)) (fun w => c301 (fun w => c132 w (fun w => c902 w y94)) (fun w => c179 w (fun w => c898 w y94)) (fun w => c284 z35 z50 (fun w => c283 z35 z50 w) w) w) w))
  have c977 : v.x 1 25 → ¬ v.g 6 → v.g 7 → False := fun y12 z96 y97 =>
    c301 (fun w => c132 w (fun w => c28 w y12)) (fun w => c179 w (fun w => c75 y12 w)) z96 y97
  have c980 : (v.x 27 10 ∧ v.l 27) → ¬ v.g 12 → v.g 13 → ¬ v.l 13 → False := fun y239 z102 y103 z73 =>
    c418 (obtainBit (fun w => c411 y103 w (fun w => c159 w (fun w => c54 w (obtainBit (fun w => c762 y239 w)))) z73)) (obtainBit (fun w => c763 y239 w)) z102
  have c981 : (v.x 12 10 ∧ v.l 12) → v.g 13 → ¬ v.l 13 → False := fun y238 y103 z73 =>
    c417 y103 (obtainBit (fun w => c761 y238 w)) (obtainBit (fun w => c160 (obtainBit (fun w => c760 y238 w)) w)) z73
  have c983 : v.t 4 → ¬ (v.x 4 25 ∧ ¬ v.l 4) → ¬ v.x 10 13 → ¬ (¬ v.t 27 ∧ ¬ v.l 27) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ v.x 0 10 → ¬ v.x 1 25 → ¬ v.x 15 10 → ¬ v.x 1 7 → ¬ (v.x 12 10 ∧ v.l 12) → ¬ (v.x 27 10 ∧ v.l 27) → ¬ (v.x 4 25 ∧ v.l 4) → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (¬ v.t 12 ∧ ¬ v.l 12) → ¬ (v.x 2 13 ∧ v.l 13) → ¬ (v.x 1 28 ∧ v.l 28) → ¬ (v.x 17 13 ∧ v.l 13) → v.x 11 7 → False := fun y34 z132 z18 z176 z188 z1 z12 z20 z11 z238 z239 z114 z187 z175 z189 z190 z191 y8 =>
    let z17 : ¬ v.x 7 19 := (fun w => c46 y8 w)
    let y94 : v.g 4 := obtainBit (fun w => c886 y8 w y34)
    c902 (obtainBit (fun w => c901 w z1 z11 z18 (fun w => c45 y8 w) z20 (fun w => c453 w y34) z12 z132 (fun w => c581 w z17) z175 z176 z238 z239 y94 z114 (fun w => c491 w y34) (fun w => c591 w z17) z187 z188 z189 z190 z191 (fun w => c730 w z18))) y94
  have c984 : v.x 11 7 → ¬ (v.x 7 10 ∧ ¬ v.l 7) → ¬ (¬ v.t 27 ∧ ¬ v.l 27) → ¬ v.x 0 10 → ¬ v.x 15 10 → ¬ (v.x 10 22 ∧ ¬ v.l 22) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ (¬ v.t 12 ∧ ¬ v.l 12) → ¬ (v.x 12 10 ∧ v.l 12) → ¬ v.x 10 13 → ¬ (v.x 27 10 ∧ v.l 27) → ¬ (v.x 7 10 ∧ v.l 7) → ¬ (v.x 10 22 ∧ v.l 22) → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ (v.x 2 13 ∧ v.l 13) → ¬ (v.x 1 28 ∧ v.l 28) → ¬ (v.x 17 13 ∧ v.l 13) → v.t 10 → ¬ v.g 12 → ¬ v.t 22 → ¬ v.x 1 25 → False := fun y8 z115 z176 z1 z20 z118 z188 z175 z238 z18 z239 z133 z135 z187 z189 z190 z191 y40 z102 z52 z12 =>
    let z39 : ¬ v.t 9 := (fun w => c147 w (fun w => c35 w y8))
    let z54 : ¬ v.t 24 := (fun w => c185 w (fun w => c48 y8 w))
    let z27 : ¬ v.x 26 7 := (fun w => c49 y8 w)
    let z56 : ¬ v.t 26 := (fun w => c190 w z27)
    let z14 : ¬ v.x 4 25 := (fun w => c189 w (fun w => c375 y40 w (fun w => c352 z39 z54 (fun w => c351 z39 z54 w) w) (obtainBit (fun w => c390 (obtainBit (fun w => c158 y8 w)) z56 w z102))))
    let z11 : ¬ v.x 1 7 := (fun w => c43 y8 w)
    let z34 : ¬ v.t 4 := (fun w => c983 w (fun w => c509 w z14) z18 z176 z188 z1 z12 z20 z11 z238 z239 (fun w => c471 w z14) z187 z175 z189 z190 z191 y8)
    let z17 : ¬ v.x 7 19 := (fun w => c46 y8 w)
    c937 y8 z1 z18 z20 (fun w => c129 w z34) z14 (fun w => c127 w z34) z115 z118 (fun w => c507 w z11) (fun w => c541 w z17) z175 z176 z238 z239 (fun w => c523 w z27) (fun w => c469 w z11) z133 z135 (fun w => c565 w z17) z187 z188 z189 z190 z191 (fun w => c730 w z18) y40 z102 z56 z52
  have c985 : ¬ v.t 4 → ¬ v.x 11 7 → ¬ v.x 1 25 → ¬ (v.x 7 10 ∧ v.l 7) → v.g 13 → ¬ v.x 10 13 → ¬ (v.x 7 10 ∧ ¬ v.l 7) → ¬ (v.x 27 10 ∧ v.l 27) → ¬ v.l 13 → False := fun z34 z8 z12 z133 y103 z18 z115 z239 z73 =>
    let z144 : ¬ (v.x 1 25 ∧ ¬ v.l 25) := (fun w => c534 w z12)
    let z185 : ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) := (fun w => c631 w z18)
    let z187 : ¬ (¬ v.t 13 ∧ v.l 13) := (fun w => c638 w z73)
    let z88 : ¬ v.l 28 := (fun w => c431 z73 w y103)
    let z188 : ¬ (¬ v.t 28 ∧ v.l 28) := (fun w => c640 w z88)
    let z189 : ¬ (v.x 2 13 ∧ v.l 13) := (fun w => c642 w z73)
    let z190 : ¬ (v.x 1 28 ∧ v.l 28) := (fun w => c644 w z88)
    let z191 : ¬ (v.x 17 13 ∧ v.l 13) := (fun w => c646 w z73)
    let z156 : ¬ (v.x 1 25 ∧ v.l 25) := (fun w => c561 w z12)
    let z159 : ¬ (v.x 10 13 ∧ v.l 10) := (fun w => c567 w z18)
    let y27 : v.x 26 7 := obtainBit (fun w => c897 w z8 z144 z185 z187 z188 z189 z190 z191 z156 z159 z73 y103)
    let y37 : v.t 7 := obtainBit (fun w => c144 y27 w)
    let z25 : ¬ v.x 23 4 := (fun w => c129 w z34)
    let z16 : ¬ v.x 7 16 := (fun w => c93 w y27)
    let z11 : ¬ v.x 1 7 := (fun w => c927 w z188 z187 z185 z189 z190 z191 z159 z73 y103)
    let z4 : ¬ v.x 5 7 := (fun w => c922 w z144 z185 z187 z188 z189 z190 z191 z156 z159 z73 y103)
    let z6 : ¬ v.x 8 4 := (fun w => c127 w z34)
    let z19 : ¬ v.x 10 22 := (fun w => c971 w y103)
    let z23 : ¬ v.x 20 7 := (fun w => c920 w z144 z185 z187 z188 z189 z190 z191 z156 z159 z73 y103)
    let z17 : ¬ v.x 7 19 := (fun w => c96 w y27)
    c917 z8 (fun w => c493 w y37) (fun w => c128 w z34) (fun w => c929 w y103) (fun w => c930 w y103) z25 (fun w => c475 w z16) z12 (fun w => c469 w z11) (fun w => c499 w z4) z6 z133 (fun w => c515 w z19) (fun w => c517 w z23) (fun w => c565 w z17) z187 z188 z189 z190 z191 (fun w => c730 w z18) (obtainBit (fun w => c322 y37 (fun w => c181 w z19) w (fun w => c334 (fun w => c145 w z6) (fun w => c183 w z25) w))) z18 (fun w => c461 w z4) (fun w => c455 w y37) z115 (fun w => c480 w z19) (fun w => c482 w z23) (fun w => c507 w z11) (fun w => c513 w z16) (fun w => c541 w z17) (fun w => c931 w z73 y103) (fun w => c981 w y103 z73) z239 z73 y103
  have c986 : ¬ v.g 12 → v.g 13 → ¬ v.x 1 25 → ¬ v.x 10 13 → ¬ v.l 13 → False := fun z102 y103 z12 z18 z73 =>
    let z15 : ¬ v.x 7 10 := (fun w => c882 w z102 y103)
    let z115 : ¬ (v.x 7 10 ∧ ¬ v.l 7) := (fun w => c473 w z15)
    let z176 : ¬ (¬ v.t 27 ∧ ¬ v.l 27) := (fun w => c904 w y103 z73)
    let z1 : ¬ v.x 0 10 := (fun w => c929 w y103)
    let z20 : ¬ v.x 15 10 := (fun w => c893 w z102 y103)
    let z19 : ¬ v.x 10 22 := (fun w => c877 w z102 y103)
    let z88 : ¬ v.l 28 := (fun w => c431 z73 w y103)
    let z188 : ¬ (¬ v.t 28 ∧ v.l 28) := (fun w => c640 w z88)
    let z175 : ¬ (¬ v.t 12 ∧ ¬ v.l 12) := (fun w => c931 w z73 y103)
    let z238 : ¬ (v.x 12 10 ∧ v.l 12) := (fun w => c981 w y103 z73)
    let z239 : ¬ (v.x 27 10 ∧ v.l 27) := (fun w => c980 w z102 y103 z73)
    let z133 : ¬ (v.x 7 10 ∧ v.l 7) := (fun w => c511 w z15)
    let z187 : ¬ (¬ v.t 13 ∧ v.l 13) := (fun w => c638 w z73)
    let z189 : ¬ (v.x 2 13 ∧ v.l 13) := (fun w => c642 w z73)
    let z190 : ¬ (v.x 1 28 ∧ v.l 28) := (fun w => c644 w z88)
    let z191 : ¬ (v.x 17 13 ∧ v.l 13) := (fun w => c646 w z73)
    let z52 : ¬ v.t 22 := (fun w => c181 w z19)
    let z8 : ¬ v.x 11 7 := (fun w => c984 w z115 z176 z1 z20 (fun w => c480 w z19) z188 z175 z238 z18 z239 z133 (fun w => c515 w z19) z187 z189 z190 z191 (obtainBit (fun w => c863 w z102 y103)) z102 z52 z12)
    let y34 : v.t 4 := obtainBit (fun w => c985 w z8 z12 z133 y103 z18 z115 z239 z73)
    let z185 : ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) := (fun w => c631 w z18)
    let z159 : ¬ (v.x 10 13 ∧ v.l 10) := (fun w => c567 w z18)
    let z11 : ¬ v.x 1 7 := (fun w => c927 w z188 z187 z185 z189 z190 z191 z159 z73 y103)
    let z144 : ¬ (v.x 1 25 ∧ ¬ v.l 25) := (fun w => c534 w z12)
    let z156 : ¬ (v.x 1 25 ∧ v.l 25) := (fun w => c561 w z12)
    let y27 : v.x 26 7 := obtainBit (fun w => c897 w z8 z144 z185 z187 z188 z189 z190 z191 z156 z159 z73 y103)
    let z16 : ¬ v.x 7 16 := (fun w => c93 w y27)
    let z228 : ¬ (v.x 10 13 ∧ ¬ v.l 13) := (fun w => c730 w z18)
    let y94 : v.g 4 := obtainBit (fun w => c892 w y34 z159 z185 z187 z188 z189 z190 z191 z73 y103)
    let z5 : ¬ v.x 6 1 := (fun w => c902 w y94)
    let y64 : v.l 4 := obtainBit (fun w => c911 w z11 z20 z1 z16 z187 z188 z189 z190 z191 z228 y94)
    let z24 : ¬ v.x 21 1 := (fun w => c898 w y94)
    let z35 : ¬ v.t 5 := (fun w => c130 w (fun w => c922 w z144 z185 z187 z188 z189 z190 z191 z156 z159 z73 y103))
    let z50 : ¬ v.t 20 := (fun w => c177 w (fun w => c920 w z144 z185 z187 z188 z189 z190 z191 z156 z159 z73 y103))
    c764 (fun w => c453 w y34) z175 (fun w => c910 w z11 z20 z1 z16 z187 z188 z189 z190 z191 z228 y94) z176 z1 z5 (fun w => c502 w y64) z238 z11 z12 (fun w => c509 w (fun w => c850 w (obtainBit (fun w => c322 (obtainBit (fun w => c144 y27 w)) z52 (fun w => c301 (fun w => c132 w z5) (fun w => c179 w z24) (fun w => c284 z35 z50 (fun w => c283 z35 z50 w) w) w) w)))) z16 (fun w => c581 w (fun w => c96 w y27)) z18 z20 z24 (fun w => c520 w y64) z239
  have c987 : v.g 13 → ¬ v.x 1 25 → ¬ v.l 13 → ¬ v.x 10 13 → False := fun y103 z12 z73 z18 =>
    let y102 : v.g 12 := obtainBit (fun w => c986 w y103 z12 z18 z73)
    let z42 : ¬ v.t 12 := (fun w => c417 y103 (obtainBit (fun w => c414 w (obtainBit (fun w => c905 y102 w z73 y103)) y102)) w z73)
    c406 z42 (obtainBit (fun w => c402 z42 w y102)) y102 y103
  have c988 : v.x 3 1 → ¬ v.g 13 → v.t 13 → False := fun y3 z103 y43 =>
    c436 (fun w => c165 w (fun w => c10 y3 w)) (fun w => c196 w (fun w => c16 y3 w)) (obtainBit (fun w => c424 y43 (fun w => c194 w (fun w => c13 y3 w)) z103 w))
  have c989 : v.x 18 1 → ¬ v.g 13 → v.t 13 → False := fun y22 z103 y43 =>
    c436 (fun w => c165 w (fun w => c58 w y22)) (fun w => c196 w (fun w => c105 y22 w)) (obtainBit (fun w => c424 y43 (fun w => c194 w (fun w => c77 w y22)) z103 w))
  have c990 : v.t 10 → ¬ v.t 25 → ¬ v.g 11 → v.t 4 → ¬ v.g 4 → False := fun y40 z55 z101 y34 z94 =>
    c950 y34 z94 z55 y40 (obtainBit (fun w => c373 y40 z55 w z101))
  have c991 : v.x 9 7 → v.t 4 → ¬ v.g 4 → False := fun y7 y34 z94 =>
    c283 (fun w => c130 w (fun w => c17 w y7)) (fun w => c177 w (fun w => c40 y7 w)) (obtainBit (fun w => c271 y34 (fun w => c175 w (fun w => c39 y7 w)) z94 w))
  have c994 : v.x 24 7 → v.g 5 → False := fun y26 y95 =>
    c283 (fun w => c130 w (fun w => c24 w y26)) (fun w => c177 w (fun w => c106 w y26)) y95
  have c995 : v.l 2 → ¬ v.x 15 10 → ¬ v.x 3 1 → ¬ v.x 18 1 → ¬ v.x 1 25 → ¬ v.x 7 16 → ¬ v.l 13 → ¬ v.x 6 1 → ¬ v.x 0 10 → ¬ (¬ v.t 13 ∧ ¬ v.l 13) → ¬ (¬ v.t 28 ∧ ¬ v.l 28) → ¬ (v.x 1 28 ∧ ¬ v.l 28) → ¬ v.x 1 7 → ¬ (¬ v.t 17 ∧ ¬ v.l 17) → ¬ (v.x 2 13 ∧ (v.l 2 ↔ v.l 13)) → ¬ v.x 21 1 → v.g 2 → False := fun y62 z20 z3 z22 z12 z16 z73 z5 z1 z181 z182 z184 z11 z222 z223 z24 y92 =>
    c725 (fun w => c714 w y62) z181 z222 z182 z1 z223 z3 z5 z11 z12 z184 z16 (fun w => c721 w z73) z20 (fun w => c723 w (obtainBit (fun w => c246 y62 w y92)) z73) z22 z24
  have c997 : v.x 21 1 → ¬ v.t 14 → v.t 13 → ¬ v.g 13 → False := fun y24 z44 y43 z103 =>
    c436 z44 (fun w => c196 w (fun w => c108 y24 w)) (obtainBit (fun w => c424 y43 (fun w => c194 w (fun w => c78 w y24)) z103 w))
  have c1001 : ¬ v.x 21 1 → ¬ v.x 10 22 → ¬ v.x 11 7 → ¬ v.x 24 7 → v.t 4 → ¬ v.x 1 25 → v.l 28 → v.g 2 → ¬ v.x 3 1 → ¬ v.x 18 1 → ¬ v.l 13 → ¬ v.x 6 1 → ¬ v.x 1 7 → ¬ (¬ v.t 17 ∧ ¬ v.l 17) → ¬ (v.x 2 13 ∧ (v.l 2 ↔ v.l 13)) → ¬ (¬ v.t 13 ∧ ¬ v.l 13) → False := fun z24 z19 z8 z26 y34 z12 y88 y92 z3 z22 z73 z5 z11 z222 z223 z181 =>
    let z33 : ¬ v.t 3 := (fun w => c124 w z3)
    let z48 : ¬ v.t 18 := (fun w => c173 w z22)
    let z94 : ¬ v.g 4 := (fun w => c250 z33 z48 (fun w => c249 z33 z48 w) w)
    let y37 : v.t 7 := obtainBit (fun w => c849 w z94 y34)
    let z36 : ¬ v.t 6 := (fun w => c132 w z5)
    let z51 : ¬ v.t 21 := (fun w => c179 w z24)
    let z14 : ¬ v.x 4 25 := (fun w => c850 w (obtainBit (fun w => c322 y37 (fun w => c181 w z19) (fun w => c301 z36 z51 (fun w => c300 z36 z51 w) w) w)))
    let z7 : ¬ v.x 9 7 := (fun w => c991 w y34 z94)
    let z27 : ¬ v.x 26 7 := (fun w => c885 w z94 y34)
    let z39 : ¬ v.t 9 := (fun w => c147 w z7)
    let z54 : ¬ v.t 24 := (fun w => c185 w z26)
    c152 (obtainBit (fun w => c881 w (fun w => c883 w z94 y34) z26 (fun w => c453 w y34) z11 z24 (fun w => c471 w z14) z8 z5 z7 z27 z19 z94 (fun w => c509 w z14) (fun w => c491 w y34) y37)) (fun w => c373 w (fun w => c187 w z12 z14) (fun w => c352 z39 z54 (fun w => c351 z39 z54 w) w) (fun w => c385 (fun w => c157 w z8) (fun w => c190 w z27) w))
  have c1002 : v.x 21 1 → ¬ v.g 13 → v.t 13 → False := fun y24 z103 y43 =>
    c436 (fun w => c165 w (fun w => c59 w y24)) (fun w => c196 w (fun w => c108 y24 w)) (obtainBit (fun w => c424 y43 (fun w => c194 w (fun w => c78 w y24)) z103 w))
  have c1003 : ¬ v.x 7 16 → ¬ v.x 15 10 → ¬ (¬ v.t 13 ∧ ¬ v.l 13) → ¬ v.x 0 10 → v.l 28 → v.g 2 → ¬ v.x 3 1 → ¬ v.x 18 1 → ¬ v.x 1 25 → ¬ v.l 13 → ¬ v.x 6 1 → ¬ v.x 1 7 → ¬ (¬ v.t 17 ∧ ¬ v.l 17) → ¬ (v.x 2 13 ∧ (v.l 2 ↔ v.l 13)) → ¬ v.x 21 1 → False := fun z16 z20 z181 z1 y88 y92 z3 z22 z12 z73 z5 z11 z222 z223 z24 =>
    let z30 : ¬ v.t 0 := (fun w => c110 w z1)
    let z45 : ¬ v.t 15 := (fun w => c167 w z20)
    let z91 : ¬ v.g 1 := (fun w => c199 z30 z45 (fun w => c198 z30 z45 w) w)
    let y31 : v.t 1 := obtainBit (fun w => c216 w (fun w => c169 w z16) z91 y92)
    let z182 : ¬ (¬ v.t 28 ∧ ¬ v.l 28) := (fun w => c626 w y88)
    let z61 : ¬ v.l 1 := (fun w => c230 y92 w y31 (fun w => c995 w z20 z3 z22 z12 z16 z73 z5 z1 z181 z182 (fun w => c630 w y88) z11 z222 z223 z24 y92))
    c651 (obtainBit (fun w => c738 (fun w => c648 w y31) z181 w z182 z1 (fun w => c642 w z73) (fun w => c652 w z3) (fun w => c654 w z5) (fun w => c657 w z61) (fun w => c658 w z11) (fun w => c733 w z12) (fun w => c737 w z61 y88) (fun w => c665 w z16) (fun w => c721 w z73) z20 (fun w => c646 w z73) (fun w => c667 w z22) (fun w => c669 w z24) (fun w => c672 w z61))) (obtainBit (fun w => c225 z61 w z91))
  have c1004 : v.x 7 16 → ¬ v.t 22 → ¬ v.g 7 → ¬ v.g 4 → False := fun y16 z52 z97 z94 =>
    let z34 : ¬ v.t 4 := (fun w => c883 y16 z94 w)
    c334 (fun w => c145 w (fun w => c127 w z34)) (fun w => c183 w (fun w => c129 w z34)) (obtainBit (fun w => c322 (obtainBit (fun w => c140 y16 w)) z52 z97 w))
  have c1005 : ¬ v.t 4 → v.g 8 → False := fun z34 y98 =>
    c334 (fun w => c145 w (fun w => c127 w z34)) (fun w => c183 w (fun w => c129 w z34)) y98
  have c1006 : v.t 4 → ¬ v.x 10 22 → ¬ v.x 21 1 → ¬ v.x 1 25 → v.l 28 → v.g 2 → ¬ v.x 3 1 → ¬ v.x 18 1 → ¬ v.l 13 → ¬ v.x 6 1 → ¬ v.x 1 7 → ¬ (¬ v.t 17 ∧ ¬ v.l 17) → ¬ (v.x 2 13 ∧ (v.l 2 ↔ v.l 13)) → ¬ (¬ v.t 13 ∧ ¬ v.l 13) → False := fun y34 z19 z24 z12 y88 y92 z3 z22 z73 z5 z11 z222 z223 z181 =>
    let z33 : ¬ v.t 3 := (fun w => c124 w z3)
    let z48 : ¬ v.t 18 := (fun w => c173 w z22)
    let z94 : ¬ v.g 4 := (fun w => c250 z33 z48 (fun w => c249 z33 z48 w) w)
    let y26 : v.x 24 7 := obtainBit (fun w => c1001 z24 z19 (fun w => c886 w z94 y34) w y34 z12 y88 y92 z3 z22 z73 z5 z11 z222 z223 z181)
    c283 (fun w => c130 w (fun w => c24 w y26)) (fun w => c177 w (fun w => c106 w y26)) (obtainBit (fun w => c271 y34 (fun w => c175 w (fun w => c95 w y26)) z94 w))
  have c1007 : ¬ v.x 10 22 → ¬ v.x 1 7 → v.l 28 → v.g 2 → ¬ v.x 3 1 → ¬ v.x 18 1 → ¬ v.x 1 25 → ¬ v.l 13 → ¬ v.x 6 1 → ¬ (¬ v.t 13 ∧ ¬ v.l 13) → ¬ (¬ v.t 17 ∧ ¬ v.l 17) → ¬ (v.x 2 13 ∧ (v.l 2 ↔ v.l 13)) → ¬ v.x 21 1 → False := fun z19 z11 y88 y92 z3 z22 z12 z73 z5 z181 z222 z223 z24 =>
    let z52 : ¬ v.t 22 := (fun w => c181 w z19)
    let z36 : ¬ v.t 6 := (fun w => c132 w z5)
    let z51 : ¬ v.t 21 := (fun w => c179 w z24)
    let z97 : ¬ v.g 7 := (fun w => c301 z36 z51 (fun w => c300 z36 z51 w) w)
    let z33 : ¬ v.t 3 := (fun w => c124 w z3)
    let z48 : ¬ v.t 18 := (fun w => c173 w z22)
    let z34 : ¬ v.t 4 := (fun w => c1006 w z19 z24 z12 y88 y92 z3 z22 z73 z5 z11 z222 z223 z181)
    let z38 : ¬ v.t 8 := (fun w => c145 w (fun w => c127 w z34))
    let z53 : ¬ v.t 23 := (fun w => c183 w (fun w => c129 w z34))
    let z98 : ¬ v.g 8 := (fun w => c334 z38 z53 w)
    let z37 : ¬ v.t 7 := (fun w => c322 w z52 z97 z98)
    let z40 : ¬ v.t 10 := (fun w => c373 w (fun w => c187 w z12 (fun w => c128 w z34)) (fun w => c352 (fun w => c147 w (fun w => c136 w z37)) (fun w => c185 w (fun w => c143 w z37)) (fun w => c335 z38 z53 z98 w) w) (fun w => c385 (fun w => c157 w (fun w => c137 w z37)) (fun w => c190 w (fun w => c144 w z37)) w))
    c1003 (fun w => c1004 w z52 z97 (fun w => c250 z33 z48 (fun w => c249 z33 z48 w) w)) (fun w => c155 w z40) z181 (fun w => c150 w z40) y88 y92 z3 z22 z12 z73 z5 z11 z222 z223 z24
  have c1008 : ¬ v.x 1 7 → ¬ v.x 1 25 → ¬ (¬ v.t 13 ∧ ¬ v.l 13) → v.l 28 → v.g 2 → ¬ v.x 3 1 → ¬ v.x 18 1 → ¬ v.l 13 → ¬ v.x 6 1 → ¬ (¬ v.t 17 ∧ ¬ v.l 17) → ¬ (v.x 2 13 ∧ (v.l 2 ↔ v.l 13)) → ¬ v.x 21 1 → False := fun z11 z12 z181 y88 y92 z3 z22 z73 z5 z222 z223 z24 =>
    let y19 : v.x 10 22 := obtainBit (fun w => c1007 w z11 y88 y92 z3 z22 z12 z73 z5 z181 z222 z223 z24)
    let y16 : v.x 7 16 := obtainBit (fun w => c1003 w (fun w => c101 y19 w) z181 (fun w => c4 w y19) y88 y92 z3 z22 z12 z73 z5 z11 z222 z223 z24)
    let y40 : v.t 10 := obtainBit (fun w => c154 y19 w)
    let z33 : ¬ v.t 3 := (fun w => c124 w z3)
    let z48 : ¬ v.t 18 := (fun w => c173 w z22)
    c187 (obtainBit (fun w => c843 y16 w y40 (fun w => c157 w (fun w => c45 w y16)) (fun w => c866 y40 w))) z12 (fun w => c128 w (fun w => c883 y16 (fun w => c250 z33 z48 (fun w => c249 z33 z48 w) w) w))
  have c1009 : ¬ v.x 1 25 → v.t 13 → ¬ v.l 13 → ¬ (v.x 2 13 ∧ (v.l 2 ↔ v.l 13)) → v.t 17 → ¬ v.t 2 → ¬ v.x 10 13 → False := fun z12 y43 z73 z223 y47 z32 z18 =>
    let z103 : ¬ v.g 13 := (fun w => c987 w z12 z73 z18)
    let z3 : ¬ v.x 3 1 := (fun w => c988 w z103 y43)
    let z22 : ¬ v.x 18 1 := (fun w => c989 w z103 y43)
    let y11 : v.x 1 7 := obtainBit (fun w => c1008 w z12 (fun w => c623 w y43) (obtainBit (fun w => c429 z73 w z103)) (obtainBit (fun w => c235 z32 y47 w (fun w => c249 (fun w => c124 w z3) (fun w => c173 w z22) w))) z3 z22 z73 (fun w => c835 w z103 y43) (fun w => c715 w y47) z223 (fun w => c1002 w z103 y43))
    c436 (fun w => c165 w (fun w => c55 w y11)) (fun w => c196 w (fun w => c71 y11 w)) (obtainBit (fun w => c424 y43 (fun w => c194 w (fun w => c62 y11 w)) z103 w))
  have c1010 : ¬ v.t 12 → ¬ v.x 11 7 → ¬ v.x 26 7 → ¬ (¬ v.t 25 ∧ v.l 25) → ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ (v.x 1 28 ∧ v.l 28) → ¬ v.g 10 → v.g 13 → ¬ (v.x 10 13 ∧ v.l 10) → ¬ v.l 13 → ¬ (¬ v.t 25 ∧ ¬ v.l 25) → ¬ (v.x 4 25 ∧ v.l 25) → False := fun z42 z8 z27 z153 z185 z173 z190 z100 y103 z159 z73 z141 z157 =>
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z56 : ¬ v.t 26 := (fun w => c190 w z27)
    let z102 : ¬ v.g 12 := (fun w => c386 z41 z56 (fun w => c385 z41 z56 w) w)
    let z187 : ¬ (¬ v.t 13 ∧ v.l 13) := (fun w => c638 w z73)
    let z188 : ¬ (¬ v.t 28 ∧ v.l 28) := (fun w => c640 w (fun w => c431 z73 w y103))
    let z189 : ¬ (v.x 2 13 ∧ v.l 13) := (fun w => c642 w z73)
    let z191 : ¬ (v.x 17 13 ∧ v.l 13) := (fun w => c646 w z73)
    let y85 : v.l 25 := obtainBit (fun w => c562 (obtainBit (fun w => c924 w z100 (fun w => c418 (obtainBit (fun w => c411 y103 w z42 z73)) w z102) z8 z27 z159 z185 z187 z188 z189 z190 z191 z73 y103 z141 z157)) w)
    c535 (obtainBit (fun w => c890 y85 (fun w => c559 w (fun w => c160 w z42)) (fun w => c553 w (obtainBit (fun w => c863 w z102 y103))) z27 z8 w z153 (fun w => c530 w (fun w => c929 w y103)) (fun w => c548 w (fun w => c893 w z102 y103)) z173 (fun w => c604 w (fun w => c877 w z102 y103)) z185 z187 z188 z189 z190 z191 z100)) y85
  have c1011 : (v.x 17 13 ∧ ¬ v.l 13) → False := fun y186 =>
    let y21 : v.x 17 13 := obtainBit (fun w => c634 y186 w)
    let y43 : v.t 13 := obtainBit (fun w => c164 y21 w)
    let z73 : ¬ v.l 13 := (fun w => c635 y186 w)
    let z2 : ¬ v.x 2 13 := (fun w => c8 w y21)
    let z18 : ¬ v.x 10 13 := (fun w => c99 w y21)
    let y12 : v.x 1 25 := obtainBit (fun w => c1009 w y43 z73 (fun w => c717 w z2) (obtainBit (fun w => c172 y21 w)) (fun w => c122 w z2) z18)
    let z13 : ¬ v.x 1 28 := (fun w => c72 y12 w)
    let y103 : v.g 13 := obtainBit (fun w => c424 y43 (fun w => c194 w z13) w (fun w => c436 (fun w => c165 w (fun w => c56 w y12)) (fun w => c196 w (fun w => c76 y12 w)) w))
    let y40 : v.t 10 := obtainBit (fun w => c867 w y103)
    let z187 : ¬ (¬ v.t 13 ∧ v.l 13) := (fun w => c638 w z73)
    let y55 : v.t 25 := obtainBit (fun w => c188 y12 w)
    let z153 : ¬ (¬ v.t 25 ∧ v.l 25) := (fun w => c555 w y55)
    let z188 : ¬ (¬ v.t 28 ∧ v.l 28) := (fun w => c640 w (fun w => c431 z73 w y103))
    let z189 : ¬ (v.x 2 13 ∧ v.l 13) := (fun w => c642 w z73)
    let z19 : ¬ v.x 10 22 := (fun w => c971 w y103)
    let z36 : ¬ v.t 6 := (fun w => c132 w (fun w => c28 w y12))
    let z51 : ¬ v.t 21 := (fun w => c179 w (fun w => c75 y12 w))
    let z34 : ¬ v.t 4 := (fun w => c887 y12 w y103)
    let z98 : ¬ v.g 8 := (fun w => c1005 z34 w)
    let z37 : ¬ v.t 7 := (fun w => c322 w (fun w => c181 w z19) (fun w => c301 z36 z51 (fun w => c300 z36 z51 w) w) z98)
    let z8 : ¬ v.x 11 7 := (fun w => c137 w z37)
    let z100 : ¬ v.g 10 := (fun w => c352 (fun w => c147 w (fun w => c136 w z37)) (fun w => c185 w (fun w => c143 w z37)) (fun w => c335 (fun w => c145 w (fun w => c127 w z34)) (fun w => c183 w (fun w => c129 w z34)) z98 w) w)
    let z27 : ¬ v.x 26 7 := (fun w => c144 w z37)
    let z185 : ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) := (fun w => c631 w z18)
    let z15 : ¬ v.x 7 10 := (fun w => c139 w z37)
    let z173 : ¬ (v.x 7 10 ∧ ¬ v.l 10) := (fun w => c602 w z15)
    let z190 : ¬ (v.x 1 28 ∧ v.l 28) := (fun w => c643 w z13)
    let z159 : ¬ (v.x 10 13 ∧ v.l 10) := (fun w => c567 w z18)
    let z141 : ¬ (¬ v.t 25 ∧ ¬ v.l 25) := (fun w => c528 w y55)
    let z14 : ¬ v.x 4 25 := (fun w => c73 y12 w)
    let y42 : v.t 12 := obtainBit (fun w => c1010 w z8 z27 z153 z185 z173 z190 z100 y103 z159 z73 z141 (fun w => c563 w z14))
    let z28 : ¬ v.x 27 10 := (fun w => c54 (obtainBit (fun w => c159 y42 w)) w)
    let z191 : ¬ (v.x 17 13 ∧ v.l 13) := (fun w => c646 w z73)
    let y85 : v.l 25 := obtainBit (fun w => c562 (obtainBit (fun w => c938 w z100 (fun w => c614 w z28) z27 z8 z159 (fun w => c597 w z15) (fun w => c599 w z19) (fun w => c417 y103 w y42 z73) z141 (fun w => c409 y42 w (fun w => c386 (fun w => c157 w z8) (fun w => c190 w z27) (fun w => c375 y40 y55 z100 w) w) y103) z185 z187 z188 z189 z190 z191 z73 y103)) w)
    c647 (fun w => c553 w y40) z187 z153 z188 (fun w => c530 w (fun w => c929 w y103)) z189 z8 (fun w => c560 w (fun w => c384 w y85 z100)) (fun w => c535 w y85) z190 (fun w => c536 w z14) z173 z185 (fun w => c604 w z19) (fun w => c548 w (fun w => c930 w y103)) z191 z27 (fun w => c571 w z28)
  have c1012 : v.t 12 → ¬ v.x 26 7 → ¬ v.x 11 7 → ¬ (v.x 4 25 ∧ ¬ v.l 25) → ¬ (¬ v.t 25 ∧ v.l 25) → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ (v.x 1 28 ∧ v.l 28) → ¬ v.g 10 → ¬ (¬ v.t 25 ∧ ¬ v.l 25) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ v.l 13 → v.g 13 → False := fun y42 z27 z8 z145 z153 z188 z173 z190 z100 z141 z171 z73 y103 =>
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z56 : ¬ v.t 26 := (fun w => c190 w z27)
    let z102 : ¬ v.g 12 := (fun w => c386 z41 z56 (fun w => c385 z41 z56 w) w)
    let z187 : ¬ (¬ v.t 13 ∧ v.l 13) := (fun w => c638 w z73)
    let z189 : ¬ (v.x 2 13 ∧ v.l 13) := (fun w => c642 w z73)
    let y9 : v.x 12 10 := obtainBit (fun w => c159 y42 w)
    let z28 : ¬ v.x 27 10 := (fun w => c54 y9 w)
    let z18 : ¬ v.x 10 13 := (fun w => c51 y9 w)
    let z19 : ¬ v.x 10 22 := (fun w => c877 w z102 y103)
    let z185 : ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) := (fun w => c631 w z18)
    let z191 : ¬ (v.x 17 13 ∧ v.l 13) := (fun w => c646 w z73)
    let y85 : v.l 25 := obtainBit (fun w => c562 (obtainBit (fun w => c938 w z100 (fun w => c614 w z28) z27 z8 (fun w => c567 w z18) z171 (fun w => c599 w z19) (fun w => c417 y103 w y42 z73) z141 (fun w => c409 y42 w z102 y103) z185 z187 z188 z189 z190 z191 z73 y103)) w)
    c647 (fun w => c553 w (obtainBit (fun w => c863 w z102 y103))) z187 z153 z188 (fun w => c530 w (fun w => c929 w y103)) z189 z8 (fun w => c560 w (fun w => c384 w y85 z100)) (fun w => c535 w y85) z190 z145 z173 z185 (fun w => c604 w z19) (fun w => c548 w (fun w => c893 w z102 y103)) z191 z27 (fun w => c571 w z28)
  have c1013 : ¬ v.l 28 → v.x 1 25 → ¬ v.l 13 → ¬ v.g 7 → ¬ v.x 11 7 → False := fun z88 y12 z73 z97 z8 =>
    let y103 : v.g 13 := obtainBit (fun w => c429 z73 z88 w)
    let z34 : ¬ v.t 4 := (fun w => c887 y12 w y103)
    let z98 : ¬ v.g 8 := (fun w => c1005 z34 w)
    let z37 : ¬ v.t 7 := (fun w => c322 w (fun w => c181 w (fun w => c971 w y103)) z97 z98)
    let z27 : ¬ v.x 26 7 := (fun w => c144 w z37)
    let z14 : ¬ v.x 4 25 := (fun w => c73 y12 w)
    let y55 : v.t 25 := obtainBit (fun w => c188 y12 w)
    let z153 : ¬ (¬ v.t 25 ∧ v.l 25) := (fun w => c555 w y55)
    let z15 : ¬ v.x 7 10 := (fun w => c139 w z37)
    let z173 : ¬ (v.x 7 10 ∧ ¬ v.l 10) := (fun w => c602 w z15)
    let z190 : ¬ (v.x 1 28 ∧ v.l 28) := (fun w => c643 w (fun w => c72 y12 w))
    let z100 : ¬ v.g 10 := (fun w => c352 (fun w => c147 w (fun w => c136 w z37)) (fun w => c185 w (fun w => c143 w z37)) (fun w => c335 (fun w => c145 w (fun w => c127 w z34)) (fun w => c183 w (fun w => c129 w z34)) z98 w) w)
    let z141 : ¬ (¬ v.t 25 ∧ ¬ v.l 25) := (fun w => c528 w y55)
    let z42 : ¬ v.t 12 := (fun w => c1012 w z27 z8 (fun w => c536 w z14) z153 (fun w => c640 w z88) z173 z190 z100 z141 (fun w => c597 w z15) z73 y103)
    let z18 : ¬ v.x 10 13 := (fun w => c100 w (obtainBit (fun w => c192 (obtainBit (fun w => c403 z42 w (fun w => c386 (fun w => c157 w z8) (fun w => c190 w z27) (fun w => c375 (obtainBit (fun w => c867 w y103)) y55 z100 w) w) y103)) w)))
    c1010 z42 z8 z27 z153 (fun w => c631 w z18) z173 z190 z100 y103 (fun w => c567 w z18) z73 z141 (fun w => c563 w z14)
  have c1014 : ¬ v.l 1 → ¬ (v.x 0 10 ∧ v.l 10) → ¬ v.x 2 13 → ¬ (v.x 4 25 ∧ ¬ v.l 25) → ¬ v.x 17 13 → ¬ (¬ v.t 25 ∧ v.l 25) → ¬ v.x 26 7 → ¬ (¬ v.t 10 ∧ v.l 10) → ¬ (v.x 10 13 ∧ v.l 10) → ¬ (v.x 12 10 ∧ v.l 10) → ¬ (v.x 27 10 ∧ v.l 10) → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ (v.x 10 22 ∧ ¬ v.l 10) → ¬ v.x 11 7 → ¬ (¬ v.t 1 ∧ v.l 1) → ¬ (v.x 15 10 ∧ v.l 10) → ¬ (v.x 3 1 ∧ v.l 1) → ¬ (v.x 6 1 ∧ v.l 1) → ¬ (v.x 14 1 ∧ ¬ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ (v.x 1 28 ∧ ¬ v.l 1) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (v.x 18 1 ∧ v.l 1) → ¬ (v.x 21 1 ∧ v.l 1) → ¬ (v.x 29 1 ∧ ¬ v.l 1) → v.g 1 → v.l 25 → False := fun z61 z154 z2 z145 z21 z153 z27 z152 z159 z155 z161 z173 z174 z8 z204 z160 z206 z207 z208 z209 z210 z211 z212 z213 z214 y91 y85 =>
    c696 z204 z152 (fun w => c677 w (fun w => c227 z61 w y91)) z153 z154 z2 z206 z207 z8 z155 z208 z209 (fun w => c662 w z61 y85) z210 z145 z173 z211 z159 z174 z160 z21 z212 z213 z27 z161 z214
  have c1015 : v.x 0 10 → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ v.x 11 7 → ¬ v.x 14 1 → ¬ v.x 2 13 → ¬ v.x 29 1 → ¬ v.x 17 13 → ¬ (v.x 4 25 ∧ ¬ v.l 25) → ¬ v.x 26 7 → ¬ (¬ v.t 25 ∧ v.l 25) → ¬ (¬ v.t 10 ∧ v.l 10) → ¬ (v.x 10 13 ∧ v.l 10) → ¬ (v.x 12 10 ∧ v.l 10) → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ (v.x 10 22 ∧ ¬ v.l 10) → ¬ (v.x 27 10 ∧ v.l 10) → ¬ v.x 1 28 → ¬ v.l 10 → v.l 1 → v.g 1 → False := fun y1 z144 z8 z10 z2 z29 z21 z145 z27 z153 z152 z159 z155 z173 z174 z161 z13 z70 y61 y91 =>
    let y30 : v.t 0 := obtainBit (fun w => c111 y1 w)
    let y60 : v.l 0 := obtainBit (fun w => c209 y91 w y30 y61)
    let z20 : ¬ v.x 15 10 := (fun w => c5 y1 w)
    c712 (fun w => c708 w y30) z152 (fun w => c711 w (fun w => c214 y60 w (fun w => c204 y30 (fun w => c167 w z20) w y91))) z153 (fun w => c702 w y60 z70) z2 z8 z155 z10 z144 z13 z145 z173 z159 z174 (fun w => c704 w z20) z21 z27 z161 z29
  have c1016 : v.l 25 → ¬ (v.x 12 10 ∧ v.l 10) → ¬ v.x 11 7 → ¬ v.x 14 1 → ¬ v.x 2 13 → ¬ v.x 29 1 → ¬ v.x 17 13 → ¬ (v.x 4 25 ∧ ¬ v.l 25) → ¬ v.x 26 7 → ¬ (¬ v.t 25 ∧ v.l 25) → ¬ (¬ v.t 10 ∧ v.l 10) → ¬ (v.x 10 13 ∧ v.l 10) → ¬ v.x 1 28 → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ (v.x 10 22 ∧ ¬ v.l 10) → ¬ (v.x 27 10 ∧ v.l 10) → v.g 1 → ¬ (¬ v.t 1 ∧ v.l 1) → ¬ (v.x 3 1 ∧ v.l 1) → ¬ (v.x 6 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (v.x 18 1 ∧ v.l 1) → ¬ (v.x 21 1 ∧ v.l 1) → ¬ v.g 10 → False := fun y85 z155 z8 z10 z2 z29 z21 z145 z27 z153 z152 z159 z13 z173 z174 z161 y91 z204 z206 z207 z209 z211 z212 z213 z100 =>
    let z144 : ¬ (v.x 1 25 ∧ ¬ v.l 25) := (fun w => c535 w y85)
    let z70 : ¬ v.l 10 := (fun w => c384 w y85 z100)
    let y61 : v.l 1 := obtainBit (fun w => c1014 w (fun w => c558 w z70) z2 z145 z21 z153 z27 z152 z159 z155 z161 z173 z174 z8 z204 (fun w => c570 w z70) z206 z207 (fun w => c682 w z10) z209 (fun w => c686 w z13) z211 z212 z213 (fun w => c694 w z29) y91 y85)
    let z1 : ¬ v.x 0 10 := (fun w => c1015 w z144 z8 z10 z2 z29 z21 z145 z27 z153 z152 z159 z155 z173 z174 z161 z13 z70 y61 y91)
    let z30 : ¬ v.t 0 := (fun w => c110 w z1)
    let z60 : ¬ v.l 0 := (fun w => c211 y91 w z30 y61)
    let z44 : ¬ v.t 14 := (fun w => c165 w z10)
    let z59 : ¬ v.t 29 := (fun w => c196 w z29)
    let z90 : ¬ v.g 0 := (fun w => c437 z44 z59 (fun w => c436 z44 z59 w) w)
    c705 (obtainBit (fun w => c712 (fun w => c709 w z60) z152 (fun w => c710 w (obtainBit (fun w => c199 z30 w z90 y91))) z153 (fun w => c701 w z1) z2 z8 z155 z10 z144 z13 z145 z173 z159 z174 w z21 z27 z161 z29)) (obtainBit (fun w => c208 z60 w z90)) z70
  have c1017 : v.l 1 → ¬ (v.x 12 10 ∧ ¬ v.l 10) → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ (¬ v.t 25 ∧ ¬ v.l 25) → ¬ v.x 26 7 → ¬ (¬ v.t 10 ∧ ¬ v.l 10) → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ v.x 11 7 → ¬ (v.x 27 10 ∧ ¬ v.l 10) → ¬ (v.x 4 25 ∧ v.l 25) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (v.x 10 22 ∧ v.l 10) → ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ (v.x 0 10 ∧ ¬ v.l 10) → ¬ (v.x 3 1 ∧ ¬ v.l 1) → ¬ (v.x 6 1 ∧ ¬ v.l 1) → ¬ (v.x 14 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (v.x 15 10 ∧ ¬ v.l 10) → ¬ (v.x 1 28 ∧ v.l 1) → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ (v.x 18 1 ∧ ¬ v.l 1) → ¬ (v.x 21 1 ∧ ¬ v.l 1) → ¬ (v.x 29 1 ∧ v.l 1) → ¬ v.l 25 → v.g 1 → False := fun y61 z143 z2 z21 z141 z27 z140 z148 z8 z151 z157 z171 z172 z192 z142 z194 z195 z196 z197 z150 z199 z200 z201 z202 z203 z85 y91 =>
    c673 z192 z140 (fun w => c651 w (obtainBit (fun w => c229 y61 w y91))) z141 z142 z2 z194 z195 z8 z143 z196 z197 (fun w => c661 w y61 z85) z199 z157 z171 z200 z148 z172 z150 z21 z201 z202 z27 z151 z203
  have c1018 : ¬ v.x 0 10 → v.l 10 → ¬ v.x 1 28 → ¬ v.x 11 7 → ¬ v.x 14 1 → ¬ v.x 2 13 → ¬ v.x 29 1 → ¬ v.x 17 13 → ¬ (¬ v.t 25 ∧ ¬ v.l 25) → ¬ v.x 26 7 → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ (¬ v.t 10 ∧ ¬ v.l 10) → ¬ (v.x 12 10 ∧ ¬ v.l 10) → ¬ (v.x 4 25 ∧ v.l 25) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (v.x 10 22 ∧ v.l 10) → ¬ (v.x 27 10 ∧ ¬ v.l 10) → ¬ (v.x 1 25 ∧ v.l 25) → v.g 1 → ¬ v.l 1 → False := fun z1 y70 z13 z8 z10 z2 z29 z21 z141 z27 z148 z140 z143 z157 z171 z172 z151 z156 y91 z61 =>
    let z30 : ¬ v.t 0 := (fun w => c110 w z1)
    let y60 : v.l 0 := obtainBit (fun w => c207 y91 w z30 z61)
    let z44 : ¬ v.t 14 := (fun w => c165 w z10)
    let z59 : ¬ v.t 29 := (fun w => c196 w z29)
    let z90 : ¬ v.g 0 := (fun w => c437 z44 z59 (fun w => c436 z44 z59 w) w)
    c707 (fun w => c698 w y60) z140 (fun w => c699 w (obtainBit (fun w => c199 z30 w z90 y91))) z141 (fun w => c701 w z1) z2 z8 z143 z10 z156 z13 z157 z171 z148 z172 (fun w => c706 w (fun w => c214 y60 w z90) y70) z21 z27 z151 z29
  have c1019 : ¬ v.t 12 → ¬ v.x 26 7 → ¬ v.x 11 7 → ¬ v.x 14 1 → ¬ v.x 29 1 → ¬ (¬ v.t 25 ∧ ¬ v.l 25) → ¬ v.x 1 28 → ¬ (¬ v.t 10 ∧ ¬ v.l 10) → ¬ (v.x 4 25 ∧ v.l 25) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (v.x 10 22 ∧ v.l 10) → v.g 1 → ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ (v.x 3 1 ∧ ¬ v.l 1) → ¬ (v.x 6 1 ∧ ¬ v.l 1) → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ (v.x 18 1 ∧ ¬ v.l 1) → ¬ (v.x 21 1 ∧ ¬ v.l 1) → ¬ v.g 10 → ¬ (v.x 4 25 ∧ ¬ v.l 25) → ¬ (¬ v.t 25 ∧ v.l 25) → ¬ (¬ v.t 10 ∧ v.l 10) → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ (v.x 10 22 ∧ ¬ v.l 10) → ¬ (¬ v.t 1 ∧ v.l 1) → ¬ (v.x 3 1 ∧ v.l 1) → ¬ (v.x 6 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (v.x 18 1 ∧ v.l 1) → ¬ (v.x 21 1 ∧ v.l 1) → ¬ v.g 13 → False := fun z42 z27 z8 z10 z29 z141 z13 z140 z157 z171 z172 y91 z192 z194 z195 z197 z200 z201 z202 z100 z145 z153 z152 z173 z174 z204 z206 z207 z209 z211 z212 z213 z103 =>
    let z9 : ¬ v.x 12 10 := (fun w => c160 w z42)
    let z44 : ¬ v.t 14 := (fun w => c165 w z10)
    let z59 : ¬ v.t 29 := (fun w => c196 w z29)
    let z104 : ¬ v.g 14 := (fun w => c436 z44 z59 w)
    let z43 : ¬ v.t 13 := (fun w => c424 w (fun w => c194 w z13) z103 z104)
    let z2 : ¬ v.x 2 13 := (fun w => c162 w z43)
    let z21 : ¬ v.x 17 13 := (fun w => c164 w z43)
    let z18 : ¬ v.x 10 13 := (fun w => c163 w z43)
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z56 : ¬ v.t 26 := (fun w => c190 w z27)
    let z28 : ¬ v.x 27 10 := (fun w => c193 w (fun w => c405 z42 w (fun w => c386 z41 z56 (fun w => c385 z41 z56 w) w) z103))
    let z85 : ¬ v.l 25 := (fun w => c1016 w (fun w => c559 w z9) z8 z10 z2 z29 z21 z145 z27 z153 z152 (fun w => c567 w z18) z13 z173 z174 (fun w => c571 w z28) y91 z204 z206 z207 z209 z211 z212 z213 z100)
    let y70 : v.l 10 := obtainBit (fun w => c378 w z85 z100)
    let z148 : ¬ (v.x 10 13 ∧ ¬ v.l 10) := (fun w => c543 w z18)
    let z143 : ¬ (v.x 12 10 ∧ ¬ v.l 10) := (fun w => c532 w z9)
    let z151 : ¬ (v.x 27 10 ∧ ¬ v.l 10) := (fun w => c550 w z28)
    let z156 : ¬ (v.x 1 25 ∧ v.l 25) := (fun w => c562 w z85)
    let z61 : ¬ v.l 1 := (fun w => c1017 w z143 z2 z21 z141 z27 z140 z148 z8 z151 z157 z171 z172 z192 (fun w => c531 w y70) z194 z195 (fun w => c656 w z10) z197 (fun w => c549 w y70) (fun w => c663 w z13) z200 z201 z202 (fun w => c671 w z29) z85 y91)
    let y1 : v.x 0 10 := obtainBit (fun w => c1018 w y70 z13 z8 z10 z2 z29 z21 z141 z27 z148 z140 z143 z157 z171 z172 z151 z156 y91 z61)
    let y30 : v.t 0 := obtainBit (fun w => c111 y1 w)
    let z60 : ¬ v.l 0 := (fun w => c213 y91 w y30 z61)
    c700 (obtainBit (fun w => c707 (fun w => c697 w y30) z140 w z141 (fun w => c703 w z60 y70) z2 z8 z143 z10 z156 z13 z157 z171 z148 z172 (fun w => c704 w (fun w => c5 y1 w)) z21 z27 z151 z29)) (obtainBit (fun w => c208 z60 w (fun w => c437 z44 z59 z104 w)))
  have c1020 : ¬ v.x 10 22 → ¬ v.g 9 → ¬ v.x 11 7 → ¬ v.x 14 1 → ¬ v.x 29 1 → ¬ v.x 1 28 → ¬ (v.x 4 25 ∧ v.l 25) → ¬ (v.x 3 1 ∧ ¬ v.l 1) → ¬ (v.x 6 1 ∧ ¬ v.l 1) → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (v.x 18 1 ∧ ¬ v.l 1) → ¬ (v.x 21 1 ∧ ¬ v.l 1) → ¬ (v.x 4 25 ∧ ¬ v.l 25) → ¬ (v.x 3 1 ∧ v.l 1) → ¬ (v.x 6 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ (v.x 18 1 ∧ v.l 1) → ¬ (v.x 21 1 ∧ v.l 1) → v.t 25 → ¬ v.g 13 → v.t 1 → ¬ v.g 7 → ¬ v.g 8 → ¬ v.g 4 → False := fun z19 z99 z8 z10 z29 z13 z157 z194 z195 z197 z201 z202 z145 z206 z207 z209 z212 z213 y55 z103 y31 z97 z98 z94 =>
    let z52 : ¬ v.t 22 := (fun w => c181 w z19)
    let z37 : ¬ v.t 7 := (fun w => c322 w z52 z97 z98)
    let z27 : ¬ v.x 26 7 := (fun w => c144 w z37)
    let z100 : ¬ v.g 10 := (fun w => c352 (fun w => c147 w (fun w => c136 w z37)) (fun w => c185 w (fun w => c143 w z37)) z99 w)
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z56 : ¬ v.t 26 := (fun w => c190 w z27)
    let z101 : ¬ v.g 11 := (fun w => c385 z41 z56 w)
    let y40 : v.t 10 := obtainBit (fun w => c371 w y55 z100 z101)
    let z15 : ¬ v.x 7 10 := (fun w => c139 w z37)
    let z16 : ¬ v.x 7 16 := (fun w => c1004 w z52 z97 z94)
    let z43 : ¬ v.t 13 := (fun w => c424 w (fun w => c194 w z13) z103 (fun w => c436 (fun w => c165 w z10) (fun w => c196 w z29) w))
    let y42 : v.t 12 := obtainBit (fun w => c1019 w z27 z8 z10 z29 (fun w => c528 w y55) z13 (fun w => c526 w y40) z157 (fun w => c597 w z15) (fun w => c599 w z19) (obtainBit (fun w => c220 y31 (fun w => c169 w z16) w (fun w => c232 (fun w => c122 w (fun w => c162 w z43)) (fun w => c171 w (fun w => c164 w z43)) w))) (fun w => c648 w y31) z194 z195 z197 (fun w => c665 w z16) z201 z202 z100 z145 (fun w => c555 w y55) (fun w => c553 w y40) (fun w => c602 w z15) (fun w => c604 w z19) (fun w => c674 w y31) z206 z207 z209 (fun w => c688 w z16) z212 z213 z103)
    c192 (obtainBit (fun w => c407 y42 w (fun w => c386 z41 z56 z101 w) z103)) (fun w => c54 (obtainBit (fun w => c159 y42 w)) w)
  have c1021 : v.l 7 → v.l 10 → ¬ (v.x 4 25 ∧ v.l 25) → ¬ (¬ v.t 22 ∧ v.l 22) → ¬ (¬ v.t 7 ∧ v.l 7) → ¬ v.g 7 → ¬ (v.x 9 7 ∧ v.l 7) → ¬ (v.x 27 10 ∧ v.l 10) → ¬ (v.x 15 10 ∧ v.l 10) → ¬ (v.x 10 13 ∧ v.l 10) → ¬ (v.x 0 10 ∧ v.l 10) → ¬ (v.x 24 7 ∧ v.l 7) → ¬ (v.x 7 10 ∧ (v.l 7 ↔ v.l 10)) → ¬ (¬ v.t 25 ∧ v.l 25) → ¬ (¬ v.t 10 ∧ v.l 10) → ¬ v.x 8 4 → ¬ v.x 23 4 → ¬ (v.x 12 10 ∧ v.l 10) → ¬ (v.x 1 25 ∧ v.l 25) → False := fun y67 y70 z157 z126 z124 z97 z129 z161 z160 z159 z154 z138 z146 z153 z152 z6 z25 z155 z156 =>
    c573 z124 z152 z126 z153 z154 (fun w => c500 w y67) z6 z129 (fun w => c468 w y67) z155 (fun w => c470 w y67) z156 z157 z146 (fun w => c476 w y67) (fun w => c566 w y67) z159 (fun w => c546 w y70 (fun w => c333 y67 w z97)) z160 (fun w => c518 w y67) z25 z138 (fun w => c489 w y67) z161
  have c1022 : ¬ v.l 1 → ¬ (v.x 10 22 ∧ v.l 10) → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ v.x 8 4 → ¬ v.x 23 4 → ¬ (¬ v.t 22 ∧ ¬ v.l 22) → ¬ (¬ v.t 7 ∧ ¬ v.l 7) → ¬ (v.x 7 10 ∧ ¬ v.l 7) → ¬ (v.x 5 7 ∧ v.l 7) → ¬ (v.x 20 7 ∧ v.l 7) → ¬ (v.x 24 7 ∧ ¬ v.l 7) → ¬ (v.x 7 19 ∧ v.l 7) → ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ (¬ v.t 16 ∧ ¬ v.l 16) → ¬ (v.x 3 1 ∧ ¬ v.l 1) → ¬ (v.x 6 1 ∧ ¬ v.l 1) → ¬ (v.x 14 1 ∧ v.l 1) → ¬ (v.x 1 28 ∧ v.l 1) → ¬ (v.x 18 1 ∧ ¬ v.l 1) → ¬ (v.x 21 1 ∧ ¬ v.l 1) → ¬ (v.x 29 1 ∧ v.l 1) → ¬ (v.x 9 7 ∧ ¬ v.l 7) → ¬ (v.x 1 7 ∧ (v.l 1 ↔ v.l 7)) → ¬ v.g 7 → ¬ (¬ v.t 22 ∧ v.l 22) → ¬ (¬ v.t 7 ∧ v.l 7) → ¬ (v.x 9 7 ∧ v.l 7) → ¬ (v.x 27 10 ∧ v.l 10) → ¬ (v.x 15 10 ∧ v.l 10) → ¬ (v.x 10 13 ∧ v.l 10) → ¬ (v.x 0 10 ∧ v.l 10) → ¬ (v.x 24 7 ∧ v.l 7) → ¬ (v.x 7 10 ∧ (v.l 7 ↔ v.l 10)) → ¬ (¬ v.t 25 ∧ v.l 25) → ¬ (¬ v.t 10 ∧ v.l 10) → ¬ (v.x 12 10 ∧ v.l 10) → ¬ v.g 10 → ¬ v.x 11 7 → ¬ (¬ v.t 25 ∧ ¬ v.l 25) → ¬ v.x 26 7 → ¬ (¬ v.t 10 ∧ ¬ v.l 10) → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ (v.x 12 10 ∧ ¬ v.l 10) → ¬ (v.x 27 10 ∧ ¬ v.l 10) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (v.x 0 10 ∧ ¬ v.l 10) → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (v.x 15 10 ∧ ¬ v.l 10) → ¬ v.x 4 25 → ¬ v.g 1 → False := fun z61 z172 z2 z21 z6 z25 z108 z106 z115 z109 z119 z121 z147 z192 z193 z194 z195 z196 z199 z201 z202 z203 z111 z242 z97 z126 z124 z129 z161 z160 z159 z154 z138 z146 z153 z152 z155 z100 z8 z141 z27 z140 z148 z143 z151 z171 z142 z197 z150 z14 z91 =>
    let z157 : ¬ (v.x 4 25 ∧ v.l 25) := (fun w => c563 w z14)
    let y76 : v.l 16 := obtainBit (fun w => c225 z61 w z91)
    let z85 : ¬ v.l 25 := (fun w => c662 (obtainBit (fun w => c673 z192 z140 z193 z141 z142 z2 z194 z195 z8 z143 z196 z197 w z199 z157 z171 (fun w => c666 w y76) z148 z172 z150 z21 z201 z202 z27 z151 z203)) z61 w)
    let z67 : ¬ v.l 7 := (fun w => c1021 w (obtainBit (fun w => c378 w z85 z100)) z157 z126 z124 z97 z129 z161 z160 z159 z154 z138 z146 z153 z152 z6 z25 z155 (fun w => c562 w z85))
    c782 z192 z106 z193 z108 z2 z194 z109 z195 z6 z111 (fun w => c467 w z8) z196 z242 (fun w => c740 w z61) z199 z14 z115 (fun w => c781 w z67 y76) z147 (fun w => c481 w (obtainBit (fun w => c327 z67 w z97))) z21 z201 z119 z202 z25 z121 (fun w => c488 w z27) z203
  have c1023 : v.l 10 → v.l 1 → ¬ v.x 11 7 → ¬ v.x 2 13 → ¬ (v.x 4 25 ∧ ¬ v.l 25) → ¬ v.x 17 13 → ¬ (¬ v.t 25 ∧ v.l 25) → ¬ (v.x 0 10 ∧ v.l 10) → ¬ (¬ v.t 10 ∧ v.l 10) → ¬ (v.x 10 13 ∧ v.l 10) → ¬ (v.x 12 10 ∧ v.l 10) → ¬ (v.x 27 10 ∧ v.l 10) → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ v.x 26 7 → ¬ (¬ v.t 16 ∧ v.l 16) → ¬ (¬ v.t 1 ∧ v.l 1) → ¬ (v.x 15 10 ∧ v.l 10) → ¬ (v.x 3 1 ∧ v.l 1) → ¬ (v.x 6 1 ∧ v.l 1) → ¬ (v.x 14 1 ∧ ¬ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ (v.x 1 28 ∧ ¬ v.l 1) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (v.x 18 1 ∧ v.l 1) → ¬ (v.x 21 1 ∧ v.l 1) → ¬ (v.x 29 1 ∧ ¬ v.l 1) → ¬ v.g 10 → False := fun y70 y61 z8 z2 z145 z21 z153 z154 z152 z159 z155 z161 z173 z27 z205 z204 z160 z206 z207 z208 z209 z210 z211 z212 z213 z214 z100 =>
    c696 z204 z152 z205 z153 z154 z2 z206 z207 z8 z155 z208 z209 (fun w => c661 w y61 (fun w => c384 y70 w z100)) z210 z145 z173 z211 z159 (fun w => c605 w y70) z160 z21 z212 z213 z27 z161 z214
  have c1024 : ¬ v.l 7 → ¬ v.l 10 → ¬ (v.x 4 25 ∧ ¬ v.l 25) → ¬ (¬ v.t 22 ∧ ¬ v.l 22) → ¬ (¬ v.t 7 ∧ ¬ v.l 7) → ¬ (v.x 9 7 ∧ ¬ v.l 7) → ¬ v.g 7 → ¬ (v.x 27 10 ∧ ¬ v.l 10) → ¬ (v.x 12 10 ∧ ¬ v.l 10) → ¬ (v.x 15 10 ∧ ¬ v.l 10) → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 24 7 ∧ ¬ v.l 7) → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ (¬ v.t 10 ∧ ¬ v.l 10) → ¬ v.x 23 4 → ¬ v.x 8 4 → ¬ (¬ v.t 25 ∧ ¬ v.l 25) → ¬ (v.x 0 10 ∧ ¬ v.l 10) → ¬ (v.x 7 10 ∧ (v.l 7 ↔ v.l 10)) → False := fun z67 z70 z145 z108 z106 z111 z97 z151 z143 z150 z144 z121 z148 z140 z25 z6 z141 z142 z146 =>
    c552 z106 z140 z108 z141 z142 (fun w => c462 w z67) z6 z111 (fun w => c506 w z67) z143 (fun w => c508 w z67) z144 z145 z146 (fun w => c514 w z67) (fun w => c542 w z67) z148 (fun w => c547 w z70 (obtainBit (fun w => c327 z67 w z97))) z150 (fun w => c483 w z67) z25 z121 (fun w => c524 w z67) z151
  have c1025 : v.l 1 → ¬ v.x 8 4 → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ v.x 4 25 → ¬ v.x 23 4 → ¬ (¬ v.t 22 ∧ v.l 22) → ¬ (¬ v.t 7 ∧ v.l 7) → ¬ (v.x 7 10 ∧ v.l 7) → ¬ (v.x 5 7 ∧ ¬ v.l 7) → ¬ (v.x 20 7 ∧ ¬ v.l 7) → ¬ (v.x 24 7 ∧ v.l 7) → ¬ (v.x 7 19 ∧ ¬ v.l 7) → ¬ (¬ v.t 1 ∧ v.l 1) → ¬ (¬ v.t 16 ∧ v.l 16) → ¬ (v.x 3 1 ∧ v.l 1) → ¬ (v.x 6 1 ∧ v.l 1) → ¬ (v.x 14 1 ∧ ¬ v.l 1) → ¬ (v.x 1 28 ∧ ¬ v.l 1) → ¬ (v.x 18 1 ∧ v.l 1) → ¬ (v.x 21 1 ∧ v.l 1) → ¬ (v.x 29 1 ∧ ¬ v.l 1) → ¬ (v.x 9 7 ∧ v.l 7) → ¬ (v.x 1 7 ∧ (v.l 1 ↔ v.l 7)) → ¬ v.g 7 → ¬ (¬ v.t 22 ∧ ¬ v.l 22) → ¬ (¬ v.t 7 ∧ ¬ v.l 7) → ¬ (v.x 9 7 ∧ ¬ v.l 7) → ¬ (v.x 27 10 ∧ ¬ v.l 10) → ¬ (v.x 12 10 ∧ ¬ v.l 10) → ¬ (v.x 15 10 ∧ ¬ v.l 10) → ¬ (v.x 24 7 ∧ ¬ v.l 7) → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ (¬ v.t 10 ∧ ¬ v.l 10) → ¬ (¬ v.t 25 ∧ ¬ v.l 25) → ¬ (v.x 0 10 ∧ ¬ v.l 10) → ¬ (v.x 7 10 ∧ (v.l 7 ↔ v.l 10)) → ¬ v.g 10 → ¬ v.x 11 7 → ¬ (¬ v.t 25 ∧ v.l 25) → ¬ (v.x 0 10 ∧ v.l 10) → ¬ (¬ v.t 10 ∧ v.l 10) → ¬ (v.x 10 13 ∧ v.l 10) → ¬ (v.x 12 10 ∧ v.l 10) → ¬ (v.x 27 10 ∧ v.l 10) → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ v.x 26 7 → ¬ (v.x 15 10 ∧ v.l 10) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ v.g 1 → False := fun y61 z6 z2 z21 z14 z25 z126 z124 z133 z127 z136 z138 z158 z204 z205 z206 z207 z208 z210 z212 z213 z214 z129 z242 z97 z108 z106 z111 z151 z143 z150 z121 z148 z140 z141 z142 z146 z100 z8 z153 z154 z152 z159 z155 z161 z173 z27 z160 z209 z91 =>
    let z145 : ¬ (v.x 4 25 ∧ ¬ v.l 25) := (fun w => c536 w z14)
    let z76 : ¬ v.l 16 := (fun w => c231 y61 w z91)
    let z70 : ¬ v.l 10 := (fun w => c1023 w y61 z8 z2 z145 z21 z153 z154 z152 z159 z155 z161 z173 z27 z205 z204 z160 z206 z207 z208 z209 z210 (fun w => c689 w z76) z212 z213 z214 z100)
    let y67 : v.l 7 := obtainBit (fun w => c1024 w z70 z145 z108 z106 z111 z97 z151 z143 z150 (fun w => c535 w (obtainBit (fun w => c378 z70 w z100))) z121 z148 z140 z25 z6 z141 z142 z146)
    c783 z204 z124 z205 z126 z2 z206 z127 z207 z6 z129 (fun w => c505 w z8) z208 z242 (fun w => c734 w y61) z210 z14 z133 (fun w => c780 w y67 z76) z158 (fun w => c516 w (fun w => c333 y67 w z97)) z21 z212 z136 z213 z25 z138 (fun w => c523 w z27) z214
  have c1026 : ¬ v.t 4 → ¬ v.g 4 → ¬ (v.x 3 1 ∧ ¬ v.l 1) → ¬ (v.x 6 1 ∧ ¬ v.l 1) → ¬ (v.x 18 1 ∧ ¬ v.l 1) → ¬ (v.x 21 1 ∧ ¬ v.l 1) → ¬ (v.x 1 7 ∧ (v.l 1 ↔ v.l 7)) → ¬ v.g 7 → ¬ v.x 11 7 → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (v.x 3 1 ∧ v.l 1) → ¬ (v.x 6 1 ∧ v.l 1) → ¬ (v.x 18 1 ∧ v.l 1) → ¬ (v.x 21 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → v.t 1 → ¬ v.x 14 1 → ¬ v.x 29 1 → ¬ v.x 1 28 → v.t 25 → ¬ v.g 13 → False := fun z34 z94 z194 z195 z201 z202 z242 z97 z8 z197 z206 z207 z212 z213 z209 y31 z10 z29 z13 y55 z103 =>
    let z192 : ¬ (¬ v.t 1 ∧ ¬ v.l 1) := (fun w => c648 w y31)
    let z6 : ¬ v.x 8 4 := (fun w => c127 w z34)
    let z38 : ¬ v.t 8 := (fun w => c145 w z6)
    let z25 : ¬ v.x 23 4 := (fun w => c129 w z34)
    let z53 : ¬ v.t 23 := (fun w => c183 w z25)
    let z98 : ¬ v.g 8 := (fun w => c334 z38 z53 w)
    let z99 : ¬ v.g 9 := (fun w => c335 z38 z53 z98 w)
    let z14 : ¬ v.x 4 25 := (fun w => c128 w z34)
    let z157 : ¬ (v.x 4 25 ∧ v.l 25) := (fun w => c563 w z14)
    let y19 : v.x 10 22 := obtainBit (fun w => c1020 w z99 z8 z10 z29 z13 z157 z194 z195 z197 z201 z202 (fun w => c536 w z14) z206 z207 z209 z212 z213 y55 z103 y31 z97 z98 z94)
    let y52 : v.t 22 := obtainBit (fun w => c182 y19 w)
    let y37 : v.t 7 := obtainBit (fun w => c320 w y52 z97 z98)
    let z106 : ¬ (¬ v.t 7 ∧ ¬ v.l 7) := (fun w => c455 w y37)
    let z1 : ¬ v.x 0 10 := (fun w => c4 w y19)
    let z20 : ¬ v.x 15 10 := (fun w => c101 y19 w)
    let z44 : ¬ v.t 14 := (fun w => c165 w z10)
    let z59 : ¬ v.t 29 := (fun w => c196 w z29)
    let z104 : ¬ v.g 14 := (fun w => c436 z44 z59 w)
    let z91 : ¬ v.g 1 := (fun w => c199 (fun w => c110 w z1) (fun w => c167 w z20) (fun w => c437 z44 z59 z104 w) w)
    let z43 : ¬ v.t 13 := (fun w => c424 w (fun w => c194 w z13) z103 z104)
    let z2 : ¬ v.x 2 13 := (fun w => c162 w z43)
    let z21 : ¬ v.x 17 13 := (fun w => c164 w z43)
    let y46 : v.t 16 := obtainBit (fun w => c220 y31 w z91 (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w))
    let z193 : ¬ (¬ v.t 16 ∧ ¬ v.l 16) := (fun w => c650 w y46)
    let z108 : ¬ (¬ v.t 22 ∧ ¬ v.l 22) := (fun w => c459 w y52)
    let y16 : v.x 7 16 := obtainBit (fun w => c169 y46 w)
    let z4 : ¬ v.x 5 7 := (fun w => c21 w y16)
    let z109 : ¬ (v.x 5 7 ∧ v.l 7) := (fun w => c461 w z4)
    let z7 : ¬ v.x 9 7 := (fun w => c38 w y16)
    let z111 : ¬ (v.x 9 7 ∧ ¬ v.l 7) := (fun w => c465 w z7)
    let z196 : ¬ (v.x 14 1 ∧ v.l 1) := (fun w => c656 w z10)
    let z126 : ¬ (¬ v.t 22 ∧ v.l 22) := (fun w => c497 w y52)
    let z124 : ¬ (¬ v.t 7 ∧ v.l 7) := (fun w => c493 w y37)
    let z15 : ¬ v.x 7 10 := (fun w => c84 w y19)
    let z23 : ¬ v.x 20 7 := (fun w => c91 y16 w)
    let z26 : ¬ v.x 24 7 := (fun w => c92 y16 w)
    let z138 : ¬ (v.x 24 7 ∧ v.l 7) := (fun w => c521 w z26)
    let z17 : ¬ v.x 7 19 := (fun w => c914 w z94 z34)
    let z129 : ¬ (v.x 9 7 ∧ v.l 7) := (fun w => c503 w z7)
    let z28 : ¬ v.x 27 10 := (fun w => c102 y19 w)
    let z151 : ¬ (v.x 27 10 ∧ ¬ v.l 10) := (fun w => c550 w z28)
    let z9 : ¬ v.x 12 10 := (fun w => c52 w y19)
    let z143 : ¬ (v.x 12 10 ∧ ¬ v.l 10) := (fun w => c532 w z9)
    let z150 : ¬ (v.x 15 10 ∧ ¬ v.l 10) := (fun w => c548 w z20)
    let z121 : ¬ (v.x 24 7 ∧ ¬ v.l 7) := (fun w => c486 w z26)
    let z18 : ¬ v.x 10 13 := (fun w => c97 w y19)
    let z148 : ¬ (v.x 10 13 ∧ ¬ v.l 10) := (fun w => c543 w z18)
    let y40 : v.t 10 := obtainBit (fun w => c154 y19 w)
    let z140 : ¬ (¬ v.t 10 ∧ ¬ v.l 10) := (fun w => c526 w y40)
    let z141 : ¬ (¬ v.t 25 ∧ ¬ v.l 25) := (fun w => c528 w y55)
    let z142 : ¬ (v.x 0 10 ∧ ¬ v.l 10) := (fun w => c530 w z1)
    let z146 : ¬ (v.x 7 10 ∧ (v.l 7 ↔ v.l 10)) := (fun w => c538 w z15)
    let z100 : ¬ v.g 10 := (fun w => c352 (fun w => c147 w z7) (fun w => c185 w z26) z99 w)
    let z153 : ¬ (¬ v.t 25 ∧ v.l 25) := (fun w => c555 w y55)
    let z154 : ¬ (v.x 0 10 ∧ v.l 10) := (fun w => c557 w z1)
    let z152 : ¬ (¬ v.t 10 ∧ v.l 10) := (fun w => c553 w y40)
    let z159 : ¬ (v.x 10 13 ∧ v.l 10) := (fun w => c567 w z18)
    let z155 : ¬ (v.x 12 10 ∧ v.l 10) := (fun w => c559 w z9)
    let z161 : ¬ (v.x 27 10 ∧ v.l 10) := (fun w => c571 w z28)
    let z27 : ¬ v.x 26 7 := (fun w => c93 y16 w)
    let z160 : ¬ (v.x 15 10 ∧ v.l 10) := (fun w => c569 w z20)
    let z61 : ¬ v.l 1 := (fun w => c1025 w z6 z2 z21 z14 z25 z126 z124 (fun w => c511 w z15) (fun w => c499 w z4) (fun w => c517 w z23) z138 (fun w => c565 w z17) (fun w => c674 w y31) (fun w => c676 w y46) z206 z207 (fun w => c682 w z10) (fun w => c686 w z13) z212 z213 (fun w => c694 w z29) z129 z242 z97 z108 z106 z111 z151 z143 z150 z121 z148 z140 z141 z142 z146 z100 z8 z153 z154 z152 z159 z155 z161 (fun w => c602 w z15) z27 z160 z209 z91)
    let z199 : ¬ (v.x 1 28 ∧ v.l 1) := (fun w => c663 w z13)
    let z115 : ¬ (v.x 7 10 ∧ ¬ v.l 7) := (fun w => c473 w z15)
    let z119 : ¬ (v.x 20 7 ∧ v.l 7) := (fun w => c482 w z23)
    let z147 : ¬ (v.x 7 19 ∧ v.l 7) := (fun w => c541 w z17)
    let z203 : ¬ (v.x 29 1 ∧ v.l 1) := (fun w => c671 w z29)
    let y70 : v.l 10 := obtainBit (fun w => c600 (obtainBit (fun w => c1022 z61 w z2 z21 z6 z25 z108 z106 z115 z109 z119 z121 z147 z192 z193 z194 z195 z196 z199 z201 z202 z203 z111 z242 z97 z126 z124 z129 z161 z160 z159 z154 z138 z146 z153 z152 z155 z100 z8 z141 z27 z140 z148 z143 z151 (fun w => c597 w z15) z142 z197 z150 z14 z91)) w)
    let z67 : ¬ v.l 7 := (fun w => c1021 w y70 z157 z126 z124 z97 z129 z161 z160 z159 z154 z138 z146 z153 z152 z6 z25 z155 (fun w => c562 w (fun w => c384 y70 w z100)))
    c782 z192 z106 z193 z108 z2 z194 z109 z195 z6 z111 (fun w => c467 w z8) z196 z242 (fun w => c740 w z61) z199 z14 z115 (fun w => c781 w z67 (obtainBit (fun w => c225 z61 w z91))) z147 (fun w => c481 w (obtainBit (fun w => c327 z67 w z97))) z21 z201 z119 z202 z25 z121 (fun w => c488 w z27) z203
  have c1027 : v.x 7 10 → v.g 1 → ¬ v.g 0 → False := fun y15 y91 z90 =>
    c199 (fun w => c110 w (fun w => c2 w y15)) (fun w => c167 w (fun w => c85 y15 w)) z90 y91
  have c1028 : v.x 10 22 → v.g 1 → ¬ v.g 0 → False := fun y19 y91 z90 =>
    c199 (fun w => c110 w (fun w => c4 w y19)) (fun w => c167 w (fun w => c101 y19 w)) z90 y91
  have c1029 : v.x 1 25 → ¬ v.x 11 7 → ¬ v.l 13 → False := fun y12 z8 z73 =>
    let z3 : ¬ v.x 3 1 := (fun w => c12 w y12)
    let z33 : ¬ v.t 3 := (fun w => c124 w z3)
    let z22 : ¬ v.x 18 1 := (fun w => c74 y12 w)
    let z48 : ¬ v.t 18 := (fun w => c173 w z22)
    let z94 : ¬ v.g 4 := (fun w => c250 z33 z48 (fun w => c249 z33 z48 w) w)
    let z5 : ¬ v.x 6 1 := (fun w => c28 w y12)
    let z24 : ¬ v.x 21 1 := (fun w => c75 y12 w)
    let z11 : ¬ v.x 1 7 := (fun w => c61 w y12)
    let z36 : ¬ v.t 6 := (fun w => c132 w z5)
    let z51 : ¬ v.t 21 := (fun w => c179 w z24)
    let z97 : ¬ v.g 7 := (fun w => c301 z36 z51 (fun w => c300 z36 z51 w) w)
    let y31 : v.t 1 := obtainBit (fun w => c117 y12 w)
    let z10 : ¬ v.x 14 1 := (fun w => c56 w y12)
    let z29 : ¬ v.x 29 1 := (fun w => c76 y12 w)
    let z13 : ¬ v.x 1 28 := (fun w => c72 y12 w)
    let z103 : ¬ v.g 13 := (fun w => c431 z73 (obtainBit (fun w => c1013 w y12 z73 z97 z8)) w)
    let y34 : v.t 4 := obtainBit (fun w => c1026 w z94 (fun w => c652 w z3) (fun w => c654 w z5) (fun w => c667 w z22) (fun w => c669 w z24) (fun w => c776 w z11) z97 z8 (fun w => c658 w z11) (fun w => c678 w z3) (fun w => c680 w z5) (fun w => c690 w z22) (fun w => c692 w z24) (fun w => c684 w z11) y31 z10 z29 z13 (obtainBit (fun w => c188 y12 w)) z103)
    let z16 : ¬ v.x 7 16 := (fun w => c883 w z94 y34)
    let z44 : ¬ v.t 14 := (fun w => c165 w z10)
    let z59 : ¬ v.t 29 := (fun w => c196 w z29)
    let z104 : ¬ v.g 14 := (fun w => c436 z44 z59 w)
    let z43 : ¬ v.t 13 := (fun w => c424 w (fun w => c194 w z13) z103 z104)
    let y91 : v.g 1 := obtainBit (fun w => c220 y31 (fun w => c169 w z16) w (fun w => c232 (fun w => c122 w (fun w => c162 w z43)) (fun w => c171 w (fun w => c164 w z43)) w))
    let z90 : ¬ v.g 0 := (fun w => c437 z44 z59 z104 w)
    let z14 : ¬ v.x 4 25 := (fun w => c73 y12 w)
    let y26 : v.x 24 7 := obtainBit (fun w => c881 (fun w => c1027 w y91 z90) z16 w (fun w => c453 w y34) z11 z24 (fun w => c471 w z14) z8 z5 (fun w => c991 w y34 z94) (fun w => c885 w z94 y34) (fun w => c1028 w y91 z90) z94 (fun w => c509 w z14) (fun w => c491 w y34) (obtainBit (fun w => c849 w z94 y34)))
    c271 y34 (fun w => c175 w (fun w => c95 w y26)) z94 (fun w => c994 y26 w)
  have c1030 : ¬ v.t 10 → ¬ v.g 0 → v.g 1 → False := fun z40 z90 y91 =>
    c110 (obtainBit (fun w => c199 w (fun w => c167 w (fun w => c155 w z40)) z90 y91)) (fun w => c150 w z40)
  have c1031 : v.l 10 → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (v.x 1 25 ∧ (v.l 1 ↔ v.l 25)) → ¬ (¬ v.t 10 ∧ ¬ v.l 10) → ¬ v.x 2 13 → ¬ v.x 26 7 → ¬ (v.x 10 22 ∧ v.l 10) → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ (v.x 12 10 ∧ ¬ v.l 10) → ¬ (v.x 27 10 ∧ ¬ v.l 10) → ¬ v.x 17 13 → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (v.x 4 25 ∧ v.l 25) → ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ (v.x 6 1 ∧ ¬ v.l 1) → ¬ v.x 11 7 → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ (v.x 21 1 ∧ ¬ v.l 1) → v.g 1 → ¬ v.x 0 10 → ¬ v.x 29 1 → ¬ v.x 1 28 → ¬ v.x 14 1 → ¬ (v.x 1 25 ∧ v.l 25) → v.g 10 → False := fun y70 z197 z198 z140 z2 z27 z172 z148 z143 z151 z21 z171 z157 z192 z195 z8 z200 z202 y91 z1 z29 z13 z10 z156 y100 =>
    let z141 : ¬ (¬ v.t 25 ∧ ¬ v.l 25) := (fun w => c529 w (obtainBit (fun w => c382 y70 w y100)))
    let y61 : v.l 1 := obtainBit (fun w => c1018 z1 y70 z13 z8 z10 z2 z29 z21 z141 z27 z148 z140 z143 z157 z171 z172 z151 z156 y91 w)
    c673 z192 z140 (fun w => c651 w (obtainBit (fun w => c229 y61 w y91))) z141 (fun w => c530 w z1) z2 (fun w => c653 w y61) z195 z8 z143 (fun w => c656 w z10) z197 z198 (fun w => c663 w z13) z157 z171 z200 z148 z172 (fun w => c549 w y70) z21 (fun w => c668 w y61) z202 z27 z151 (fun w => c671 w z29)
  have c1032 : ¬ v.l 0 → ¬ v.l 10 → ¬ (¬ v.t 15 ∧ v.l 15) → ¬ v.x 11 7 → ¬ v.x 1 28 → ¬ v.x 2 13 → ¬ v.x 29 1 → ¬ v.x 17 13 → ¬ (v.x 4 25 ∧ ¬ v.l 25) → ¬ v.x 26 7 → ¬ v.x 14 1 → ¬ (¬ v.t 10 ∧ v.l 10) → ¬ (v.x 10 13 ∧ v.l 10) → ¬ (v.x 12 10 ∧ v.l 10) → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 27 10 ∧ v.l 10) → ¬ (¬ v.t 25 ∧ v.l 25) → ¬ (v.x 0 10 ∧ (v.l 0 ↔ v.l 10)) → ¬ (v.x 10 22 ∧ ¬ v.l 10) → ¬ v.g 0 → False := fun z60 z70 z220 z8 z13 z2 z29 z21 z145 z27 z10 z152 z159 z155 z173 z144 z161 z153 z217 z174 z90 =>
    c712 (fun w => c709 w z60) z152 z220 z153 z217 z2 z8 z155 z10 z144 z13 z145 z173 z159 z174 (fun w => c705 w (obtainBit (fun w => c208 z60 w z90)) z70) z21 z27 z161 z29
  have c1033 : v.x 24 7 → ¬ (v.x 4 25 ∧ ¬ v.l 25) → ¬ (v.x 1 25 ∧ (v.l 1 ↔ v.l 25)) → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ v.x 26 7 → ¬ v.x 11 7 → ¬ (¬ v.t 1 ∧ v.l 1) → ¬ (v.x 6 1 ∧ v.l 1) → ¬ (v.x 10 22 ∧ ¬ v.l 10) → ¬ (v.x 21 1 ∧ v.l 1) → v.g 1 → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ v.g 0 → v.g 10 → ¬ (v.x 10 22 ∧ v.l 10) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (v.x 4 25 ∧ v.l 25) → ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ (v.x 6 1 ∧ ¬ v.l 1) → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ (v.x 21 1 ∧ ¬ v.l 1) → ¬ v.x 0 10 → ¬ (v.x 1 25 ∧ v.l 25) → ¬ v.t 6 → v.t 7 → ¬ v.t 22 → ¬ v.g 6 → False := fun y26 z145 z198 z2 z21 z211 z173 z27 z8 z204 z207 z174 z213 y91 z144 z90 y100 z172 z171 z157 z192 z195 z200 z202 z1 z156 z36 y37 z52 z96 =>
    let y40 : v.t 10 := obtainBit (fun w => c1030 w z90 y91)
    let z152 : ¬ (¬ v.t 10 ∧ v.l 10) := (fun w => c553 w y40)
    let z11 : ¬ v.x 1 7 := (fun w => c69 w y26)
    let z30 : ¬ v.t 0 := (fun w => c110 w z1)
    let y45 : v.t 15 := obtainBit (fun w => c199 z30 w z90 y91)
    let y20 : v.x 15 10 := obtainBit (fun w => c167 y45 w)
    let z18 : ¬ v.x 10 13 := (fun w => c98 w y20)
    let z9 : ¬ v.x 12 10 := (fun w => c53 w y20)
    let z28 : ¬ v.x 27 10 := (fun w => c103 y20 w)
    let z29 : ¬ v.x 29 1 := (fun w => c845 w (fun w => c283 (fun w => c130 w (fun w => c24 w y26)) (fun w => c177 w (fun w => c106 w y26)) w) (fun w => c175 w (fun w => c95 w y26)) z52 y37 z36 z96)
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z56 : ¬ v.t 26 := (fun w => c190 w z27)
    let z104 : ¬ v.g 14 := (fun w => c846 y26 z52 z36 w)
    let z13 : ¬ v.x 1 28 := (fun w => c195 w (fun w => c422 (fun w => c161 w z2 z18 z21) w (fun w => c893 y20 (fun w => c386 z41 z56 (fun w => c385 z41 z56 w) w) w) z104))
    let z10 : ¬ v.x 14 1 := (fun w => c166 w (fun w => c441 w (fun w => c196 w z29) z104 z90))
    let z70 : ¬ v.l 10 := (fun w => c1031 w (fun w => c658 w z11) z198 (fun w => c526 w y40) z2 z27 z172 (fun w => c543 w z18) (fun w => c532 w z9) (fun w => c550 w z28) z21 z171 z157 z192 z195 z8 z200 z202 y91 z1 z29 z13 z10 z156 y100)
    let z159 : ¬ (v.x 10 13 ∧ v.l 10) := (fun w => c567 w z18)
    let z155 : ¬ (v.x 12 10 ∧ v.l 10) := (fun w => c559 w z9)
    let z161 : ¬ (v.x 27 10 ∧ v.l 10) := (fun w => c571 w z28)
    let z153 : ¬ (¬ v.t 25 ∧ v.l 25) := (fun w => c556 w (fun w => c380 z70 w y100))
    let z61 : ¬ v.l 1 := (fun w => c211 y91 (obtainBit (fun w => c1032 w z70 (fun w => c710 w y45) z8 z13 z2 z29 z21 z145 z27 z10 z152 z159 z155 z173 z144 z161 z153 (fun w => c701 w z1) z174 z90)) z30 w)
    c696 z204 z152 (fun w => c677 w (fun w => c227 z61 w y91)) z153 (fun w => c557 w z1) z2 (fun w => c679 w z61) z207 z8 z155 (fun w => c682 w z10) (fun w => c684 w z11) z198 (fun w => c686 w z13) z145 z173 z211 z159 z174 (fun w => c570 w z70) z21 (fun w => c691 w z61) z213 z27 z161 (fun w => c694 w z29)
  have c1034 : ¬ v.x 14 1 → ¬ (¬ v.t 25 ∧ v.l 25) → ¬ (v.x 1 25 ∧ (v.l 1 ↔ v.l 25)) → ¬ (v.x 0 10 ∧ v.l 10) → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ v.x 26 7 → ¬ (v.x 4 25 ∧ ¬ v.l 25) → ¬ (¬ v.t 1 ∧ v.l 1) → ¬ v.x 11 7 → ¬ (v.x 6 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ (v.x 10 22 ∧ ¬ v.l 10) → ¬ (v.x 21 1 ∧ v.l 1) → v.g 1 → ¬ v.t 0 → ¬ v.l 10 → ¬ v.x 29 1 → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 0 10 ∧ (v.l 0 ↔ v.l 10)) → ¬ v.g 0 → False := fun z10 z153 z198 z154 z2 z21 z211 z173 z27 z145 z204 z8 z207 z209 z174 z213 y91 z30 z70 z29 z144 z217 z90 =>
    let z152 : ¬ (¬ v.t 10 ∧ v.l 10) := (fun w => c554 w z70)
    let y45 : v.t 15 := obtainBit (fun w => c199 z30 w z90 y91)
    let y20 : v.x 15 10 := obtainBit (fun w => c167 y45 w)
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z56 : ¬ v.t 26 := (fun w => c190 w z27)
    let z13 : ¬ v.x 1 28 := (fun w => c195 w (fun w => c422 (fun w => c161 w z2 (fun w => c98 w y20) z21) w (fun w => c893 y20 (fun w => c386 z41 z56 (fun w => c385 z41 z56 w) w) w) (fun w => c436 (fun w => c165 w z10) (fun w => c196 w z29) w)))
    let z159 : ¬ (v.x 10 13 ∧ v.l 10) := (fun w => c568 w z70)
    let z155 : ¬ (v.x 12 10 ∧ v.l 10) := (fun w => c560 w z70)
    let z161 : ¬ (v.x 27 10 ∧ v.l 10) := (fun w => c572 w z70)
    let z61 : ¬ v.l 1 := (fun w => c211 y91 (obtainBit (fun w => c1032 w z70 (fun w => c710 w y45) z8 z13 z2 z29 z21 z145 z27 z10 z152 z159 z155 z173 z144 z161 z153 z217 z174 z90)) z30 w)
    c696 z204 z152 (fun w => c677 w (fun w => c227 z61 w y91)) z153 z154 z2 (fun w => c679 w z61) z207 z8 z155 (fun w => c682 w z10) z209 z198 (fun w => c686 w z13) z145 z173 z211 z159 z174 (fun w => c570 w z70) z21 (fun w => c691 w z61) z213 z27 z161 (fun w => c694 w z29)
  have c1035 : v.x 14 1 → v.g 4 → False := fun y10 y94 =>
    let z33 : ¬ v.t 3 := (fun w => c124 w (fun w => c10 w y10))
    let z48 : ¬ v.t 18 := (fun w => c173 w (fun w => c58 y10 w))
    c250 z33 z48 (fun w => c249 z33 z48 w) y94
  have c1036 : v.t 7 → ¬ v.x 17 13 → ¬ v.x 2 13 → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ v.x 26 7 → ¬ (¬ v.t 1 ∧ v.l 1) → ¬ v.x 11 7 → ¬ (v.x 10 22 ∧ ¬ v.l 10) → v.g 1 → ¬ v.g 0 → ¬ (v.x 10 22 ∧ v.l 10) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ v.x 0 10 → ¬ v.t 22 → ¬ v.x 1 25 → ¬ v.g 7 → False := fun y37 z21 z2 z211 z173 z27 z204 z8 z174 y91 z90 z172 z171 z192 z200 z1 z52 z12 z97 =>
    let y98 : v.g 8 := obtainBit (fun w => c322 y37 z52 z97 w)
    let z14 : ¬ v.x 4 25 := (fun w => c850 w y98)
    let z55 : ¬ v.t 25 := (fun w => c187 w z12 z14)
    let y40 : v.t 10 := obtainBit (fun w => c1030 w z90 y91)
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z56 : ¬ v.t 26 := (fun w => c190 w z27)
    let z101 : ¬ v.g 11 := (fun w => c385 z41 z56 w)
    let y100 : v.g 10 := obtainBit (fun w => c373 y40 z55 w z101)
    let y94 : v.g 4 := obtainBit (fun w => c950 (obtainBit (fun w => c1005 w y98)) w z55 y40 y100)
    let z10 : ¬ v.x 14 1 := (fun w => c1035 w y94)
    let z198 : ¬ (v.x 1 25 ∧ (v.l 1 ↔ v.l 25)) := (fun w => c660 w z12)
    let z145 : ¬ (v.x 4 25 ∧ ¬ v.l 25) := (fun w => c536 w z14)
    let z5 : ¬ v.x 6 1 := (fun w => c902 w y94)
    let z207 : ¬ (v.x 6 1 ∧ v.l 1) := (fun w => c680 w z5)
    let z24 : ¬ v.x 21 1 := (fun w => c898 w y94)
    let z213 : ¬ (v.x 21 1 ∧ v.l 1) := (fun w => c692 w z24)
    let z144 : ¬ (v.x 1 25 ∧ ¬ v.l 25) := (fun w => c534 w z12)
    let z157 : ¬ (v.x 4 25 ∧ v.l 25) := (fun w => c563 w z14)
    let z195 : ¬ (v.x 6 1 ∧ ¬ v.l 1) := (fun w => c654 w z5)
    let z202 : ¬ (v.x 21 1 ∧ ¬ v.l 1) := (fun w => c669 w z24)
    let z156 : ¬ (v.x 1 25 ∧ v.l 25) := (fun w => c561 w z12)
    let z36 : ¬ v.t 6 := (fun w => c132 w z5)
    let z54 : ¬ v.t 24 := (fun w => c185 w (fun w => c1033 w z145 z198 z2 z21 z211 z173 z27 z8 z204 z207 z174 z213 y91 z144 z90 y100 z172 z171 z157 z192 z195 z200 z202 z1 z156 z36 y37 z52 (fun w => c300 z36 (fun w => c179 w z24) w)))
    let z99 : ¬ v.g 9 := (fun w => c866 y40 w)
    let z11 : ¬ v.x 1 7 := (fun w => c36 (obtainBit (fun w => c147 (obtainBit (fun w => c352 w z54 z99 y100)) w)) w)
    let z30 : ¬ v.t 0 := (fun w => c110 w z1)
    let y20 : v.x 15 10 := obtainBit (fun w => c167 (obtainBit (fun w => c199 z30 w z90 y91)) w)
    let z18 : ¬ v.x 10 13 := (fun w => c98 w y20)
    let z29 : ¬ v.x 29 1 := (fun w => c854 z99 w z54 y40 z52 y37 z36)
    let z70 : ¬ v.l 10 := (fun w => c1031 w (fun w => c658 w z11) z198 (fun w => c526 w y40) z2 z27 z172 (fun w => c543 w z18) (fun w => c532 w (fun w => c53 w y20)) (fun w => c550 w (fun w => c103 y20 w)) z21 z171 z157 z192 z195 z8 z200 z202 y91 z1 z29 (fun w => c195 w (fun w => c422 (fun w => c161 w z2 z18 z21) w (fun w => c893 y20 (fun w => c386 z41 z56 z101 w) w) (fun w => c436 (fun w => c165 w z10) (fun w => c196 w z29) w))) z10 z156 y100)
    c556 (obtainBit (fun w => c1034 z10 w z198 (fun w => c557 w z1) z2 z21 z211 z173 z27 z145 z204 z8 z207 (fun w => c684 w z11) z174 z213 y91 z30 z70 z29 z144 (fun w => c701 w z1) z90)) (fun w => c380 z70 w y100)
  have c1037 : ¬ v.l 10 → ¬ v.g 10 → ¬ (v.x 1 25 ∧ (v.l 1 ↔ v.l 25)) → ¬ (v.x 0 10 ∧ v.l 10) → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ v.x 26 7 → ¬ (¬ v.t 1 ∧ v.l 1) → ¬ v.x 11 7 → ¬ (v.x 6 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ (v.x 10 22 ∧ ¬ v.l 10) → ¬ (v.x 21 1 ∧ v.l 1) → v.g 1 → ¬ v.t 0 → ¬ v.x 14 1 → ¬ v.x 29 1 → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 0 10 ∧ (v.l 0 ↔ v.l 10)) → ¬ v.g 0 → False := fun z70 z100 z198 z154 z2 z21 z211 z173 z27 z204 z8 z207 z209 z174 z213 y91 z30 z10 z29 z144 z217 z90 =>
    c555 (obtainBit (fun w => c1034 z10 w z198 z154 z2 z21 z211 z173 z27 (fun w => c537 w (obtainBit (fun w => c378 z70 w z100))) z204 z8 z207 z209 z174 z213 y91 z30 z70 z29 z144 z217 z90)) (obtainBit (fun w => c373 (obtainBit (fun w => c1030 w z90 y91)) w z100 (fun w => c385 (fun w => c157 w z8) (fun w => c190 w z27) w)))
  have c1038 : ¬ v.x 17 13 → ¬ v.x 2 13 → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ v.x 11 7 → ¬ v.x 26 7 → ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ (v.x 10 22 ∧ v.l 10) → v.g 1 → ¬ v.x 0 10 → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ (¬ v.t 1 ∧ v.l 1) → ¬ (v.x 10 22 ∧ ¬ v.l 10) → ¬ v.g 0 → ¬ v.t 22 → ¬ v.x 1 25 → ¬ v.g 7 → False := fun z21 z2 z200 z171 z8 z27 z192 z172 y91 z1 z211 z173 z204 z174 z90 z52 z12 z97 =>
    let y40 : v.t 10 := obtainBit (fun w => c1030 w z90 y91)
    let z140 : ¬ (¬ v.t 10 ∧ ¬ v.l 10) := (fun w => c526 w y40)
    let z37 : ¬ v.t 7 := (fun w => c1036 w z21 z2 z211 z173 z27 z204 z8 z174 y91 z90 z172 z171 z192 z200 z1 z52 z12 z97)
    let z39 : ¬ v.t 9 := (fun w => c147 w (fun w => c136 w z37))
    let z54 : ¬ v.t 24 := (fun w => c185 w (fun w => c143 w z37))
    let z100 : ¬ v.g 10 := (fun w => c352 z39 z54 (fun w => c351 z39 z54 w) w)
    let z198 : ¬ (v.x 1 25 ∧ (v.l 1 ↔ v.l 25)) := (fun w => c660 w z12)
    let y55 : v.t 25 := obtainBit (fun w => c373 y40 w z100 (fun w => c385 (fun w => c157 w z8) (fun w => c190 w z27) w))
    let y34 : v.t 4 := obtainBit (fun w => c128 (obtainBit (fun w => c187 y55 z12 w)) w)
    let y94 : v.g 4 := obtainBit (fun w => c271 y34 (fun w => c175 w (fun w => c141 w z37)) w (fun w => c283 (fun w => c130 w (fun w => c135 w z37)) (fun w => c177 w (fun w => c142 w z37)) w))
    let z5 : ¬ v.x 6 1 := (fun w => c902 w y94)
    let z11 : ¬ v.x 1 7 := (fun w => c138 w z37)
    let z24 : ¬ v.x 21 1 := (fun w => c898 w y94)
    let z30 : ¬ v.t 0 := (fun w => c110 w z1)
    let z10 : ¬ v.x 14 1 := (fun w => c1035 w y94)
    let z36 : ¬ v.t 6 := (fun w => c132 w z5)
    let z29 : ¬ v.x 29 1 := (fun w => c855 w y40 z54 z52 z36 y34)
    let y70 : v.l 10 := obtainBit (fun w => c1037 w z100 z198 (fun w => c557 w z1) z2 z21 z211 z173 z27 z204 z8 (fun w => c680 w z5) (fun w => c684 w z11) z174 (fun w => c692 w z24) y91 z30 z10 z29 (fun w => c534 w z12) (fun w => c701 w z1) z90)
    let z13 : ¬ v.x 1 28 := (fun w => c947 w (fun w => c318 z37 z52 z97 w) z52 z36 y34)
    let z141 : ¬ (¬ v.t 25 ∧ ¬ v.l 25) := (fun w => c528 w y55)
    let y20 : v.x 15 10 := obtainBit (fun w => c167 (obtainBit (fun w => c199 z30 w z90 y91)) w)
    let z148 : ¬ (v.x 10 13 ∧ ¬ v.l 10) := (fun w => c543 w (fun w => c98 w y20))
    let z143 : ¬ (v.x 12 10 ∧ ¬ v.l 10) := (fun w => c532 w (fun w => c53 w y20))
    let z157 : ¬ (v.x 4 25 ∧ v.l 25) := (fun w => c564 w (fun w => c384 y70 w z100))
    let z151 : ¬ (v.x 27 10 ∧ ¬ v.l 10) := (fun w => c550 w (fun w => c103 y20 w))
    let y61 : v.l 1 := obtainBit (fun w => c1018 z1 y70 z13 z8 z10 z2 z29 z21 z141 z27 z148 z140 z143 z157 z171 z172 z151 (fun w => c561 w z12) y91 w)
    c673 z192 z140 (fun w => c651 w (obtainBit (fun w => c229 y61 w y91))) z141 (fun w => c530 w z1) z2 (fun w => c653 w y61) (fun w => c654 w z5) z8 z143 (fun w => c656 w z10) (fun w => c658 w z11) z198 (fun w => c663 w z13) z157 z171 z200 z148 z172 (fun w => c549 w y70) z21 (fun w => c668 w y61) (fun w => c669 w z24) z27 z151 (fun w => c671 w z29)
  have c1042 : v.t 13 → v.g 7 → ¬ v.g 13 → False := fun y43 y97 z103 =>
    let z36 : ¬ v.t 6 := (fun w => c132 w (fun w => c835 w z103 y43))
    let z51 : ¬ v.t 21 := (fun w => c179 w (fun w => c1002 w z103 y43))
    c301 z36 z51 (fun w => c300 z36 z51 w) y97
  have c1043 : ¬ v.t 6 → ¬ v.t 21 → v.g 7 → False := fun z36 z51 y97 =>
    c301 z36 z51 (fun w => c300 z36 z51 w) y97
  have c1044 : v.l 10 → ¬ (¬ v.t 25 ∧ ¬ v.l 25) → ¬ v.x 17 13 → ¬ (v.x 3 1 ∧ ¬ v.l 1) → ¬ (v.x 18 1 ∧ ¬ v.l 1) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ v.x 11 7 → ¬ (v.x 27 10 ∧ ¬ v.l 10) → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ (v.x 12 10 ∧ ¬ v.l 10) → ¬ v.x 26 7 → ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ v.x 2 13 → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (¬ v.t 10 ∧ ¬ v.l 10) → ¬ (v.x 21 1 ∧ ¬ v.l 1) → ¬ (v.x 10 22 ∧ v.l 10) → v.g 1 → ¬ v.x 0 10 → ¬ v.x 1 28 → ¬ v.x 29 1 → ¬ v.x 14 1 → ¬ (v.x 1 25 ∧ v.l 25) → ¬ v.g 10 → False := fun y70 z141 z21 z194 z201 z171 z148 z8 z151 z200 z143 z27 z192 z2 z197 z140 z202 z172 y91 z1 z13 z29 z10 z156 z100 =>
    let z85 : ¬ v.l 25 := (fun w => c384 y70 w z100)
    let z157 : ¬ (v.x 4 25 ∧ v.l 25) := (fun w => c564 w z85)
    let y61 : v.l 1 := obtainBit (fun w => c1018 z1 y70 z13 z8 z10 z2 z29 z21 z141 z27 z148 z140 z143 z157 z171 z172 z151 z156 y91 w)
    c673 z192 z140 (fun w => c651 w (obtainBit (fun w => c229 y61 w y91))) z141 (fun w => c530 w z1) z2 z194 (fun w => c655 w y61) z8 z143 (fun w => c656 w z10) z197 (fun w => c661 w y61 z85) (fun w => c663 w z13) z157 z171 z200 z148 z172 (fun w => c549 w y70) z21 z201 z202 z27 z151 (fun w => c671 w z29)
  have c1045 : v.t 25 → ¬ (v.x 1 7 ∧ v.l 1) → ¬ v.x 11 7 → ¬ v.x 2 13 → ¬ v.x 14 1 → ¬ v.x 17 13 → ¬ v.x 29 1 → ¬ v.x 26 7 → ¬ v.x 1 28 → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 10 22 ∧ ¬ v.l 10) → ¬ v.g 0 → ¬ (v.x 1 25 ∧ (v.l 1 ↔ v.l 25)) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (¬ v.t 1 ∧ v.l 1) → v.g 1 → ¬ (v.x 21 1 ∧ v.l 1) → ¬ (v.x 3 1 ∧ ¬ v.l 1) → ¬ (v.x 18 1 ∧ ¬ v.l 1) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (v.x 21 1 ∧ ¬ v.l 1) → ¬ (v.x 10 22 ∧ v.l 10) → ¬ v.x 0 10 → ¬ (v.x 1 25 ∧ v.l 25) → False := fun y55 z209 z8 z2 z10 z21 z29 z27 z13 z173 z144 z174 z90 z198 z211 z204 y91 z213 z194 z201 z171 z200 z192 z197 z202 z172 z1 z156 =>
    let z153 : ¬ (¬ v.t 25 ∧ v.l 25) := (fun w => c555 w y55)
    let z30 : ¬ v.t 0 := (fun w => c110 w z1)
    let y45 : v.t 15 := obtainBit (fun w => c199 z30 w z90 y91)
    let y20 : v.x 15 10 := obtainBit (fun w => c167 y45 w)
    let z18 : ¬ v.x 10 13 := (fun w => c98 w y20)
    let z28 : ¬ v.x 27 10 := (fun w => c103 y20 w)
    let z9 : ¬ v.x 12 10 := (fun w => c53 w y20)
    let y40 : v.t 10 := obtainBit (fun w => c1030 w z90 y91)
    let z100 : ¬ v.g 10 := (fun w => c376 y40 y55 w (fun w => c385 (fun w => c157 w z8) (fun w => c190 w z27) w))
    let z70 : ¬ v.l 10 := (fun w => c1044 w (fun w => c528 w y55) z21 z194 z201 z171 (fun w => c543 w z18) z8 (fun w => c550 w z28) z200 (fun w => c532 w z9) z27 z192 z2 z197 (fun w => c526 w y40) z202 z172 y91 z1 z13 z29 z10 z156 z100)
    let z145 : ¬ (v.x 4 25 ∧ ¬ v.l 25) := (fun w => c537 w (obtainBit (fun w => c378 z70 w z100)))
    let z217 : ¬ (v.x 0 10 ∧ (v.l 0 ↔ v.l 10)) := (fun w => c701 w z1)
    c681 (obtainBit (fun w => c1034 z10 z153 z198 (fun w => c557 w z1) z2 z21 z211 z173 z27 z145 z204 z8 w z209 z174 z213 y91 z30 z70 z29 z144 z217 z90)) (fun w => c211 y91 (obtainBit (fun w => c1032 w z70 (fun w => c710 w y45) z8 z13 z2 z29 z21 z145 z27 z10 (fun w => c553 w y40) (fun w => c567 w z18) (fun w => c559 w z9) z173 z144 (fun w => c571 w z28) z153 z217 z174 z90)) z30 w)
  have c1046 : ¬ v.l 10 → ¬ (v.x 4 25 ∧ ¬ v.l 25) → ¬ v.t 0 → ¬ v.x 11 7 → v.g 1 → ¬ v.x 2 13 → ¬ v.x 14 1 → ¬ v.x 17 13 → ¬ v.x 29 1 → ¬ v.x 26 7 → ¬ v.x 1 28 → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 0 10 ∧ (v.l 0 ↔ v.l 10)) → ¬ (v.x 10 22 ∧ ¬ v.l 10) → ¬ v.g 0 → ¬ (v.x 1 25 ∧ (v.l 1 ↔ v.l 25)) → ¬ (v.x 0 10 ∧ v.l 10) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (¬ v.t 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ (v.x 21 1 ∧ v.l 1) → v.g 10 → False := fun z70 z145 z30 z8 y91 z2 z10 z21 z29 z27 z13 z173 z144 z217 z174 z90 z198 z154 z211 z204 z209 z213 y100 =>
    let z153 : ¬ (¬ v.t 25 ∧ v.l 25) := (fun w => c556 w (fun w => c380 z70 w y100))
    c681 (obtainBit (fun w => c1034 z10 z153 z198 z154 z2 z21 z211 z173 z27 z145 z204 z8 w z209 z174 z213 y91 z30 z70 z29 z144 z217 z90)) (fun w => c211 y91 (obtainBit (fun w => c1032 w z70 (fun w => c710 w (obtainBit (fun w => c199 z30 w z90 y91))) z8 z13 z2 z29 z21 z145 z27 z10 (fun w => c554 w z70) (fun w => c568 w z70) (fun w => c560 w z70) z173 z144 (fun w => c572 w z70) z153 z217 z174 z90)) z30 w)
  have c1047 : ¬ v.x 21 1 → ¬ v.x 29 1 → ¬ v.x 11 7 → v.g 1 → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (v.x 10 22 ∧ v.l 10) → ¬ v.x 0 10 → ¬ v.x 14 1 → ¬ v.x 26 7 → ¬ (v.x 1 25 ∧ v.l 25) → ¬ (v.x 1 25 ∧ (v.l 1 ↔ v.l 25)) → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 10 22 ∧ ¬ v.l 10) → ¬ v.g 0 → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (¬ v.t 1 ∧ v.l 1) → v.g 7 → False := fun z24 z29 z8 y91 z171 z172 z1 z10 z27 z156 z198 z173 z144 z174 z90 z211 z204 y97 =>
    let y5 : v.x 6 1 := obtainBit (fun w => c132 (obtainBit (fun w => c1043 w (fun w => c179 w z24) y97)) w)
    let z11 : ¬ v.x 1 7 := (fun w => c27 y5 w)
    let z209 : ¬ (v.x 1 7 ∧ v.l 1) := (fun w => c684 w z11)
    let z30 : ¬ v.t 0 := (fun w => c110 w z1)
    let y20 : v.x 15 10 := obtainBit (fun w => c167 (obtainBit (fun w => c199 z30 w z90 y91)) w)
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z56 : ¬ v.t 26 := (fun w => c190 w z27)
    let z101 : ¬ v.g 11 := (fun w => c385 z41 z56 w)
    let z43 : ¬ v.t 13 := (fun w => c1042 w y97 (fun w => c893 y20 (fun w => c386 z41 z56 z101 w) w))
    let z2 : ¬ v.x 2 13 := (fun w => c162 w z43)
    let z21 : ¬ v.x 17 13 := (fun w => c164 w z43)
    let z13 : ¬ v.x 1 28 := (fun w => c29 y5 w)
    let z213 : ¬ (v.x 21 1 ∧ v.l 1) := (fun w => c692 w z24)
    let y31 : v.t 1 := obtainBit (fun w => c114 y5 w)
    let z200 : ¬ (v.x 7 16 ∧ ¬ v.l 16) := (fun w => c665 w (fun w => c170 w (fun w => c223 y31 w y91 (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w))))
    let z192 : ¬ (¬ v.t 1 ∧ ¬ v.l 1) := (fun w => c648 w y31)
    let z197 : ¬ (v.x 1 7 ∧ ¬ v.l 1) := (fun w => c658 w z11)
    let z202 : ¬ (v.x 21 1 ∧ ¬ v.l 1) := (fun w => c669 w z24)
    let z55 : ¬ v.t 25 := (fun w => c1045 w z209 z8 z2 z10 z21 z29 z27 z13 z173 z144 z174 z90 z198 z211 z204 y91 z213 (fun w => c652 w (fun w => c9 w y5)) (fun w => c667 w (fun w => c30 y5 w)) z171 z200 z192 z197 z202 z172 z1 z156)
    let z14 : ¬ v.x 4 25 := (fun w => c189 w z55)
    let y40 : v.t 10 := obtainBit (fun w => c1030 w z90 y91)
    let y100 : v.g 10 := obtainBit (fun w => c373 y40 z55 w z101)
    let y70 : v.l 10 := obtainBit (fun w => c1046 w (fun w => c536 w z14) z30 z8 y91 z2 z10 z21 z29 z27 z13 z173 z144 (fun w => c701 w z1) z174 z90 z198 (fun w => c557 w z1) z211 z204 z209 z213 y100)
    let z140 : ¬ (¬ v.t 10 ∧ ¬ v.l 10) := (fun w => c526 w y40)
    let z148 : ¬ (v.x 10 13 ∧ ¬ v.l 10) := (fun w => c543 w (fun w => c98 w y20))
    let z143 : ¬ (v.x 12 10 ∧ ¬ v.l 10) := (fun w => c532 w (fun w => c53 w y20))
    let z151 : ¬ (v.x 27 10 ∧ ¬ v.l 10) := (fun w => c550 w (fun w => c103 y20 w))
    let z157 : ¬ (v.x 4 25 ∧ v.l 25) := (fun w => c563 w z14)
    c655 (obtainBit (fun w => c1031 y70 z197 z198 z140 z2 z27 z172 z148 z143 z151 z21 z171 z157 z192 w z8 z200 z202 y91 z1 z29 z13 z10 z156 y100)) (obtainBit (fun w => c1018 z1 y70 z13 z8 z10 z2 z29 z21 (fun w => c529 w (obtainBit (fun w => c382 y70 w y100))) z27 z148 z140 z143 z157 z171 z172 z151 z156 y91 w))
  have c1048 : v.g 10 → ¬ v.l 1 → ¬ v.x 11 7 → ¬ (v.x 12 10 ∧ ¬ v.l 10) → ¬ v.x 2 13 → ¬ v.x 0 10 → ¬ v.x 17 13 → ¬ v.x 1 28 → v.g 1 → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (v.x 10 22 ∧ v.l 10) → ¬ v.x 29 1 → ¬ v.x 14 1 → ¬ v.x 26 7 → ¬ (v.x 27 10 ∧ ¬ v.l 10) → ¬ (v.x 1 25 ∧ v.l 25) → v.l 10 → v.t 10 → False := fun y100 z61 z8 z143 z2 z1 z21 z13 y91 z148 z171 z172 z29 z10 z27 z151 z156 y70 y40 =>
    c189 (obtainBit (fun w => c563 (obtainBit (fun w => c1018 z1 y70 z13 z8 z10 z2 z29 z21 (fun w => c529 w (obtainBit (fun w => c382 y70 w y100))) z27 z148 (fun w => c526 w y40) z143 w z171 z172 z151 z156 y91 z61)) w)) (fun w => c376 y40 w y100 (fun w => c385 (fun w => c157 w z8) (fun w => c190 w z27) w))
  have c1049 : ¬ v.l 1 → v.l 10 → ¬ v.x 11 7 → ¬ (v.x 12 10 ∧ ¬ v.l 10) → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ v.x 1 28 → v.g 1 → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (v.x 10 22 ∧ v.l 10) → ¬ v.x 29 1 → ¬ v.x 14 1 → ¬ v.x 26 7 → ¬ (v.x 27 10 ∧ ¬ v.l 10) → ¬ (v.x 1 25 ∧ v.l 25) → ¬ v.x 0 10 → v.t 10 → False := fun z61 y70 z8 z143 z2 z21 z13 y91 z148 z171 z172 z29 z10 z27 z151 z156 z1 y40 =>
    let z30 : ¬ v.t 0 := (fun w => c110 w z1)
    let y60 : v.l 0 := obtainBit (fun w => c207 y91 w z30 z61)
    let z44 : ¬ v.t 14 := (fun w => c165 w z10)
    let z59 : ¬ v.t 29 := (fun w => c196 w z29)
    let z90 : ¬ v.g 0 := (fun w => c437 z44 z59 (fun w => c436 z44 z59 w) w)
    let z100 : ¬ v.g 10 := (fun w => c1048 w z61 z8 z143 z2 z1 z21 z13 y91 z148 z171 z172 z29 z10 z27 z151 z156 y70 y40)
    c707 (fun w => c698 w y60) (fun w => c526 w y40) (fun w => c699 w (obtainBit (fun w => c199 z30 w z90 y91))) (fun w => c528 w (obtainBit (fun w => c373 y40 w z100 (fun w => c385 (fun w => c157 w z8) (fun w => c190 w z27) w)))) (fun w => c701 w z1) z2 z8 z143 z10 z156 z13 (fun w => c564 w (fun w => c384 y70 w z100)) z171 z148 z172 (fun w => c706 w (fun w => c214 y60 w z90) y70) z21 z27 z151 z29
  have c1050 : ¬ v.g 10 → v.l 10 → ¬ (v.x 3 1 ∧ ¬ v.l 1) → ¬ (v.x 18 1 ∧ ¬ v.l 1) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ v.x 11 7 → ¬ (v.x 27 10 ∧ ¬ v.l 10) → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ (v.x 12 10 ∧ ¬ v.l 10) → ¬ v.x 26 7 → ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ v.x 2 13 → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (v.x 10 22 ∧ v.l 10) → v.g 1 → ¬ v.x 0 10 → ¬ v.x 1 28 → ¬ v.x 29 1 → ¬ v.x 14 1 → ¬ (v.x 1 25 ∧ v.l 25) → ¬ v.x 17 13 → v.t 10 → False := fun z100 y70 z194 z201 z171 z148 z8 z151 z200 z143 z27 z192 z2 z197 z172 y91 z1 z13 z29 z10 z156 z21 y40 =>
    let y61 : v.l 1 := obtainBit (fun w => c1049 w y70 z8 z143 z2 z21 z13 y91 z148 z171 z172 z29 z10 z27 z151 z156 z1 y40)
    let z85 : ¬ v.l 25 := (fun w => c384 y70 w z100)
    c673 z192 (fun w => c526 w y40) (fun w => c651 w (obtainBit (fun w => c229 y61 w y91))) (fun w => c528 w (obtainBit (fun w => c373 y40 w z100 (fun w => c385 (fun w => c157 w z8) (fun w => c190 w z27) w)))) (fun w => c530 w z1) z2 z194 (fun w => c655 w y61) z8 z143 (fun w => c656 w z10) z197 (fun w => c661 w y61 z85) (fun w => c663 w z13) (fun w => c564 w z85) z171 z200 z148 z172 (fun w => c549 w y70) z21 z201 (fun w => c670 w y61) z27 z151 (fun w => c671 w z29)
  have c1051 : v.l 10 → ¬ v.x 1 28 → ¬ v.x 2 13 → ¬ v.x 26 7 → ¬ (v.x 10 22 ∧ v.l 10) → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ (v.x 12 10 ∧ ¬ v.l 10) → ¬ (v.x 27 10 ∧ ¬ v.l 10) → ¬ v.x 17 13 → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (v.x 1 25 ∧ (v.l 1 ↔ v.l 25)) → ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ (v.x 6 1 ∧ ¬ v.l 1) → ¬ v.x 11 7 → ¬ (v.x 7 16 ∧ ¬ v.l 16) → v.g 1 → ¬ v.x 0 10 → ¬ v.x 29 1 → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ v.x 14 1 → ¬ (v.x 1 25 ∧ v.l 25) → v.t 10 → ¬ (v.x 3 1 ∧ ¬ v.l 1) → ¬ (v.x 18 1 ∧ ¬ v.l 1) → False := fun y70 z13 z2 z27 z172 z148 z143 z151 z21 z171 z198 z192 z195 z8 z200 y91 z1 z29 z197 z10 z156 y40 z194 z201 =>
    let y61 : v.l 1 := obtainBit (fun w => c1049 w y70 z8 z143 z2 z21 z13 y91 z148 z171 z172 z29 z10 z27 z151 z156 z1 y40)
    let y100 : v.g 10 := obtainBit (fun w => c1050 w y70 z194 z201 z171 z148 z8 z151 z200 z143 z27 z192 z2 z197 z172 y91 z1 z13 z29 z10 z156 z21 y40)
    c563 (obtainBit (fun w => c673 z192 (fun w => c526 w y40) (fun w => c651 w (obtainBit (fun w => c229 y61 w y91))) (fun w => c529 w (obtainBit (fun w => c382 y70 w y100))) (fun w => c530 w z1) z2 z194 z195 z8 z143 (fun w => c656 w z10) z197 z198 (fun w => c663 w z13) w z171 z200 z148 z172 (fun w => c549 w y70) z21 z201 (fun w => c670 w y61) z27 z151 (fun w => c671 w z29))) (fun w => c189 w (fun w => c376 y40 w y100 (fun w => c385 (fun w => c157 w z8) (fun w => c190 w z27) w)))
  have c1052 : v.g 10 → ¬ v.x 29 1 → ¬ v.t 0 → ¬ v.x 11 7 → ¬ v.x 2 13 → ¬ v.x 14 1 → ¬ v.x 17 13 → v.g 1 → ¬ v.x 26 7 → ¬ v.x 1 28 → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 0 10 ∧ (v.l 0 ↔ v.l 10)) → ¬ (v.x 10 22 ∧ ¬ v.l 10) → ¬ v.g 0 → ¬ (v.x 1 25 ∧ (v.l 1 ↔ v.l 25)) → ¬ (v.x 0 10 ∧ v.l 10) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (¬ v.t 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ v.l 10 → False := fun y100 z29 z30 z8 z2 z10 z21 y91 z27 z13 z173 z144 z217 z174 z90 z198 z154 z211 z204 z209 z70 =>
    let z145 : ¬ (v.x 4 25 ∧ ¬ v.l 25) := (fun w => c536 w (fun w => c189 w (fun w => c376 (obtainBit (fun w => c1030 w z90 y91)) w y100 (fun w => c385 (fun w => c157 w z8) (fun w => c190 w z27) w))))
    c693 (obtainBit (fun w => c1046 z70 z145 z30 z8 y91 z2 z10 z21 z29 z27 z13 z173 z144 z217 z174 z90 z198 z154 z211 z204 z209 w y100)) (fun w => c211 y91 (obtainBit (fun w => c1032 w z70 (fun w => c710 w (obtainBit (fun w => c199 z30 w z90 y91))) z8 z13 z2 z29 z21 z145 z27 z10 (fun w => c554 w z70) (fun w => c568 w z70) (fun w => c560 w z70) z173 z144 (fun w => c572 w z70) (fun w => c556 w (fun w => c380 z70 w y100)) z217 z174 z90)) z30 w)
  have c1053 : ¬ v.x 29 1 → ¬ v.x 14 1 → ¬ v.x 11 7 → v.g 1 → ¬ v.x 26 7 → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 10 22 ∧ ¬ v.l 10) → ¬ v.g 0 → ¬ (v.x 1 25 ∧ (v.l 1 ↔ v.l 25)) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (¬ v.t 1 ∧ v.l 1) → ¬ (v.x 10 22 ∧ v.l 10) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ v.x 0 10 → ¬ (v.x 1 25 ∧ v.l 25) → v.g 7 → False := fun z29 z10 z8 y91 z27 z173 z144 z174 z90 z198 z211 z204 z172 z171 z1 z156 y97 =>
    let y24 : v.x 21 1 := obtainBit (fun w => c1047 w z29 z8 y91 z171 z172 z1 z10 z27 z156 z198 z173 z144 z174 z90 z211 z204 y97)
    let z13 : ¬ v.x 1 28 := (fun w => c78 w y24)
    let z30 : ¬ v.t 0 := (fun w => c110 w z1)
    let y45 : v.t 15 := obtainBit (fun w => c199 z30 w z90 y91)
    let y20 : v.x 15 10 := obtainBit (fun w => c167 y45 w)
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z56 : ¬ v.t 26 := (fun w => c190 w z27)
    let z101 : ¬ v.g 11 := (fun w => c385 z41 z56 w)
    let z43 : ¬ v.t 13 := (fun w => c997 y24 (fun w => c165 w z10) w (fun w => c893 y20 (fun w => c386 z41 z56 z101 w) w))
    let z2 : ¬ v.x 2 13 := (fun w => c162 w z43)
    let z18 : ¬ v.x 10 13 := (fun w => c98 w y20)
    let z9 : ¬ v.x 12 10 := (fun w => c53 w y20)
    let z28 : ¬ v.x 27 10 := (fun w => c103 y20 w)
    let z21 : ¬ v.x 17 13 := (fun w => c164 w z43)
    let y31 : v.t 1 := obtainBit (fun w => c120 y24 w)
    let z5 : ¬ v.x 6 1 := (fun w => c31 w y24)
    let z11 : ¬ v.x 1 7 := (fun w => c68 w y24)
    let y40 : v.t 10 := obtainBit (fun w => c1030 w z90 y91)
    let z3 : ¬ v.x 3 1 := (fun w => c15 w y24)
    let z22 : ¬ v.x 18 1 := (fun w => c104 w y24)
    let z70 : ¬ v.l 10 := (fun w => c1051 w z13 z2 z27 z172 (fun w => c543 w z18) (fun w => c532 w z9) (fun w => c550 w z28) z21 z171 z198 (fun w => c648 w y31) (fun w => c654 w z5) z8 (fun w => c665 w (fun w => c170 w (fun w => c223 y31 w y91 (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w)))) y91 z1 z29 (fun w => c658 w z11) z10 z156 y40 (fun w => c652 w z3) (fun w => c667 w z22))
    let z217 : ¬ (v.x 0 10 ∧ (v.l 0 ↔ v.l 10)) := (fun w => c701 w z1)
    let z209 : ¬ (v.x 1 7 ∧ v.l 1) := (fun w => c684 w z11)
    let z100 : ¬ v.g 10 := (fun w => c1052 w z29 z30 z8 z2 z10 z21 y91 z27 z13 z173 z144 z217 z174 z90 z198 (fun w => c557 w z1) z211 z204 z209 z70)
    let y85 : v.l 25 := obtainBit (fun w => c378 z70 w z100)
    let z155 : ¬ (v.x 12 10 ∧ v.l 10) := (fun w => c559 w z9)
    let z145 : ¬ (v.x 4 25 ∧ ¬ v.l 25) := (fun w => c537 w y85)
    let z153 : ¬ (¬ v.t 25 ∧ v.l 25) := (fun w => c555 w (obtainBit (fun w => c373 y40 w z100 z101)))
    let z152 : ¬ (¬ v.t 10 ∧ v.l 10) := (fun w => c553 w y40)
    let z159 : ¬ (v.x 10 13 ∧ v.l 10) := (fun w => c567 w z18)
    let z161 : ¬ (v.x 27 10 ∧ v.l 10) := (fun w => c571 w z28)
    c693 (obtainBit (fun w => c1016 y85 z155 z8 z10 z2 z29 z21 z145 z27 z153 z152 z159 z13 z173 z174 z161 y91 z204 (fun w => c678 w z3) (fun w => c680 w z5) z209 z211 (fun w => c690 w z22) w z100)) (fun w => c211 y91 (obtainBit (fun w => c1032 w z70 (fun w => c710 w y45) z8 z13 z2 z29 z21 z145 z27 z10 z152 z159 z155 z173 z144 z161 z153 z217 z174 z90)) z30 w)
  have c1054 : v.x 29 1 → v.g 7 → False := fun y29 y97 =>
    let z36 : ¬ v.t 6 := (fun w => c132 w (fun w => c32 w y29))
    let z51 : ¬ v.t 21 := (fun w => c179 w (fun w => c108 w y29))
    c301 z36 z51 (fun w => c300 z36 z51 w) y97
  have c1057 : v.x 14 1 → v.g 7 → False := fun y10 y97 =>
    let z36 : ¬ v.t 6 := (fun w => c132 w (fun w => c26 w y10))
    let z51 : ¬ v.t 21 := (fun w => c179 w (fun w => c59 y10 w))
    c301 z36 z51 (fun w => c300 z36 z51 w) y97
  have c1059 : v.g 10 → ¬ v.x 2 13 → ¬ (v.x 1 25 ∧ (v.l 1 ↔ v.l 25)) → ¬ v.x 11 7 → ¬ v.x 26 7 → ¬ (v.x 10 22 ∧ v.l 10) → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ (v.x 12 10 ∧ ¬ v.l 10) → ¬ (v.x 27 10 ∧ ¬ v.l 10) → ¬ v.x 17 13 → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (v.x 15 10 ∧ ¬ v.l 10) → ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ (v.x 6 1 ∧ ¬ v.l 1) → ¬ (v.x 3 1 ∧ ¬ v.l 1) → ¬ (v.x 14 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (¬ v.t 16 ∧ ¬ v.l 16) → ¬ (v.x 1 28 ∧ v.l 1) → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ (v.x 18 1 ∧ ¬ v.l 1) → ¬ (v.x 21 1 ∧ ¬ v.l 1) → ¬ (v.x 29 1 ∧ v.l 1) → v.l 10 → v.t 10 → False := fun y100 z2 z198 z8 z27 z172 z148 z143 z151 z21 z171 z150 z192 z195 z194 z196 z197 z193 z199 z200 z201 z202 z203 y70 y40 =>
    c189 (obtainBit (fun w => c563 (obtainBit (fun w => c673 z192 (fun w => c526 w y40) z193 (fun w => c529 w (obtainBit (fun w => c382 y70 w y100))) (fun w => c531 w y70) z2 z194 z195 z8 z143 z196 z197 z198 z199 w z171 z200 z148 z172 z150 z21 z201 z202 z27 z151 z203)) w)) (fun w => c376 y40 w y100 (fun w => c385 (fun w => c157 w z8) (fun w => c190 w z27) w))
  have c1060 : ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ (v.x 15 10 ∧ ¬ v.l 10) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ v.x 11 7 → ¬ (v.x 27 10 ∧ ¬ v.l 10) → ¬ (v.x 12 10 ∧ ¬ v.l 10) → ¬ v.x 26 7 → ¬ (v.x 14 1 ∧ v.l 1) → v.l 1 → ¬ (v.x 29 1 ∧ v.l 1) → ¬ (v.x 10 22 ∧ v.l 10) → v.g 1 → v.l 10 → v.t 10 → ¬ (v.x 1 25 ∧ (v.l 1 ↔ v.l 25)) → ¬ v.g 13 → ¬ v.g 14 → ¬ v.x 10 13 → False := fun z2 z21 z150 z171 z8 z151 z143 z27 z196 y61 z203 z172 y91 y70 y40 z198 z103 z104 z18 =>
    let z192 : ¬ (¬ v.t 1 ∧ ¬ v.l 1) := (fun w => c649 w y61)
    let y76 : v.l 16 := obtainBit (fun w => c229 y61 w y91)
    let z193 : ¬ (¬ v.t 16 ∧ ¬ v.l 16) := (fun w => c651 w y76)
    let z148 : ¬ (v.x 10 13 ∧ ¬ v.l 10) := (fun w => c543 w z18)
    let z195 : ¬ (v.x 6 1 ∧ ¬ v.l 1) := (fun w => c655 w y61)
    let z194 : ¬ (v.x 3 1 ∧ ¬ v.l 1) := (fun w => c653 w y61)
    let z197 : ¬ (v.x 1 7 ∧ ¬ v.l 1) := (fun w => c659 w y61)
    let z199 : ¬ (v.x 1 28 ∧ v.l 1) := (fun w => c663 w (fun w => c195 w (fun w => c422 (fun w => c161 w z2 z18 z21) w z103 z104)))
    let z200 : ¬ (v.x 7 16 ∧ ¬ v.l 16) := (fun w => c666 w y76)
    let z201 : ¬ (v.x 18 1 ∧ ¬ v.l 1) := (fun w => c668 w y61)
    let z202 : ¬ (v.x 21 1 ∧ ¬ v.l 1) := (fun w => c670 w y61)
    let z100 : ¬ v.g 10 := (fun w => c1059 w z2 z198 z8 z27 z172 z148 z143 z151 z21 z171 z150 z192 z195 z194 z196 z197 z193 z199 z200 z201 z202 z203 y70 y40)
    c673 z192 (fun w => c526 w y40) z193 (fun w => c528 w (obtainBit (fun w => c373 y40 w z100 (fun w => c385 (fun w => c157 w z8) (fun w => c190 w z27) w)))) (fun w => c531 w y70) z2 z194 z195 z8 z143 z196 z197 z198 z199 (fun w => c564 w (fun w => c384 y70 w z100)) z171 z200 z148 z172 z150 z21 z201 z202 z27 z151 z203
  have c1062 : v.x 17 13 → ¬ v.x 1 25 → ¬ v.l 13 → False := fun y21 z12 z73 =>
    let z2 : ¬ v.x 2 13 := (fun w => c8 w y21)
    c1009 z12 (obtainBit (fun w => c164 y21 w)) z73 (fun w => c717 w z2) (obtainBit (fun w => c172 y21 w)) (fun w => c122 w z2) (fun w => c99 w y21)
  have c1063 : v.t 13 → v.l 10 → ¬ v.x 11 7 → ¬ v.l 13 → ¬ v.x 2 13 → False := fun y43 y70 z8 z73 z2 =>
    let z12 : ¬ v.x 1 25 := (fun w => c1029 w z8 z73)
    let z21 : ¬ v.x 17 13 := (fun w => c1062 w z12 z73)
    let y18 : v.x 10 13 := obtainBit (fun w => c161 y43 z2 w z21)
    let z42 : ¬ v.t 12 := (fun w => c159 w (fun w => c51 w y18))
    let z57 : ¬ v.t 27 := (fun w => c192 w (fun w => c100 y18 w))
    let z103 : ¬ v.g 13 := (fun w => c403 z42 z57 (fun w => c402 z42 z57 w) w)
    let y88 : v.l 28 := obtainBit (fun w => c429 z73 w z103)
    let z19 : ¬ v.x 10 22 := (fun w => c97 y18 w)
    let y27 : v.x 26 7 := obtainBit (fun w => c944 y70 (fun w => c626 w y88) w (fun w => c557 w (fun w => c3 w y18)) z8 (fun w => c569 w (fun w => c98 y18 w)) (fun w => c597 w (fun w => c83 w y18)) (fun w => c599 w z19) (fun w => c623 w y43) (fun w => c561 w z12) (fun w => c627 w z2) (fun w => c630 w y88) (fun w => c632 w y70 z73) (fun w => c1011 w) (obtainBit (fun w => c153 y18 w)))
    let z32 : ¬ v.t 2 := (fun w => c122 w z2)
    let z47 : ¬ v.t 17 := (fun w => c171 w z21)
    c1005 (fun w => c885 y27 (fun w => c250 (fun w => c124 w (fun w => c988 w z103 y43)) (fun w => c173 w (fun w => c989 w z103 y43)) (fun w => c233 z32 z47 (fun w => c232 z32 z47 w) w) w) w) (obtainBit (fun w => c322 (obtainBit (fun w => c144 y27 w)) (fun w => c181 w z19) (fun w => c1042 y43 w z103) w))
  have c1064 : ¬ v.t 4 → v.t 10 → ¬ (v.x 7 16 ∧ v.l 7) → ¬ (v.x 24 7 ∧ ¬ v.l 7) → ¬ (v.x 5 7 ∧ v.l 7) → ¬ (v.x 9 7 ∧ ¬ v.l 7) → ¬ (v.x 7 10 ∧ ¬ v.l 7) → ¬ (v.x 20 7 ∧ v.l 7) → ¬ v.x 10 13 → ¬ (v.x 1 7 ∧ v.l 7) → ¬ (v.x 7 19 ∧ v.l 7) → ¬ (¬ v.t 26 ∧ ¬ v.l 26) → ¬ (v.x 11 7 ∧ (v.l 11 ↔ v.l 7)) → ¬ v.g 7 → ¬ (v.x 9 7 ∧ v.l 7) → ¬ (v.x 24 7 ∧ v.l 7) → ¬ (v.x 7 10 ∧ (v.l 7 ↔ v.l 10)) → v.l 10 → ¬ v.x 1 25 → ¬ v.g 10 → v.t 7 → False := fun z34 y40 z134 z121 z109 z111 z115 z119 z18 z131 z147 z257 z258 z97 z129 z138 z146 y70 z12 z100 y37 =>
    let z14 : ¬ v.x 4 25 := (fun w => c128 w z34)
    let y101 : v.g 11 := obtainBit (fun w => c373 y40 (fun w => c187 w z12 z14) z100 w)
    let y71 : v.l 11 := obtainBit (fun w => c383 y101 y70 y40 w)
    let z6 : ¬ v.x 8 4 := (fun w => c127 w z34)
    let z25 : ¬ v.x 23 4 := (fun w => c129 w z34)
    let y52 : v.t 22 := obtainBit (fun w => c322 y37 w z97 (fun w => c334 (fun w => c145 w z6) (fun w => c183 w z25) w))
    let y19 : v.x 10 22 := obtainBit (fun w => c181 y52 w)
    let z1 : ¬ v.x 0 10 := (fun w => c4 w y19)
    let z9 : ¬ v.x 12 10 := (fun w => c52 w y19)
    let z28 : ¬ v.x 27 10 := (fun w => c102 y19 w)
    let z20 : ¬ v.x 15 10 := (fun w => c101 y19 w)
    let z67 : ¬ v.l 7 := (fun w => c1021 w y70 (fun w => c563 w z14) (fun w => c497 w y52) (fun w => c493 w y37) z97 z129 (fun w => c571 w z28) (fun w => c569 w z20) (fun w => c567 w z18) (fun w => c557 w z1) z138 z146 (fun w => c556 w (fun w => c384 y70 w z100)) (fun w => c553 w y40) z6 z25 (fun w => c559 w z9) (fun w => c561 w z12))
    c826 (fun w => c455 w y37) (fun w => c817 w y71) (fun w => c459 w y52) z257 z1 z109 z6 z111 z258 z9 z131 z12 z14 z115 z134 z147 z18 (fun w => c481 w (obtainBit (fun w => c327 z67 w z97))) z20 z119 z25 z121 (fun w => c824 w (obtainBit (fun w => c399 y71 w y101)) z67) z28
  have c1065 : ¬ v.t 1 → v.g 4 → False := fun z31 y94 =>
    let z33 : ¬ v.t 3 := (fun w => c124 w (fun w => c113 w z31))
    let z48 : ¬ v.t 18 := (fun w => c173 w (fun w => c119 w z31))
    c250 z33 z48 (fun w => c249 z33 z48 w) y94
  have c1067 : ¬ v.l 3 → ¬ (¬ v.t 16 ∧ ¬ v.l 16) → ¬ (v.x 14 1 ∧ v.l 1) → ¬ (¬ v.t 3 ∧ ¬ v.l 3) → ¬ (v.x 29 1 ∧ v.l 1) → ¬ (v.x 6 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ v.t 13 → ¬ (v.x 21 1 ∧ v.l 1) → ¬ (v.x 1 28 ∧ v.l 1) → ¬ (v.x 1 25 ∧ v.l 1) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ (v.x 18 1 ∧ (v.l 18 ↔ v.l 1)) → v.l 1 → ¬ v.g 3 → False := fun z63 z193 z196 z232 z203 z207 z209 z43 z213 z199 z231 z211 z192 z235 y61 z93 =>
    c752 z192 z232 z193 (fun w => c745 w (obtainBit (fun w => c259 z63 w z93))) (fun w => c162 w z43) (fun w => c748 w z63 y61) z207 z196 z209 z231 z199 z211 (fun w => c164 w z43) z235 z213 z203
  have c1068 : v.l 1 → ¬ (v.x 4 25 ∧ ¬ v.l 4) → ¬ (¬ v.t 4 ∧ ¬ v.l 4) → ¬ v.x 17 13 → ¬ v.x 2 13 → ¬ (v.x 7 19 ∧ ¬ v.l 19) → ¬ (v.x 18 1 ∧ ¬ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (v.x 1 25 ∧ v.l 1) → v.g 4 → v.t 3 → ¬ v.t 13 → ¬ (v.x 18 1 ∧ (v.l 18 ↔ v.l 1)) → v.g 1 → False := fun y61 z132 z105 z21 z2 z165 z201 z209 z211 z231 y94 y33 z43 z235 y91 =>
    let z192 : ¬ (¬ v.t 1 ∧ ¬ v.l 1) := (fun w => c649 w y61)
    let z193 : ¬ (¬ v.t 16 ∧ ¬ v.l 16) := (fun w => c651 w (obtainBit (fun w => c229 y61 w y91)))
    let z196 : ¬ (v.x 14 1 ∧ v.l 1) := (fun w => c656 w (fun w => c1035 w y94))
    let y3 : v.x 3 1 := obtainBit (fun w => c124 y33 w)
    let z203 : ¬ (v.x 29 1 ∧ v.l 1) := (fun w => c671 w (fun w => c16 y3 w))
    let z207 : ¬ (v.x 6 1 ∧ v.l 1) := (fun w => c680 w (fun w => c902 w y94))
    let z213 : ¬ (v.x 21 1 ∧ v.l 1) := (fun w => c692 w (fun w => c898 w y94))
    let z199 : ¬ (v.x 1 28 ∧ v.l 1) := (fun w => c663 w (fun w => c13 y3 w))
    let z32 : ¬ v.t 2 := (fun w => c122 w z2)
    let z47 : ¬ v.t 17 := (fun w => c171 w z21)
    let y64 : v.l 4 := obtainBit (fun w => c264 y94 (obtainBit (fun w => c1067 w z193 z196 (fun w => c742 w y33) z203 z207 z209 z43 z213 z199 z231 z211 z192 z235 y61 (fun w => c233 z32 z47 (fun w => c232 z32 z47 w) w))) y33 w)
    c770 z192 z105 z193 (fun w => c458 w (obtainBit (fun w => c280 y64 w y94))) z2 (fun w => c653 w y61) z207 (fun w => c502 w y64) z196 z209 z231 z199 z132 z211 z165 z21 z201 z213 (fun w => c520 w y64) z203
  have c1070 : ¬ v.l 4 → ¬ (v.x 3 1 ∧ v.l 1) → v.g 4 → ¬ v.x 17 13 → ¬ (v.x 1 25 ∧ ¬ v.l 1) → ¬ v.x 2 13 → ¬ (v.x 7 19 ∧ v.l 19) → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ (¬ v.t 16 ∧ v.l 16) → ¬ (v.x 1 28 ∧ ¬ v.l 1) → ¬ (v.x 18 1 ∧ v.l 1) → ¬ (v.x 29 1 ∧ ¬ v.l 1) → False := fun z64 z206 y94 z21 z229 z2 z169 z197 z200 z205 z210 z212 z214 =>
    c771 (fun w => c674 w (obtainBit (fun w => c1065 w y94))) (fun w => c492 w z64) z205 (fun w => c496 w (fun w => c278 z64 w y94)) z2 z206 (fun w => c654 w (fun w => c902 w y94)) (fun w => c464 w z64) (fun w => c682 w (fun w => c1035 w y94)) z197 z229 z210 (fun w => c472 w z64) z200 z169 z21 z212 (fun w => c669 w (fun w => c898 w y94)) (fun w => c485 w z64) z214
  have c1071 : ¬ v.x 18 1 → v.g 4 → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ (v.x 1 25 ∧ ¬ v.l 1) → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (v.x 7 19 ∧ v.l 19) → v.g 1 → ¬ (¬ v.t 4 ∧ ¬ v.l 4) → ¬ (v.x 7 19 ∧ ¬ v.l 19) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (v.x 1 25 ∧ v.l 1) → ¬ v.t 13 → v.t 7 → ¬ v.g 7 → ¬ v.g 13 → False := fun z22 y94 z2 z21 z200 z229 z197 z169 y91 z105 z165 z209 z211 z231 z43 y37 z97 z103 =>
    let z32 : ¬ v.t 2 := (fun w => c122 w z2)
    let z47 : ¬ v.t 17 := (fun w => c171 w z21)
    let z93 : ¬ v.g 3 := (fun w => c233 z32 z47 (fun w => c232 z32 z47 w) w)
    let y33 : v.t 3 := obtainBit (fun w => c250 w (fun w => c173 w z22) z93 y94)
    let z10 : ¬ v.x 14 1 := (fun w => c1035 w y94)
    let y3 : v.x 3 1 := obtainBit (fun w => c124 y33 w)
    let z29 : ¬ v.x 29 1 := (fun w => c16 y3 w)
    let z13 : ¬ v.x 1 28 := (fun w => c13 y3 w)
    let z235 : ¬ (v.x 18 1 ∧ (v.l 18 ↔ v.l 1)) := (fun w => c749 w z22)
    let z61 : ¬ v.l 1 := (fun w => c1068 w (fun w => c509 w (fun w => c850 w (obtainBit (fun w => c322 y37 (fun w => c181 w (fun w => c1028 w y91 (fun w => c437 (fun w => c165 w z10) (fun w => c196 w z29) (fun w => c420 z43 (fun w => c194 w z13) z103 w) w))) z97 w)))) z105 z21 z2 z165 (fun w => c667 w z22) z209 z211 z231 y94 y33 z43 z235 y91)
    let z205 : ¬ (¬ v.t 16 ∧ v.l 16) := (fun w => c677 w (fun w => c227 z61 w y91))
    let z210 : ¬ (v.x 1 28 ∧ ¬ v.l 1) := (fun w => c686 w z13)
    let z214 : ¬ (v.x 29 1 ∧ ¬ v.l 1) := (fun w => c694 w z29)
    let y63 : v.l 3 := obtainBit (fun w => c260 y94 w y33 (obtainBit (fun w => c1070 w (fun w => c679 w z61) y94 z21 z229 z2 z169 z197 z200 z205 z210 (fun w => c690 w z22) z214)))
    c757 (fun w => c674 w (obtainBit (fun w => c1065 w y94))) (fun w => c753 w y33) z205 (fun w => c756 w (fun w => c265 y63 w z93)) z2 (fun w => c747 w y63 z61) (fun w => c654 w (fun w => c902 w y94)) (fun w => c682 w z10) z197 z229 z210 z200 z21 z235 (fun w => c669 w (fun w => c898 w y94)) z214
  have c1072 : ¬ v.l 16 → v.l 18 → ¬ (v.x 6 1 ∧ ¬ v.l 1) → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ v.x 2 13 → ¬ (v.x 21 1 ∧ ¬ v.l 1) → ¬ (¬ v.t 1 ∧ v.l 1) → ¬ v.x 17 13 → ¬ (v.x 14 1 ∧ ¬ v.l 1) → ¬ (v.x 3 1 ∧ (v.l 3 ↔ v.l 1)) → ¬ (v.x 29 1 ∧ ¬ v.l 1) → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ (v.x 1 28 ∧ ¬ v.l 1) → ¬ (¬ v.t 18 ∧ v.l 18) → ¬ (¬ v.t 3 ∧ v.l 3) → ¬ (v.x 1 25 ∧ ¬ v.l 1) → v.g 1 → False := fun z76 y78 z195 z197 z2 z202 z204 z21 z208 z234 z214 z200 z210 z237 z236 z229 y91 =>
    c757 z204 z236 (fun w => c677 w z76) z237 z2 z234 z195 z208 z197 z229 z210 z200 z21 (fun w => c750 w y78 (fun w => c229 w z76 y91)) z202 z214
  have c1073 : v.l 4 → ¬ v.t 3 → ¬ v.x 17 13 → ¬ (v.x 3 1 ∧ ¬ v.l 1) → ¬ v.x 2 13 → ¬ (v.x 7 19 ∧ ¬ v.l 19) → ¬ (v.x 1 25 ∧ ¬ v.l 1) → ¬ (v.x 1 28 ∧ v.l 1) → ¬ (v.x 29 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (v.x 1 25 ∧ v.l 1) → v.g 4 → v.g 1 → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (v.x 3 1 ∧ (v.l 3 ↔ v.l 1)) → ¬ (v.x 29 1 ∧ ¬ v.l 1) → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ (v.x 1 28 ∧ ¬ v.l 1) → ¬ (¬ v.t 18 ∧ v.l 18) → False := fun y64 z33 z21 z194 z2 z165 z229 z199 z203 z209 z211 z231 y94 y91 z197 z234 z214 z200 z210 z237 =>
    let y31 : v.t 1 := obtainBit (fun w => c1065 w y94)
    let z63 : ¬ v.l 3 := (fun w => c262 y94 w z33 y64)
    let z32 : ¬ v.t 2 := (fun w => c122 w z2)
    let z47 : ¬ v.t 17 := (fun w => c171 w z21)
    let z5 : ¬ v.x 6 1 := (fun w => c902 w y94)
    let z24 : ¬ v.x 21 1 := (fun w => c898 w y94)
    let z10 : ¬ v.x 14 1 := (fun w => c1035 w y94)
    let y76 : v.l 16 := obtainBit (fun w => c1072 w (obtainBit (fun w => c259 z63 w (fun w => c233 z32 z47 (fun w => c232 z32 z47 w) w))) (fun w => c654 w z5) z197 z2 (fun w => c669 w z24) (fun w => c674 w y31) z21 (fun w => c682 w z10) z234 z214 z200 z210 z237 (fun w => c754 w z63) z229 y91)
    c770 (fun w => c648 w y31) (fun w => c454 w y64) (fun w => c651 w y76) (fun w => c458 w (obtainBit (fun w => c280 y64 w y94))) z2 z194 (fun w => c680 w z5) (fun w => c502 w y64) (fun w => c656 w z10) z209 z231 z199 (fun w => c510 w y64) z211 z165 z21 (fun w => c668 w (obtainBit (fun w => c227 w y76 y91))) (fun w => c692 w z24) (fun w => c520 w y64) z203
  have c1074 : v.l 1 → v.g 1 → ¬ (v.x 14 1 ∧ v.l 1) → ¬ (¬ v.t 18 ∧ ¬ v.l 18) → ¬ (v.x 29 1 ∧ v.l 1) → ¬ (v.x 6 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ v.t 13 → ¬ (v.x 21 1 ∧ v.l 1) → ¬ (v.x 1 28 ∧ v.l 1) → ¬ (v.x 1 25 ∧ v.l 1) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (v.x 3 1 ∧ (v.l 3 ↔ v.l 1)) → ¬ (¬ v.t 3 ∧ ¬ v.l 3) → ¬ v.l 18 → False := fun y61 y91 z196 z233 z203 z207 z209 z43 z213 z199 z231 z211 z234 z232 z78 =>
    c752 (fun w => c649 w y61) z232 (fun w => c651 w (obtainBit (fun w => c229 y61 w y91))) z233 (fun w => c162 w z43) z234 z207 z196 z209 z231 z199 z211 (fun w => c164 w z43) (fun w => c751 w z78 y61) z213 z203
  have c1075 : v.t 4 → v.x 26 7 → ¬ (v.x 1 25 ∧ ¬ v.l 1) → ¬ v.x 2 13 → ¬ v.t 13 → ¬ (v.x 1 25 ∧ v.l 1) → ¬ v.g 7 → ¬ v.g 13 → ¬ v.x 17 13 → False := fun y34 y27 z229 z2 z43 z231 z97 z103 z21 =>
    let y94 : v.g 4 := obtainBit (fun w => c885 y27 w y34)
    let y31 : v.t 1 := obtainBit (fun w => c1065 w y94)
    let z16 : ¬ v.x 7 16 := (fun w => c93 w y27)
    let z32 : ¬ v.t 2 := (fun w => c122 w z2)
    let z47 : ¬ v.t 17 := (fun w => c171 w z21)
    let z92 : ¬ v.g 2 := (fun w => c232 z32 z47 w)
    let y91 : v.g 1 := obtainBit (fun w => c220 y31 (fun w => c169 w z16) w z92)
    let z10 : ¬ v.x 14 1 := (fun w => c1035 w y94)
    let z200 : ¬ (v.x 7 16 ∧ ¬ v.l 16) := (fun w => c665 w z16)
    let z11 : ¬ v.x 1 7 := (fun w => c70 w y27)
    let z197 : ¬ (v.x 1 7 ∧ ¬ v.l 1) := (fun w => c658 w z11)
    let z17 : ¬ v.x 7 19 := (fun w => c96 w y27)
    let z169 : ¬ (v.x 7 19 ∧ v.l 19) := (fun w => c591 w z17)
    let z165 : ¬ (v.x 7 19 ∧ ¬ v.l 19) := (fun w => c581 w z17)
    let z209 : ¬ (v.x 1 7 ∧ v.l 1) := (fun w => c684 w z11)
    let z211 : ¬ (v.x 7 16 ∧ v.l 16) := (fun w => c688 w z16)
    let y22 : v.x 18 1 := obtainBit (fun w => c1071 w y94 z2 z21 z200 z229 z197 z169 y91 (fun w => c453 w y34) z165 z209 z211 z231 z43 (obtainBit (fun w => c144 y27 w)) z97 z103)
    let y48 : v.t 18 := obtainBit (fun w => c174 y22 w)
    let z29 : ¬ v.x 29 1 := (fun w => c105 y22 w)
    let z203 : ¬ (v.x 29 1 ∧ v.l 1) := (fun w => c671 w z29)
    let z5 : ¬ v.x 6 1 := (fun w => c902 w y94)
    let z24 : ¬ v.x 21 1 := (fun w => c898 w y94)
    let z13 : ¬ v.x 1 28 := (fun w => c77 w y22)
    let z199 : ¬ (v.x 1 28 ∧ v.l 1) := (fun w => c663 w z13)
    let z3 : ¬ v.x 3 1 := (fun w => c14 w y22)
    let z234 : ¬ (v.x 3 1 ∧ (v.l 3 ↔ v.l 1)) := (fun w => c746 w z3)
    let z33 : ¬ v.t 3 := (fun w => c124 w z3)
    let z214 : ¬ (v.x 29 1 ∧ ¬ v.l 1) := (fun w => c694 w z29)
    let z210 : ¬ (v.x 1 28 ∧ ¬ v.l 1) := (fun w => c686 w z13)
    let z64 : ¬ v.l 4 := (fun w => c1073 w z33 z21 (fun w => c652 w z3) z2 z165 z229 z199 z203 z209 z211 z231 y94 y91 z197 z234 z214 z200 z210 (fun w => c755 w y48))
    let y63 : v.l 3 := obtainBit (fun w => c258 y94 w z33 z64)
    let z61 : ¬ v.l 1 := (fun w => c1074 w y91 (fun w => c656 w z10) (fun w => c744 w y48) z203 (fun w => c680 w z5) z209 z43 (fun w => c692 w z24) z199 z231 z211 z234 (fun w => c743 w y63) (fun w => c265 y63 w (fun w => c233 z32 z47 z92 w)))
    c771 (fun w => c674 w y31) (fun w => c491 w y34) (fun w => c677 w (fun w => c227 z61 w y91)) (fun w => c496 w (fun w => c278 z64 w y94)) z2 (fun w => c678 w z3) (fun w => c654 w z5) (fun w => c464 w z64) (fun w => c682 w z10) z197 z229 z210 (fun w => c472 w z64) z200 z169 z21 (fun w => c691 w z61) (fun w => c669 w z24) (fun w => c485 w z64) z214
  have c1076 : v.x 26 7 → ¬ v.g 7 → ¬ (v.x 11 7 ∧ (v.l 11 ↔ v.l 7)) → v.l 10 → ¬ v.x 1 25 → ¬ v.x 2 13 → ¬ v.t 13 → ¬ v.g 13 → ¬ v.x 17 13 → False := fun y27 z97 z258 y70 z12 z2 z43 z103 z21 =>
    let y37 : v.t 7 := obtainBit (fun w => c144 y27 w)
    let z34 : ¬ v.t 4 := (fun w => c1075 w y27 (fun w => c733 w z12) z2 z43 (fun w => c739 w z12) z97 z103 z21)
    let z26 : ¬ v.x 24 7 := (fun w => c109 w y27)
    let z7 : ¬ v.x 9 7 := (fun w => c42 w y27)
    let z15 : ¬ v.x 7 10 := (fun w => c88 w y27)
    let z39 : ¬ v.t 9 := (fun w => c147 w z7)
    let z54 : ¬ v.t 24 := (fun w => c185 w z26)
    let z40 : ¬ v.t 10 := (fun w => c1064 z34 w (fun w => c513 w (fun w => c93 w y27)) (fun w => c486 w z26) (fun w => c461 w (fun w => c25 w y27)) (fun w => c465 w z7) (fun w => c473 w z15) (fun w => c482 w (fun w => c107 w y27)) (fun w => c163 w z43) (fun w => c507 w (fun w => c70 w y27)) (fun w => c541 w (fun w => c96 w y27)) (fun w => c818 w (obtainBit (fun w => c191 y27 w))) z258 z97 (fun w => c503 w z7) (fun w => c521 w z26) (fun w => c538 w z15) y70 z12 (fun w => c352 z39 z54 (fun w => c351 z39 z54 w) w) y37)
    c322 y37 (fun w => c181 w (fun w => c154 w z40)) z97 (fun w => c334 (fun w => c145 w (fun w => c127 w z34)) (fun w => c183 w (fun w => c129 w z34)) w)
  have c1077 : ¬ v.t 10 → v.g 1 → False := fun z40 y91 =>
    c198 (fun w => c110 w (fun w => c150 w z40)) (fun w => c167 w (fun w => c155 w z40)) (obtainBit (fun w => c1030 z40 w y91))
  have c1078 : v.x 10 22 → v.g 1 → False := fun y19 y91 =>
    let z30 : ¬ v.t 0 := (fun w => c110 w (fun w => c4 w y19))
    let z45 : ¬ v.t 15 := (fun w => c167 w (fun w => c101 y19 w))
    c199 z30 z45 (fun w => c198 z30 z45 w) y91
  have c1079 : ¬ v.t 15 → v.g 0 → v.g 1 → False := fun z45 y90 y91 =>
    c204 (obtainBit (fun w => c198 w z45 y90)) z45 y90 y91
  have c1080 : v.g 0 → v.g 1 → False := fun y90 y91 =>
    let y45 : v.t 15 := obtainBit (fun w => c1079 w y90 y91)
    c110 (obtainBit (fun w => c202 w y45 y90 y91)) (fun w => c5 w (obtainBit (fun w => c167 y45 w)))
  have c1081 : ¬ v.t 7 → v.t 10 → ¬ v.g 11 → ¬ v.x 1 25 → ¬ v.g 4 → False := fun z37 y40 z101 z12 z94 =>
    let z39 : ¬ v.t 9 := (fun w => c147 w (fun w => c136 w z37))
    let z54 : ¬ v.t 24 := (fun w => c185 w (fun w => c143 w z37))
    c187 (obtainBit (fun w => c373 y40 w (fun w => c352 z39 z54 (fun w => c351 z39 z54 w) w) z101)) z12 (fun w => c128 w (fun w => c849 z37 z94 w))
  have c1082 : v.g 1 → ¬ v.g 4 → ¬ v.g 11 → ¬ v.x 1 25 → ¬ v.g 7 → False := fun y91 z94 z101 z12 z97 =>
    let y40 : v.t 10 := obtainBit (fun w => c1077 w y91)
    let y98 : v.g 8 := obtainBit (fun w => c322 (obtainBit (fun w => c1081 w y40 z101 z12 z94)) (fun w => c181 w (fun w => c1078 w y91)) z97 w)
    let z55 : ¬ v.t 25 := (fun w => c187 w z12 (fun w => c850 w y98))
    c950 (obtainBit (fun w => c1005 w y98)) z94 z55 y40 (obtainBit (fun w => c373 y40 z55 w z101))
  have c1083 : v.t 10 → ¬ v.x 21 1 → ¬ (v.x 11 7 ∧ ¬ v.l 7) → v.l 19 → ¬ v.g 4 → ¬ (v.x 4 25 ∧ v.l 4) → ¬ (v.x 1 7 ∧ ¬ v.l 7) → ¬ v.x 6 1 → ¬ (v.x 26 7 ∧ ¬ v.l 7) → ¬ v.g 7 → ¬ (v.x 10 13 ∧ v.l 10) → v.l 10 → ¬ v.g 11 → ¬ v.x 1 25 → v.t 4 → False := fun y40 z24 z112 y79 z94 z114 z113 z5 z122 z97 z159 y70 z101 z12 y34 =>
    let y37 : v.t 7 := obtainBit (fun w => c849 w z94 y34)
    let y55 : v.t 25 := obtainBit (fun w => c990 y40 w z101 y34 z94)
    let y14 : v.x 4 25 := obtainBit (fun w => c187 y55 z12 w)
    let y52 : v.t 22 := obtainBit (fun w => c322 y37 w z97 (fun w => c850 y14 w))
    let z7 : ¬ v.x 9 7 := (fun w => c991 w y34 z94)
    let y19 : v.x 10 22 := obtainBit (fun w => c181 y52 w)
    let z26 : ¬ v.x 24 7 := (fun w => c186 w (fun w => c868 w (fun w => c147 w z7) y55 y40))
    let z15 : ¬ v.x 7 10 := (fun w => c84 w y19)
    let z67 : ¬ v.l 7 := (fun w => c1021 w y70 (fun w => c564 w (fun w => c384 y70 w (fun w => c376 y40 y55 w z101))) (fun w => c497 w y52) (fun w => c493 w y37) z97 (fun w => c503 w z7) (fun w => c571 w (fun w => c102 y19 w)) (fun w => c569 w (fun w => c101 y19 w)) z159 (fun w => c557 w (fun w => c4 w y19)) (fun w => c521 w z26) (fun w => c538 w z15) (fun w => c555 w y55) (fun w => c553 w y40) (fun w => c33 w y14) (fun w => c80 y14 w) (fun w => c559 w (fun w => c52 w y19)) (fun w => c561 w z12))
    let z64 : ¬ v.l 4 := (fun w => c282 w y79 z94)
    c490 (fun w => c453 w y34) (fun w => c455 w y37) (fun w => c458 w y79) (fun w => c459 w y52) (fun w => c462 w z67) z5 (fun w => c464 w z64) (fun w => c465 w z7) z112 z113 z114 (fun w => c473 w z15) (fun w => c475 w (fun w => c883 w z94 y34)) (fun w => c479 w z67 y79) (fun w => c481 w (obtainBit (fun w => c327 z67 w z97))) (fun w => c483 w z67) z24 (fun w => c485 w z64) (fun w => c486 w z26) z122
  have c1084 : v.t 4 → ¬ v.g 4 → ¬ v.x 26 7 → ¬ (¬ v.t 4 ∧ v.l 4) → ¬ v.x 11 7 → ¬ (v.x 4 25 ∧ v.l 4) → ¬ v.g 7 → v.l 19 → ¬ (v.x 10 13 ∧ v.l 10) → v.l 10 → ¬ v.x 1 25 → ¬ v.g 2 → False := fun y34 z94 z27 z123 z8 z114 z97 y79 z159 y70 z12 z92 =>
    let z16 : ¬ v.x 7 16 := (fun w => c883 w z94 y34)
    let z101 : ¬ v.g 11 := (fun w => c385 (fun w => c157 w z8) (fun w => c190 w z27) w)
    let z31 : ¬ v.t 1 := (fun w => c220 w (fun w => c169 w z16) (fun w => c1082 w z94 z101 z12 z97) z92)
    let z24 : ¬ v.x 21 1 := (fun w => c120 w z31)
    let z11 : ¬ v.x 1 7 := (fun w => c116 w z31)
    let z5 : ¬ v.x 6 1 := (fun w => c114 w z31)
    let z40 : ¬ v.t 10 := (fun w => c1083 w z24 (fun w => c467 w z8) y79 z94 z114 (fun w => c469 w z11) z5 (fun w => c488 w z27) z97 z159 y70 z101 z12 y34)
    let z19 : ¬ v.x 10 22 := (fun w => c154 w z40)
    let y37 : v.t 7 := obtainBit (fun w => c849 w z94 y34)
    let y26 : v.x 24 7 := obtainBit (fun w => c881 (fun w => c152 w z40) z16 w (fun w => c453 w y34) z11 z24 z114 z8 z5 (fun w => c991 w y34 z94) z27 z19 z94 (fun w => c509 w (fun w => c850 w (obtainBit (fun w => c322 y37 (fun w => c181 w z19) z97 w)))) z123 y37)
    c271 y34 (fun w => c175 w (fun w => c95 w y26)) z94 (fun w => c994 y26 w)
  have c1085 : ¬ v.l 7 → ¬ (v.x 5 7 ∧ ¬ v.l 7) → ¬ v.x 23 4 → ¬ v.x 8 4 → ¬ (v.x 7 19 ∧ ¬ v.l 7) → ¬ v.g 7 → ¬ (v.x 7 16 ∧ ¬ v.l 7) → ¬ (¬ v.t 22 ∧ v.l 22) → ¬ (v.x 7 10 ∧ ¬ v.l 7) → ¬ (v.x 1 7 ∧ ¬ v.l 7) → ¬ (v.x 26 7 ∧ ¬ v.l 7) → ¬ (v.x 11 7 ∧ ¬ v.l 7) → ¬ (v.x 9 7 ∧ (v.l 9 ↔ v.l 7)) → ¬ (¬ v.t 24 ∧ v.l 24) → ¬ (¬ v.t 9 ∧ v.l 9) → ¬ (v.x 20 7 ∧ ¬ v.l 7) → v.l 24 → False := fun z67 z127 z25 z6 z158 z97 z116 z126 z115 z113 z122 z112 z252 z255 z254 z136 y84 =>
    c815 (fun w => c494 w z67) z254 z126 z255 z127 z6 z252 z112 z113 z115 z116 z158 (fun w => c481 w (obtainBit (fun w => c327 z67 w z97))) z136 z25 (fun w => c808 w y84 z67) z122
  have c1086 : v.x 24 7 → ¬ (¬ v.t 7 ∧ ¬ v.l 7) → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ v.x 23 4 → v.l 10 → ¬ (v.x 11 7 ∧ v.l 7) → ¬ (v.x 4 25 ∧ ¬ v.l 25) → ¬ (v.x 1 7 ∧ v.l 7) → ¬ (v.x 7 19 ∧ v.l 7) → ¬ (¬ v.t 22 ∧ ¬ v.l 22) → ¬ v.x 8 4 → ¬ (v.x 26 7 ∧ v.l 7) → ¬ (v.x 7 10 ∧ (v.l 7 ↔ v.l 10)) → ¬ (v.x 7 16 ∧ v.l 7) → ¬ v.g 7 → ¬ (v.x 7 19 ∧ ¬ v.l 7) → ¬ (v.x 7 16 ∧ ¬ v.l 7) → ¬ (¬ v.t 22 ∧ v.l 22) → ¬ (v.x 7 10 ∧ ¬ v.l 7) → ¬ (v.x 1 7 ∧ ¬ v.l 7) → ¬ (v.x 26 7 ∧ ¬ v.l 7) → ¬ (v.x 11 7 ∧ ¬ v.l 7) → ¬ v.g 9 → v.g 10 → False := fun y26 z106 z144 z25 y70 z130 z145 z131 z147 z108 z6 z139 z146 z134 z97 z158 z116 z126 z115 z113 z122 z112 z99 y100 =>
    let z4 : ¬ v.x 5 7 := (fun w => c24 w y26)
    let z7 : ¬ v.x 9 7 := (fun w => c41 w y26)
    let z69 : ¬ v.l 9 := (fun w => c364 y100 w (fun w => c147 w z7) y70)
    let z23 : ¬ v.x 20 7 := (fun w => c106 w y26)
    let y67 : v.l 7 := obtainBit (fun w => c1085 w (fun w => c499 w z4) z25 z6 z158 z97 z116 z126 z115 z113 z122 z112 (fun w => c804 w z7) (fun w => c813 w (obtainBit (fun w => c186 y26 w))) (fun w => c812 w z69) (fun w => c517 w z23) (obtainBit (fun w => c361 z69 w z99)))
    c552 z106 (fun w => c527 w y70) z108 (fun w => c529 w (obtainBit (fun w => c382 y70 w y100))) (fun w => c531 w y70) (fun w => c461 w z4) z6 (fun w => c465 w z7) z130 (fun w => c533 w y70) z131 z144 z145 z146 z134 z147 (fun w => c544 w y70) (fun w => c546 w y70 (fun w => c333 y67 w z97)) (fun w => c549 w y70) (fun w => c482 w z23) z25 (fun w => c487 w y67) z139 (fun w => c551 w y70)
  have c1087 : v.l 7 → ¬ (¬ v.t 25 ∧ ¬ v.l 25) → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ v.x 23 4 → ¬ v.g 7 → ¬ (v.x 11 7 ∧ v.l 7) → ¬ (v.x 4 25 ∧ ¬ v.l 25) → v.l 10 → ¬ (v.x 7 16 ∧ v.l 7) → ¬ (v.x 1 7 ∧ v.l 7) → ¬ (v.x 20 7 ∧ v.l 7) → ¬ (v.x 7 19 ∧ v.l 7) → ¬ (¬ v.t 22 ∧ ¬ v.l 22) → ¬ v.x 8 4 → ¬ (v.x 26 7 ∧ v.l 7) → ¬ (v.x 5 7 ∧ v.l 7) → ¬ (v.x 7 10 ∧ (v.l 7 ↔ v.l 10)) → False := fun y67 z141 z144 z25 z97 z130 z145 y70 z134 z131 z119 z147 z108 z6 z139 z109 z146 =>
    c552 (fun w => c456 w y67) (fun w => c527 w y70) z108 z141 (fun w => c531 w y70) z109 z6 (fun w => c466 w y67) z130 (fun w => c533 w y70) z131 z144 z145 z146 z134 z147 (fun w => c544 w y70) (fun w => c546 w y70 (fun w => c333 y67 w z97)) (fun w => c549 w y70) z119 z25 (fun w => c487 w y67) z139 (fun w => c551 w y70)
  have c1088 : v.t 7 → ¬ v.x 23 4 → ¬ (v.x 11 7 ∧ ¬ v.l 7) → ¬ v.x 8 4 → ¬ (v.x 7 19 ∧ ¬ v.l 7) → ¬ (v.x 26 7 ∧ ¬ v.l 7) → ¬ v.g 7 → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 11 7 ∧ v.l 7) → ¬ (v.x 4 25 ∧ ¬ v.l 25) → v.l 10 → ¬ (v.x 7 19 ∧ v.l 7) → ¬ (v.x 26 7 ∧ v.l 7) → ¬ v.g 9 → ¬ v.t 25 → ¬ v.t 11 → ¬ v.g 1 → ¬ v.g 2 → ¬ v.g 11 → ¬ v.g 8 → False := fun y37 z25 z112 z6 z158 z122 z97 z144 z130 z145 y70 z147 z139 z99 z55 z41 z91 z92 z101 z98 =>
    let y52 : v.t 22 := obtainBit (fun w => c322 y37 w z97 z98)
    let y19 : v.x 10 22 := obtainBit (fun w => c181 y52 w)
    let y40 : v.t 10 := obtainBit (fun w => c154 y19 w)
    let z16 : ¬ v.x 7 16 := (fun w => c843 w z55 y40 z41 z99)
    let z11 : ¬ v.x 1 7 := (fun w => c116 w (fun w => c220 w (fun w => c169 w z16) z91 z92))
    let z131 : ¬ (v.x 1 7 ∧ v.l 7) := (fun w => c507 w z11)
    let z108 : ¬ (¬ v.t 22 ∧ ¬ v.l 22) := (fun w => c459 w y52)
    let z15 : ¬ v.x 7 10 := (fun w => c84 w y19)
    let z146 : ¬ (v.x 7 10 ∧ (v.l 7 ↔ v.l 10)) := (fun w => c538 w z15)
    let z134 : ¬ (v.x 7 16 ∧ v.l 7) := (fun w => c513 w z16)
    let z116 : ¬ (v.x 7 16 ∧ ¬ v.l 7) := (fun w => c475 w z16)
    let z126 : ¬ (¬ v.t 22 ∧ v.l 22) := (fun w => c497 w y52)
    let z115 : ¬ (v.x 7 10 ∧ ¬ v.l 7) := (fun w => c473 w z15)
    let z113 : ¬ (v.x 1 7 ∧ ¬ v.l 7) := (fun w => c469 w z11)
    let y100 : v.g 10 := obtainBit (fun w => c373 y40 z55 w z101)
    let z26 : ¬ v.x 24 7 := (fun w => c1086 w (fun w => c455 w y37) z144 z25 y70 z130 z145 z131 z147 z108 z6 z139 z146 z134 z97 z158 z116 z126 z115 z113 z122 z112 z99 y100)
    let z54 : ¬ v.t 24 := (fun w => c185 w z26)
    let y39 : v.t 9 := obtainBit (fun w => c352 w z54 z99 y100)
    let y69 : v.l 9 := obtainBit (fun w => c362 y100 w y39 y70)
    let z4 : ¬ v.x 5 7 := (fun w => c852 w z41 z55 y40 z54 z99)
    let z23 : ¬ v.x 20 7 := (fun w => c40 (obtainBit (fun w => c147 y39 w)) w)
    let z67 : ¬ v.l 7 := (fun w => c1087 w (fun w => c529 w (obtainBit (fun w => c382 y70 w y100))) z144 z25 z97 z130 z145 y70 z134 z131 (fun w => c482 w z23) z147 z108 z6 z139 (fun w => c461 w z4) z146)
    c815 (fun w => c493 w y37) (fun w => c811 w y39) z126 (fun w => c814 w (fun w => c367 y69 w z99)) (fun w => c499 w z4) z6 (fun w => c805 w y69 z67) z112 z113 z115 z116 z158 (fun w => c481 w (obtainBit (fun w => c327 z67 w z97))) (fun w => c517 w z23) z25 (fun w => c807 w z26) z122
  have c1089 : ¬ v.g 4 → ¬ v.l 4 → ¬ v.x 2 13 → ¬ v.x 11 7 → ¬ v.x 10 13 → ¬ v.x 17 13 → ¬ v.x 26 7 → ¬ v.g 7 → v.l 10 → ¬ v.x 1 25 → False := fun z94 z64 z2 z8 z18 z21 z27 z97 y70 z12 =>
    let z92 : ¬ v.g 2 := (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w)
    let z34 : ¬ v.t 4 := (fun w => c1084 w z94 z27 (fun w => c492 w z64) z8 (fun w => c472 w z64) z97 (obtainBit (fun w => c276 z64 w z94)) (fun w => c567 w z18) y70 z12 z92)
    let z14 : ¬ v.x 4 25 := (fun w => c128 w z34)
    let z55 : ¬ v.t 25 := (fun w => c187 w z12 z14)
    let z25 : ¬ v.x 23 4 := (fun w => c129 w z34)
    let z6 : ¬ v.x 8 4 := (fun w => c127 w z34)
    let z17 : ¬ v.x 7 19 := (fun w => c914 w z94 z34)
    let z38 : ¬ v.t 8 := (fun w => c145 w z6)
    let z53 : ¬ v.t 23 := (fun w => c183 w z25)
    let z98 : ¬ v.g 8 := (fun w => c334 z38 z53 w)
    let z99 : ¬ v.g 9 := (fun w => c335 z38 z53 z98 w)
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z101 : ¬ v.g 11 := (fun w => c385 z41 (fun w => c190 w z27) w)
    let z91 : ¬ v.g 1 := (fun w => c1082 w z94 z101 z12 z97)
    let z37 : ¬ v.t 7 := (fun w => c1088 w z25 (fun w => c467 w z8) z6 (fun w => c565 w z17) (fun w => c488 w z27) z97 (fun w => c534 w z12) (fun w => c505 w z8) (fun w => c536 w z14) y70 (fun w => c541 w z17) (fun w => c523 w z27) z99 z55 z41 z91 z92 z101 z98)
    let z7 : ¬ v.x 9 7 := (fun w => c136 w z37)
    let z26 : ¬ v.x 24 7 := (fun w => c143 w z37)
    let z40 : ¬ v.t 10 := (fun w => c373 w z55 (fun w => c352 (fun w => c147 w z7) (fun w => c185 w z26) z99 w) z101)
    let z16 : ¬ v.x 7 16 := (fun w => c140 w z37)
    let z31 : ¬ v.t 1 := (fun w => c220 w (fun w => c169 w z16) z91 z92)
    c0 (fun w => c150 w z40) z2 (fun w => c113 w z31) (fun w => c135 w z37) (fun w => c114 w z31) z6 z7 z8 (fun w => c151 w z40) (fun w => c115 w z31) (fun w => c138 w z37) z12 (fun w => c118 w z31) z14 (fun w => c139 w z37) z16 z17 z18 (fun w => c154 w z40) (fun w => c155 w z40) z21 (fun w => c119 w z31) (fun w => c142 w z37) (fun w => c120 w z31) z25 z26 z27 (fun w => c156 w z40) (fun w => c121 w z31)
  have c1091 : ¬ v.x 29 1 → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ v.g 13 → ¬ v.x 2 13 → ¬ (v.x 18 1 ∧ v.l 1) → ¬ v.x 17 13 → ¬ (v.x 4 25 ∧ v.l 4) → ¬ (v.x 3 1 ∧ v.l 1) → ¬ (¬ v.t 4 ∧ v.l 4) → ¬ (v.x 7 19 ∧ v.l 19) → ¬ (¬ v.t 19 ∧ v.l 19) → ¬ v.t 13 → ¬ (v.x 21 1 ∧ ¬ v.l 1) → ¬ (¬ v.t 1 ∧ v.l 1) → ¬ (v.x 23 4 ∧ v.l 4) → ¬ (v.x 8 4 ∧ v.l 4) → ¬ (v.x 14 1 ∧ ¬ v.l 1) → ¬ (¬ v.t 16 ∧ v.l 16) → ¬ (v.x 6 1 ∧ ¬ v.l 1) → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (v.x 1 25 ∧ ¬ v.l 1) → ¬ v.t 14 → False := fun z29 z200 z103 z2 z212 z21 z114 z206 z123 z169 z125 z43 z202 z204 z120 z110 z208 z205 z195 z197 z229 z44 =>
    c195 (obtainBit (fun w => c686 (obtainBit (fun w => c771 z204 z123 z205 z125 z2 z206 z195 z110 z208 z197 z229 w z114 z200 z169 z21 z212 z202 z120 (fun w => c694 w z29))) w)) (fun w => c422 z43 w z103 (fun w => c436 z44 (fun w => c196 w z29) w))
  have c1092 : v.x 29 1 → v.g 4 → False := fun y29 y94 =>
    let z33 : ¬ v.t 3 := (fun w => c124 w (fun w => c16 w y29))
    let z48 : ¬ v.t 18 := (fun w => c173 w (fun w => c105 w y29))
    c250 z33 z48 (fun w => c249 z33 z48 w) y94
  have c1093 : ¬ v.g 1 → ¬ (v.x 4 25 ∧ v.l 4) → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ v.g 13 → ¬ (¬ v.t 4 ∧ v.l 4) → ¬ (v.x 7 19 ∧ v.l 19) → ¬ (¬ v.t 19 ∧ v.l 19) → ¬ v.t 13 → ¬ (v.x 21 1 ∧ ¬ v.l 1) → ¬ (v.x 23 4 ∧ v.l 4) → ¬ (v.x 8 4 ∧ v.l 4) → ¬ (v.x 14 1 ∧ ¬ v.l 1) → ¬ v.x 29 1 → ¬ (v.x 6 1 ∧ ¬ v.l 1) → ¬ (v.x 1 25 ∧ ¬ v.l 1) → ¬ v.t 14 → v.t 1 → ¬ v.l 1 → False := fun z91 z114 z2 z21 z103 z123 z169 z125 z43 z202 z120 z110 z208 z29 z195 z229 z44 y31 z61 =>
    let y46 : v.t 16 := obtainBit (fun w => c220 y31 w z91 (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w))
    c64 (obtainBit (fun w => c658 (obtainBit (fun w => c1091 z29 (fun w => c666 w (obtainBit (fun w => c225 z61 w z91))) z103 z2 (fun w => c691 w z61) z21 z114 (fun w => c679 w z61) z123 z169 z125 z43 z202 (fun w => c674 w y31) z120 z110 z208 (fun w => c676 w y46) z195 w z229 z44)) w)) (obtainBit (fun w => c169 y46 w))
  have c1094 : ¬ v.l 4 → ¬ v.l 1 → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ v.t 13 → ¬ v.g 13 → ¬ v.x 11 7 → ¬ v.g 7 → v.l 10 → ¬ v.x 1 25 → False := fun z64 z61 z2 z21 z43 z103 z8 z97 y70 z12 =>
    let z123 : ¬ (¬ v.t 4 ∧ v.l 4) := (fun w => c492 w z64)
    let z114 : ¬ (v.x 4 25 ∧ v.l 4) := (fun w => c472 w z64)
    let y94 : v.g 4 := obtainBit (fun w => c1089 w z64 z2 z8 (fun w => c163 w z43) z21 (fun w => c1076 w z97 (fun w => c820 w z8) y70 z12 z2 z43 z103 z21) z97 y70 z12)
    let z79 : ¬ v.l 19 := (fun w => c278 z64 w y94)
    let z169 : ¬ (v.x 7 19 ∧ v.l 19) := (fun w => c592 w z79)
    let z125 : ¬ (¬ v.t 19 ∧ v.l 19) := (fun w => c496 w z79)
    let z202 : ¬ (v.x 21 1 ∧ ¬ v.l 1) := (fun w => c669 w (fun w => c898 w y94))
    let z120 : ¬ (v.x 23 4 ∧ v.l 4) := (fun w => c485 w z64)
    let z110 : ¬ (v.x 8 4 ∧ v.l 4) := (fun w => c464 w z64)
    let z10 : ¬ v.x 14 1 := (fun w => c1035 w y94)
    let z208 : ¬ (v.x 14 1 ∧ ¬ v.l 1) := (fun w => c682 w z10)
    let z29 : ¬ v.x 29 1 := (fun w => c1092 w y94)
    let z195 : ¬ (v.x 6 1 ∧ ¬ v.l 1) := (fun w => c654 w (fun w => c902 w y94))
    let z229 : ¬ (v.x 1 25 ∧ ¬ v.l 1) := (fun w => c733 w z12)
    let z44 : ¬ v.t 14 := (fun w => c165 w z10)
    let y31 : v.t 1 := obtainBit (fun w => c1065 w y94)
    let y91 : v.g 1 := obtainBit (fun w => c1093 w z114 z2 z21 z103 z123 z169 z125 z43 z202 z120 z110 z208 z29 z195 z229 z44 y31 z61)
    let z32 : ¬ v.t 2 := (fun w => c122 w z2)
    let z47 : ¬ v.t 17 := (fun w => c171 w z21)
    let z92 : ¬ v.g 2 := (fun w => c232 z32 z47 w)
    let y11 : v.x 1 7 := obtainBit (fun w => c658 (obtainBit (fun w => c771 (fun w => c675 w z61) z123 (fun w => c677 w (fun w => c227 z61 w y91)) z125 z2 (fun w => c679 w z61) z195 z110 z208 w z229 (fun w => c686 w (fun w => c195 w (fun w => c422 z43 w z103 (fun w => c436 z44 (fun w => c196 w z29) w)))) z114 (fun w => c665 w (fun w => c170 w (fun w => c223 y31 w y91 z92))) z169 z21 (fun w => c691 w z61) z202 z120 (fun w => c694 w z29))) w)
    c250 (fun w => c124 w (fun w => c11 w y11)) (fun w => c173 w (fun w => c66 y11 w)) (fun w => c233 z32 z47 z92 w) y94
  have c1095 : v.x 1 7 → v.g 4 → False := fun y11 y94 =>
    let z33 : ¬ v.t 3 := (fun w => c124 w (fun w => c11 w y11))
    let z48 : ¬ v.t 18 := (fun w => c173 w (fun w => c66 y11 w))
    c250 z33 z48 (fun w => c249 z33 z48 w) y94
  have c1096 : ¬ v.x 18 1 → ¬ (¬ v.t 16 ∧ v.l 16) → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ (v.x 29 1 ∧ ¬ v.l 1) → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ (v.x 1 28 ∧ ¬ v.l 1) → ¬ (v.x 1 25 ∧ ¬ v.l 1) → ¬ v.l 1 → v.g 4 → v.l 4 → False := fun z22 z205 z2 z21 z214 z200 z210 z229 z61 y94 y64 =>
    let z32 : ¬ v.t 2 := (fun w => c122 w z2)
    let z47 : ¬ v.t 17 := (fun w => c171 w z21)
    let z93 : ¬ v.g 3 := (fun w => c233 z32 z47 (fun w => c232 z32 z47 w) w)
    let y33 : v.t 3 := obtainBit (fun w => c250 w (fun w => c173 w z22) z93 y94)
    let y63 : v.l 3 := obtainBit (fun w => c260 y94 w y33 y64)
    c757 (fun w => c675 w z61) (fun w => c753 w y33) z205 (fun w => c756 w (fun w => c265 y63 w z93)) z2 (fun w => c747 w y63 z61) (fun w => c654 w (fun w => c902 w y94)) (fun w => c682 w (fun w => c1035 w y94)) (fun w => c658 w (fun w => c1095 w y94)) z229 z210 z200 z21 (fun w => c749 w z22) (fun w => c669 w (fun w => c898 w y94)) z214
  have c1097 : v.g 1 → v.t 1 → v.l 4 → ¬ v.x 2 13 → ¬ (v.x 29 1 ∧ ¬ v.l 1) → ¬ v.l 1 → ¬ v.t 13 → ¬ v.g 13 → ¬ v.t 29 → ¬ v.x 17 13 → ¬ v.g 11 → ¬ v.x 1 25 → ¬ v.g 7 → False := fun y91 y31 y64 z2 z214 z61 z43 z103 z59 z21 z101 z12 z97 =>
    let z76 : ¬ v.l 16 := (fun w => c227 z61 w y91)
    let z200 : ¬ (v.x 7 16 ∧ ¬ v.l 16) := (fun w => c665 w (fun w => c170 w (fun w => c223 y31 w y91 (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w))))
    let y94 : v.g 4 := obtainBit (fun w => c1082 y91 w z101 z12 z97)
    let z210 : ¬ (v.x 1 28 ∧ ¬ v.l 1) := (fun w => c686 w (fun w => c195 w (fun w => c422 z43 w z103 (fun w => c436 (fun w => c165 w (fun w => c1035 w y94)) z59 w))))
    let z229 : ¬ (v.x 1 25 ∧ ¬ v.l 1) := (fun w => c733 w z12)
    let y22 : v.x 18 1 := obtainBit (fun w => c1096 w (fun w => c677 w z76) z2 z21 z214 z200 z210 z229 z61 y94 y64)
    let z3 : ¬ v.x 3 1 := (fun w => c14 w y22)
    c1073 y64 (fun w => c124 w z3) z21 (fun w => c652 w z3) z2 (fun w => c582 w (obtainBit (fun w => c280 y64 w y94))) z229 (fun w => c664 w z61) (fun w => c671 w (fun w => c197 w z59)) (fun w => c685 w z61) (fun w => c689 w z76) (fun w => c739 w z12) y94 y91 (fun w => c658 w (fun w => c1095 w y94)) (fun w => c746 w z3) z214 z200 z210 (fun w => c755 w (obtainBit (fun w => c174 y22 w)))
  have c1098 : v.g 4 → ¬ (¬ v.t 16 ∧ v.l 16) → ¬ v.l 1 → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (v.x 29 1 ∧ ¬ v.l 1) → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ (v.x 1 25 ∧ ¬ v.l 1) → v.l 4 → ¬ v.t 13 → ¬ v.g 13 → ¬ v.t 29 → False := fun y94 z205 z61 z2 z21 z197 z214 z200 z229 y64 z43 z103 z59 =>
    let z10 : ¬ v.x 14 1 := (fun w => c1035 w y94)
    let z210 : ¬ (v.x 1 28 ∧ ¬ v.l 1) := (fun w => c686 w (fun w => c195 w (fun w => c422 z43 w z103 (fun w => c436 (fun w => c165 w z10) z59 w))))
    let y22 : v.x 18 1 := obtainBit (fun w => c1096 w z205 z2 z21 z214 z200 z210 z229 z61 y94 y64)
    let z3 : ¬ v.x 3 1 := (fun w => c14 w y22)
    let z63 : ¬ v.l 3 := (fun w => c262 y94 w (fun w => c124 w z3) y64)
    let z32 : ¬ v.t 2 := (fun w => c122 w z2)
    let z47 : ¬ v.t 17 := (fun w => c171 w z21)
    c750 (obtainBit (fun w => c757 (fun w => c675 w z61) (fun w => c754 w z63) z205 (fun w => c755 w (obtainBit (fun w => c174 y22 w))) z2 (fun w => c746 w z3) (fun w => c654 w (fun w => c902 w y94)) (fun w => c682 w z10) z197 z229 z210 z200 z21 w (fun w => c669 w (fun w => c898 w y94)) z214)) (obtainBit (fun w => c259 z63 w (fun w => c233 z32 z47 (fun w => c232 z32 z47 w) w))) z61
  have c1099 : v.t 1 → ¬ (v.x 29 1 ∧ ¬ v.l 1) → ¬ v.x 1 25 → ¬ v.g 7 → ¬ v.l 1 → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ v.t 11 → v.l 4 → ¬ v.t 13 → ¬ v.g 13 → ¬ v.t 29 → ¬ v.g 11 → False := fun y31 z214 z12 z97 z61 z2 z21 z41 y64 z43 z103 z59 z101 =>
    let z91 : ¬ v.g 1 := (fun w => c1097 w y31 y64 z2 z214 z61 z43 z103 z59 z21 z101 z12 z97)
    let y46 : v.t 16 := obtainBit (fun w => c220 y31 w z91 (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w))
    let y16 : v.x 7 16 := obtainBit (fun w => c169 y46 w)
    let z94 : ¬ v.g 4 := (fun w => c1098 w (fun w => c676 w y46) z61 z2 z21 (fun w => c658 w (fun w => c64 w y16)) z214 (fun w => c666 w (obtainBit (fun w => c225 z61 w z91))) (fun w => c733 w z12) y64 z43 z103 z59)
    let z39 : ¬ v.t 9 := (fun w => c147 w (fun w => c38 w y16))
    let z54 : ¬ v.t 24 := (fun w => c185 w (fun w => c92 y16 w))
    c154 (obtainBit (fun w => c181 (obtainBit (fun w => c1004 y16 w z97 z94)) w)) (fun w => c373 w (fun w => c187 w z12 (fun w => c128 w (fun w => c271 w (fun w => c175 w (fun w => c90 y16 w)) z94 (fun w => c283 (fun w => c130 w (fun w => c21 w y16)) (fun w => c177 w (fun w => c91 y16 w)) w)))) (fun w => c352 z39 z54 (fun w => c351 z39 z54 w) w) z101)
  have c1100 : ¬ v.t 4 → v.t 7 → ¬ (v.x 11 7 ∧ ¬ v.l 7) → ¬ (v.x 26 7 ∧ ¬ v.l 7) → ¬ v.g 7 → ¬ (v.x 11 7 ∧ v.l 7) → v.l 10 → ¬ (v.x 26 7 ∧ v.l 7) → ¬ v.g 9 → ¬ v.t 11 → ¬ v.g 2 → ¬ v.g 11 → ¬ v.g 8 → ¬ v.x 1 25 → ¬ v.g 4 → False := fun z34 y37 z112 z122 z97 z130 y70 z139 z99 z41 z92 z101 z98 z12 z94 =>
    let z17 : ¬ v.x 7 19 := (fun w => c914 w z94 z34)
    let z14 : ¬ v.x 4 25 := (fun w => c128 w z34)
    c1088 y37 (fun w => c129 w z34) z112 (fun w => c127 w z34) (fun w => c565 w z17) z122 z97 (fun w => c534 w z12) z130 (fun w => c536 w z14) y70 (fun w => c541 w z17) z139 z99 (fun w => c187 w z12 z14) z41 (fun w => c1082 w z94 z101 z12 z97) z92 z101 z98
  have c1101 : v.t 22 → ¬ v.x 7 16 → ¬ v.x 26 7 → ¬ v.x 11 7 → ¬ v.x 1 7 → ¬ (v.x 10 13 ∧ v.l 10) → ¬ v.x 6 1 → ¬ v.x 21 1 → v.l 4 → v.l 10 → ¬ v.x 1 25 → ¬ v.g 4 → ¬ v.g 7 → ¬ v.g 2 → False := fun y52 z16 z27 z8 z11 z159 z5 z24 y64 y70 z12 z94 z97 z92 =>
    let y19 : v.x 10 22 := obtainBit (fun w => c181 y52 w)
    let y40 : v.t 10 := obtainBit (fun w => c154 y19 w)
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z101 : ¬ v.g 11 := (fun w => c385 z41 (fun w => c190 w z27) w)
    let y37 : v.t 7 := obtainBit (fun w => c1081 w y40 z101 z12 z94)
    let y34 : v.t 4 := obtainBit (fun w => c1100 w y37 (fun w => c467 w z8) (fun w => c488 w z27) z97 (fun w => c505 w z8) y70 (fun w => c523 w z27) (fun w => c866 y40 w) z41 z92 z101 (fun w => c324 y37 y52 z97 w) z12 z94)
    let z79 : ¬ v.l 19 := (fun w => c282 y64 w z94)
    let y55 : v.t 25 := obtainBit (fun w => c990 y40 w z101 y34 z94)
    let y14 : v.x 4 25 := obtainBit (fun w => c187 y55 z12 w)
    c606 (fun w => c491 w y34) (fun w => c553 w y40) (fun w => c496 w z79) (fun w => c555 w y55) (fun w => c557 w (fun w => c4 w y19)) z5 (fun w => c463 w (fun w => c33 w y14)) z8 (fun w => c559 w (fun w => c52 w y19)) z11 (fun w => c561 w z12) (fun w => c595 w y64 (fun w => c384 y70 w (fun w => c376 y40 y55 w z101))) (fun w => c603 w y70) z16 (fun w => c592 w z79) z159 (fun w => c605 w y70) (fun w => c569 w (fun w => c101 y19 w)) z24 (fun w => c484 w (fun w => c80 y14 w)) z27 (fun w => c571 w (fun w => c102 y19 w))
  have c1102 : v.x 4 25 → ¬ v.t 22 → ¬ v.g 7 → ¬ v.g 4 → False := fun y14 z52 z97 z94 =>
    c322 (obtainBit (fun w => c849 w z94 (obtainBit (fun w => c128 y14 w)))) z52 z97 (fun w => c334 (fun w => c145 w (fun w => c33 w y14)) (fun w => c183 w (fun w => c80 y14 w)) w)
  have c1103 : v.t 7 → ¬ v.g 4 → ¬ v.x 26 7 → ¬ (v.x 4 25 ∧ ¬ v.l 4) → ¬ v.x 7 16 → ¬ v.x 11 7 → ¬ v.x 1 7 → ¬ v.x 6 1 → ¬ v.x 21 1 → ¬ (¬ v.t 4 ∧ ¬ v.l 4) → ¬ v.t 25 → ¬ v.t 22 → ¬ v.g 7 → False := fun y37 z94 z27 z132 z16 z8 z11 z5 z24 z105 z55 z52 z97 =>
    let y34 : v.t 4 := obtainBit (fun w => c1005 w (obtainBit (fun w => c322 y37 z52 z97 w)))
    let y26 : v.x 24 7 := obtainBit (fun w => c881 (fun w => c152 w (fun w => c990 w z55 (fun w => c385 (fun w => c157 w z8) (fun w => c190 w z27) w) y34 z94)) z16 w z105 z11 z24 (fun w => c471 w (fun w => c189 w z55)) z8 z5 (fun w => c991 w y34 z94) z27 (fun w => c182 w z52) z94 z132 (fun w => c491 w y34) y37)
    c271 y34 (fun w => c175 w (fun w => c95 w y26)) z94 (fun w => c994 y26 w)
  have c1104 : ¬ v.x 29 1 → ¬ v.l 1 → ¬ v.x 2 13 → ¬ v.x 11 7 → ¬ v.x 17 13 → ¬ v.g 7 → v.l 10 → ¬ v.x 1 25 → ¬ v.t 13 → ¬ v.g 13 → False := fun z29 z61 z2 z8 z21 z97 y70 z12 z43 z103 =>
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let y64 : v.l 4 := obtainBit (fun w => c1094 w z61 z2 z21 z43 z103 z8 z97 y70 z12)
    let z27 : ¬ v.x 26 7 := (fun w => c1076 w z97 (fun w => c820 w z8) y70 z12 z2 z43 z103 z21)
    let z101 : ¬ v.g 11 := (fun w => c385 z41 (fun w => c190 w z27) w)
    let z31 : ¬ v.t 1 := (fun w => c1099 w (fun w => c694 w z29) z12 z97 z61 z2 z21 z41 y64 z43 z103 (fun w => c196 w z29) z101)
    let z3 : ¬ v.x 3 1 := (fun w => c113 w z31)
    let z22 : ¬ v.x 18 1 := (fun w => c119 w z31)
    let z32 : ¬ v.t 2 := (fun w => c122 w z2)
    let z47 : ¬ v.t 17 := (fun w => c171 w z21)
    let z92 : ¬ v.g 2 := (fun w => c232 z32 z47 w)
    let z94 : ¬ v.g 4 := (fun w => c250 (fun w => c124 w z3) (fun w => c173 w z22) (fun w => c233 z32 z47 z92 w) w)
    let z16 : ¬ v.x 7 16 := (fun w => c170 w (fun w => c218 z31 w (fun w => c1082 w z94 z101 z12 z97) z92))
    let z11 : ¬ v.x 1 7 := (fun w => c116 w z31)
    let z18 : ¬ v.x 10 13 := (fun w => c163 w z43)
    let z5 : ¬ v.x 6 1 := (fun w => c114 w z31)
    let z24 : ¬ v.x 21 1 := (fun w => c120 w z31)
    let z52 : ¬ v.t 22 := (fun w => c1101 w z16 z27 z8 z11 (fun w => c567 w z18) z5 z24 y64 y70 z12 z94 z97 z92)
    let z14 : ¬ v.x 4 25 := (fun w => c1102 w z52 z97 z94)
    let z55 : ¬ v.t 25 := (fun w => c187 w z12 z14)
    let z37 : ¬ v.t 7 := (fun w => c1103 w z94 z27 (fun w => c510 w y64) z16 z8 z11 z5 z24 (fun w => c454 w y64) z55 z52 z97)
    let z7 : ¬ v.x 9 7 := (fun w => c136 w z37)
    let z39 : ¬ v.t 9 := (fun w => c147 w z7)
    let z26 : ¬ v.x 24 7 := (fun w => c143 w z37)
    let z54 : ¬ v.t 24 := (fun w => c185 w z26)
    let z40 : ¬ v.t 10 := (fun w => c373 w z55 (fun w => c352 z39 z54 (fun w => c351 z39 z54 w) w) z101)
    let z34 : ¬ v.t 4 := (fun w => c849 z37 z94 w)
    c0 (fun w => c150 w z40) z2 z3 (fun w => c135 w z37) z5 (fun w => c127 w z34) z7 z8 (fun w => c151 w z40) (fun w => c115 w z31) z11 z12 (fun w => c118 w z31) z14 (fun w => c139 w z37) z16 (fun w => c141 w z37) z18 (fun w => c182 w z52) (fun w => c155 w z40) z21 z22 (fun w => c142 w z37) z24 (fun w => c129 w z34) z26 z27 (fun w => c156 w z40) z29
  have c1105 : v.x 29 1 → ¬ (v.x 26 7 ∧ ¬ v.l 7) → ¬ (v.x 11 7 ∧ ¬ v.l 7) → ¬ v.g 11 → ¬ (v.x 11 7 ∧ v.l 7) → v.l 10 → ¬ (v.x 26 7 ∧ v.l 7) → ¬ v.t 11 → ¬ v.g 2 → False := fun y29 z122 z112 z101 z130 y70 z139 z41 z92 =>
    let z33 : ¬ v.t 3 := (fun w => c124 w (fun w => c16 w y29))
    let z48 : ¬ v.t 18 := (fun w => c173 w (fun w => c105 w y29))
    let z94 : ¬ v.g 4 := (fun w => c250 z33 z48 (fun w => c249 z33 z48 w) w)
    let z12 : ¬ v.x 1 25 := (fun w => c76 w y29)
    let z36 : ¬ v.t 6 := (fun w => c132 w (fun w => c32 w y29))
    let z51 : ¬ v.t 21 := (fun w => c179 w (fun w => c108 w y29))
    let z97 : ¬ v.g 7 := (fun w => c301 z36 z51 (fun w => c300 z36 z51 w) w)
    let z91 : ¬ v.g 1 := (fun w => c1082 w z94 z101 z12 z97)
    let y16 : v.x 7 16 := obtainBit (fun w => c169 (obtainBit (fun w => c220 (obtainBit (fun w => c121 y29 w)) w z91 z92)) w)
    let z34 : ¬ v.t 4 := (fun w => c883 y16 z94 w)
    let z25 : ¬ v.x 23 4 := (fun w => c129 w z34)
    let z6 : ¬ v.x 8 4 := (fun w => c127 w z34)
    let z17 : ¬ v.x 7 19 := (fun w => c914 w z94 z34)
    let z14 : ¬ v.x 4 25 := (fun w => c128 w z34)
    let z98 : ¬ v.g 8 := (fun w => c1005 z34 w)
    c1088 (obtainBit (fun w => c140 y16 w)) z25 z112 z6 (fun w => c565 w z17) z122 z97 (fun w => c534 w z12) z130 (fun w => c536 w z14) y70 (fun w => c541 w z17) z139 (fun w => c335 (fun w => c145 w z6) (fun w => c183 w z25) z98 w) (fun w => c187 w z12 z14) z41 z91 z92 z101 z98
  have c1106 : ¬ v.t 4 → ¬ v.g 4 → ¬ v.x 2 13 → ¬ v.x 11 7 → ¬ v.x 10 13 → ¬ v.x 17 13 → ¬ v.x 26 7 → ¬ v.x 1 25 → ¬ v.g 7 → v.l 10 → False := fun z34 z94 z2 z8 z18 z21 z27 z12 z97 y70 =>
    let z14 : ¬ v.x 4 25 := (fun w => c128 w z34)
    let z112 : ¬ (v.x 11 7 ∧ ¬ v.l 7) := (fun w => c467 w z8)
    let z122 : ¬ (v.x 26 7 ∧ ¬ v.l 7) := (fun w => c488 w z27)
    let z130 : ¬ (v.x 11 7 ∧ v.l 7) := (fun w => c505 w z8)
    let z139 : ¬ (v.x 26 7 ∧ v.l 7) := (fun w => c523 w z27)
    let z6 : ¬ v.x 8 4 := (fun w => c127 w z34)
    let z38 : ¬ v.t 8 := (fun w => c145 w z6)
    let z25 : ¬ v.x 23 4 := (fun w => c129 w z34)
    let z53 : ¬ v.t 23 := (fun w => c183 w z25)
    let z98 : ¬ v.g 8 := (fun w => c334 z38 z53 w)
    let z99 : ¬ v.g 9 := (fun w => c335 z38 z53 z98 w)
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z92 : ¬ v.g 2 := (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w)
    let z101 : ¬ v.g 11 := (fun w => c385 z41 (fun w => c190 w z27) w)
    let z37 : ¬ v.t 7 := (fun w => c1100 z34 w z112 z122 z97 z130 y70 z139 z99 z41 z92 z101 z98 z12 z94)
    let z7 : ¬ v.x 9 7 := (fun w => c136 w z37)
    let z26 : ¬ v.x 24 7 := (fun w => c143 w z37)
    let z40 : ¬ v.t 10 := (fun w => c373 w (fun w => c187 w z12 z14) (fun w => c352 (fun w => c147 w z7) (fun w => c185 w z26) z99 w) z101)
    let z16 : ¬ v.x 7 16 := (fun w => c140 w z37)
    let z31 : ¬ v.t 1 := (fun w => c220 w (fun w => c169 w z16) (fun w => c1082 w z94 z101 z12 z97) z92)
    c0 (fun w => c150 w z40) z2 (fun w => c113 w z31) (fun w => c135 w z37) (fun w => c114 w z31) z6 z7 z8 (fun w => c151 w z40) (fun w => c115 w z31) (fun w => c138 w z37) z12 (fun w => c118 w z31) z14 (fun w => c139 w z37) z16 (fun w => c914 w z94 z34) z18 (fun w => c154 w z40) (fun w => c155 w z40) z21 (fun w => c119 w z31) (fun w => c142 w z37) (fun w => c120 w z31) z25 z26 z27 (fun w => c156 w z40) (fun w => c1105 w z122 z112 z101 z130 y70 z139 z41 z92)
  have c1107 : ¬ v.g 4 → ¬ v.x 26 7 → ¬ v.x 1 25 → ¬ v.x 11 7 → ¬ v.g 7 → v.l 10 → ¬ v.x 2 13 → ¬ v.x 10 13 → ¬ v.x 17 13 → False := fun z94 z27 z12 z8 z97 y70 z2 z18 z21 =>
    let y34 : v.t 4 := obtainBit (fun w => c1106 w z94 z2 z8 z18 z21 z27 z12 z97 y70)
    let y64 : v.l 4 := obtainBit (fun w => c1089 z94 w z2 z8 z18 z21 z27 z97 y70 z12)
    let z16 : ¬ v.x 7 16 := (fun w => c883 w z94 y34)
    let z92 : ¬ v.g 2 := (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w)
    let z31 : ¬ v.t 1 := (fun w => c220 w (fun w => c169 w z16) (fun w => c1082 w z94 (fun w => c385 (fun w => c157 w z8) (fun w => c190 w z27) w) z12 z97) z92)
    let z11 : ¬ v.x 1 7 := (fun w => c116 w z31)
    let z5 : ¬ v.x 6 1 := (fun w => c114 w z31)
    let z24 : ¬ v.x 21 1 := (fun w => c120 w z31)
    let z52 : ¬ v.t 22 := (fun w => c1101 w z16 z27 z8 z11 (fun w => c567 w z18) z5 z24 y64 y70 z12 z94 z97 z92)
    c187 (obtainBit (fun w => c1103 (obtainBit (fun w => c849 w z94 y34)) z94 z27 (fun w => c510 w y64) z16 z8 z11 z5 z24 (fun w => c453 w y34) w z52 z97)) z12 (fun w => c1102 w z52 z97 z94)
  have c1108 : ¬ v.x 18 1 → ¬ v.l 4 → ¬ (v.x 29 1 ∧ v.l 1) → ¬ v.t 13 → ¬ (v.x 1 28 ∧ v.l 1) → ¬ (v.x 1 25 ∧ v.l 1) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (¬ v.t 16 ∧ ¬ v.l 16) → ¬ v.g 3 → v.l 1 → v.g 4 → False := fun z22 z64 z203 z43 z199 z231 z211 z193 z93 y61 y94 =>
    let y33 : v.t 3 := obtainBit (fun w => c250 w (fun w => c173 w z22) z93 y94)
    let z63 : ¬ v.l 3 := (fun w => c264 y94 w y33 z64)
    c752 (fun w => c649 w y61) (fun w => c742 w y33) z193 (fun w => c745 w (obtainBit (fun w => c259 z63 w z93))) (fun w => c162 w z43) (fun w => c748 w z63 y61) (fun w => c680 w (fun w => c902 w y94)) (fun w => c656 w (fun w => c1035 w y94)) (fun w => c684 w (fun w => c1095 w y94)) z231 z199 z211 (fun w => c164 w z43) (fun w => c749 w z22) (fun w => c692 w (fun w => c898 w y94)) z203
  have c1109 : ¬ v.l 4 → ¬ (v.x 7 16 ∧ v.l 16) → v.l 1 → ¬ (v.x 29 1 ∧ v.l 1) → ¬ v.t 13 → ¬ (v.x 1 28 ∧ v.l 1) → ¬ (v.x 1 25 ∧ v.l 1) → ¬ (¬ v.t 16 ∧ ¬ v.l 16) → ¬ v.g 3 → v.g 4 → False := fun z64 z211 y61 z203 z43 z199 z231 z193 z93 y94 =>
    let y22 : v.x 18 1 := obtainBit (fun w => c1108 w z64 z203 z43 z199 z231 z211 z193 z93 y61 y94)
    let z3 : ¬ v.x 3 1 := (fun w => c14 w y22)
    let y63 : v.l 3 := obtainBit (fun w => c258 y94 w (fun w => c124 w z3) z64)
    c752 (fun w => c649 w y61) (fun w => c743 w y63) z193 (fun w => c744 w (obtainBit (fun w => c174 y22 w))) (fun w => c162 w z43) (fun w => c746 w z3) (fun w => c680 w (fun w => c902 w y94)) (fun w => c656 w (fun w => c1035 w y94)) (fun w => c684 w (fun w => c1095 w y94)) z231 z199 z211 (fun w => c164 w z43) (fun w => c751 w (fun w => c265 y63 w z93) y61) (fun w => c692 w (fun w => c898 w y94)) z203
  have c1110 : ¬ v.g 1 → ¬ (¬ v.t 4 ∧ ¬ v.l 4) → v.g 4 → ¬ v.x 17 13 → ¬ v.x 2 13 → ¬ (v.x 1 28 ∧ v.l 1) → ¬ (v.x 29 1 ∧ v.l 1) → ¬ (v.x 1 25 ∧ v.l 1) → v.l 1 → ¬ v.t 13 → False := fun z91 z105 y94 z21 z2 z199 z203 z231 y61 z43 =>
    let z32 : ¬ v.t 2 := (fun w => c122 w z2)
    let z47 : ¬ v.t 17 := (fun w => c171 w z21)
    let z92 : ¬ v.g 2 := (fun w => c232 z32 z47 w)
    let z193 : ¬ (¬ v.t 16 ∧ ¬ v.l 16) := (fun w => c650 w (obtainBit (fun w => c220 (obtainBit (fun w => c1065 w y94)) w z91 z92)))
    let z211 : ¬ (v.x 7 16 ∧ v.l 16) := (fun w => c689 w (fun w => c231 y61 w z91))
    let y64 : v.l 4 := obtainBit (fun w => c1109 w z211 y61 z203 z43 z199 z231 z193 (fun w => c233 z32 z47 z92 w) y94)
    let y79 : v.l 19 := obtainBit (fun w => c280 y64 w y94)
    c770 (fun w => c649 w y61) z105 z193 (fun w => c458 w y79) z2 (fun w => c653 w y61) (fun w => c680 w (fun w => c902 w y94)) (fun w => c502 w y64) (fun w => c656 w (fun w => c1035 w y94)) (fun w => c684 w (fun w => c1095 w y94)) z231 z199 (fun w => c510 w y64) z211 (fun w => c582 w y79) z21 (fun w => c668 w y61) (fun w => c692 w (fun w => c898 w y94)) (fun w => c520 w y64) z203
  have c1111 : v.g 1 → ¬ v.x 26 7 → ¬ v.x 2 13 → ¬ v.x 11 7 → ¬ v.x 17 13 → v.l 1 → ¬ (v.x 14 1 ∧ v.l 1) → v.l 10 → ¬ (v.x 1 25 ∧ (v.l 1 ↔ v.l 25)) → ¬ v.g 13 → ¬ v.g 14 → ¬ v.x 10 13 → False := fun y91 z27 z2 z8 z21 y61 z196 y70 z198 z103 z104 z18 =>
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let y171 : (v.x 7 10 ∧ v.l 10) := obtainBit (fun w => c1060 z2 z21 (fun w => c549 w y70) w z8 (fun w => c551 w y70) (fun w => c533 w y70) z27 z196 y61 (fun w => c671 w (fun w => c1105 w (fun w => c488 w z27) (fun w => c467 w z8) (fun w => c385 z41 (fun w => c190 w z27) w) (fun w => c505 w z8) y70 (fun w => c523 w z27) z41 (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w))) (fun w => c599 w (fun w => c1078 w y91)) y91 y70 (obtainBit (fun w => c1077 w y91)) z198 z103 z104 z18)
    c597 y171 (fun w => c1027 w y91 (fun w => c1080 w y91))
  have c1112 : ¬ v.g 7 → ¬ v.t 13 → ¬ v.x 17 13 → ¬ v.x 2 13 → ¬ v.x 11 7 → v.l 10 → ¬ v.g 13 → ¬ v.x 1 25 → False := fun z97 z43 z21 z2 z8 y70 z103 z12 =>
    let z27 : ¬ v.x 26 7 := (fun w => c1076 w z97 (fun w => c820 w z8) y70 z12 z2 z43 z103 z21)
    let z18 : ¬ v.x 10 13 := (fun w => c163 w z43)
    let y94 : v.g 4 := obtainBit (fun w => c1107 w z27 z12 z8 z97 y70 z2 z18 z21)
    let z29 : ¬ v.x 29 1 := (fun w => c1092 w y94)
    let y61 : v.l 1 := obtainBit (fun w => c1104 z29 w z2 z8 z21 z97 y70 z12 z43 z103)
    let z10 : ¬ v.x 14 1 := (fun w => c1035 w y94)
    let z104 : ¬ v.g 14 := (fun w => c436 (fun w => c165 w z10) (fun w => c196 w z29) w)
    let z91 : ¬ v.g 1 := (fun w => c1111 w z27 z2 z8 z21 y61 (fun w => c656 w z10) y70 (fun w => c660 w z12) z103 z104 z18)
    c453 (obtainBit (fun w => c1110 z91 w y94 z21 z2 (fun w => c663 w (fun w => c195 w (fun w => c422 z43 w z103 z104))) (fun w => c671 w z29) (fun w => c739 w z12) y61 z43)) (obtainBit (fun w => c266 w (fun w => c175 w (fun w => c90 (obtainBit (fun w => c169 (obtainBit (fun w => c220 (obtainBit (fun w => c1065 w y94)) w z91 (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w))) w)) w)) y94))
  have c1113 : v.g 4 → v.g 7 → False := fun y94 y97 =>
    let z36 : ¬ v.t 6 := (fun w => c132 w (fun w => c902 w y94))
    let z51 : ¬ v.t 21 := (fun w => c179 w (fun w => c898 w y94))
    c301 z36 z51 (fun w => c300 z36 z51 w) y97
  have c1115 : v.l 7 → ¬ v.l 16 → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ (v.x 10 22 ∧ ¬ v.l 22) → v.g 7 → ¬ v.x 4 25 → ¬ (v.x 1 25 ∧ v.l 1) → ¬ (v.x 1 7 ∧ (v.l 1 ↔ v.l 7)) → ¬ v.x 8 4 → ¬ (v.x 20 7 ∧ v.l 7) → ¬ (v.x 5 7 ∧ v.l 7) → ¬ v.x 23 4 → ¬ (v.x 7 19 ∧ v.l 7) → ¬ (v.x 21 1 ∧ ¬ v.l 1) → ¬ (¬ v.t 16 ∧ ¬ v.l 16) → ¬ (v.x 3 1 ∧ ¬ v.l 1) → ¬ (v.x 6 1 ∧ ¬ v.l 1) → ¬ (v.x 1 28 ∧ v.l 1) → ¬ (v.x 18 1 ∧ ¬ v.l 1) → False := fun y67 z76 z2 z21 z192 z118 y97 z14 z231 z242 z6 z119 z109 z25 z147 z202 z193 z194 z195 z199 z201 =>
    c782 z192 (fun w => c456 w y67) z193 (fun w => c460 w (obtainBit (fun w => c331 y67 w y97))) z2 z194 z109 z195 z6 (fun w => c466 w y67) (fun w => c468 w y67) (fun w => c656 w (fun w => c1057 w y97)) z242 z231 z199 z14 (fun w => c474 w y67) (fun w => c780 w y67 z76) z147 z118 z21 z201 z119 z202 z25 (fun w => c487 w y67) (fun w => c489 w y67) (fun w => c671 w (fun w => c1054 w y97))
  have c1116 : ¬ v.x 21 1 → ¬ (v.x 7 16 ∧ v.l 16) → ¬ v.x 17 13 → ¬ v.x 4 25 → ¬ v.x 7 19 → ¬ v.x 23 4 → ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ v.x 8 4 → ¬ (v.x 1 28 ∧ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ (¬ v.t 16 ∧ ¬ v.l 16) → ¬ v.x 20 7 → ¬ (v.x 1 25 ∧ v.l 1) → ¬ v.x 5 7 → ¬ v.x 2 13 → v.l 1 → ¬ v.g 6 → ¬ v.l 7 → v.g 7 → False := fun z24 z211 z21 z14 z17 z25 z192 z6 z199 z209 z193 z23 z231 z4 z2 y61 z96 z67 y97 =>
    let y36 : v.t 6 := obtainBit (fun w => c301 w (fun w => c179 w z24) z96 y97)
    let z66 : ¬ v.l 6 := (fun w => c315 y97 w y36 z67)
    c794 z192 (fun w => c784 w y36) z193 (fun w => c787 w (obtainBit (fun w => c310 z66 w z96))) z2 (fun w => c653 w y61) z4 (fun w => c790 w z66 y61) z6 (fun w => c656 w (fun w => c1057 w y97)) z209 z231 z199 z14 z211 z17 z21 (fun w => c668 w y61) z23 (fun w => c791 w z24) z25 (fun w => c671 w (fun w => c1054 w y97))
  have c1117 : v.l 1 → ¬ v.x 5 7 → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ v.x 4 25 → ¬ v.x 7 19 → ¬ v.x 23 4 → ¬ v.g 1 → ¬ v.x 8 4 → ¬ (v.x 1 28 ∧ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ (¬ v.t 16 ∧ ¬ v.l 16) → ¬ v.x 20 7 → ¬ (v.x 1 25 ∧ v.l 1) → ¬ v.g 6 → v.g 7 → ¬ (v.x 10 22 ∧ ¬ v.l 22) → ¬ (v.x 1 7 ∧ (v.l 1 ↔ v.l 7)) → False := fun y61 z4 z2 z21 z14 z17 z25 z91 z6 z199 z209 z193 z23 z231 z96 y97 z118 z242 =>
    let z192 : ¬ (¬ v.t 1 ∧ ¬ v.l 1) := (fun w => c649 w y61)
    let z76 : ¬ v.l 16 := (fun w => c231 y61 w z91)
    let z211 : ¬ (v.x 7 16 ∧ v.l 16) := (fun w => c689 w z76)
    let z194 : ¬ (v.x 3 1 ∧ ¬ v.l 1) := (fun w => c653 w y61)
    let z201 : ¬ (v.x 18 1 ∧ ¬ v.l 1) := (fun w => c668 w y61)
    let z67 : ¬ v.l 7 := (fun w => c1115 w z76 z2 z21 z192 z118 y97 z14 z231 z242 z6 (fun w => c482 w z23) (fun w => c461 w z4) z25 (fun w => c541 w z17) (fun w => c670 w y61) z193 z194 (fun w => c655 w y61) z199 z201)
    let y24 : v.x 21 1 := obtainBit (fun w => c1116 w z211 z21 z14 z17 z25 z192 z6 z199 z209 z193 z23 z231 z4 z2 y61 z96 z67 y97)
    let z5 : ¬ v.x 6 1 := (fun w => c31 w y24)
    let y66 : v.l 6 := obtainBit (fun w => c309 y97 w (fun w => c132 w z5) z67)
    c794 z192 (fun w => c785 w y66) z193 (fun w => c786 w (obtainBit (fun w => c180 y24 w))) z2 z194 z4 (fun w => c788 w z5) z6 (fun w => c656 w (fun w => c1057 w y97)) z209 z231 z199 z14 z211 z17 z21 z201 z23 (fun w => c793 w (fun w => c316 y66 w z96) y61) z25 (fun w => c671 w (fun w => c1054 w y97))
  have c1118 : ¬ v.l 7 → ¬ (¬ v.t 1 ∧ v.l 1) → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ (v.x 1 25 ∧ ¬ v.l 1) → v.g 7 → ¬ (¬ v.t 16 ∧ v.l 16) → v.l 16 → ¬ (v.x 6 1 ∧ v.l 1) → ¬ (v.x 20 7 ∧ ¬ v.l 7) → ¬ v.x 4 25 → ¬ (v.x 5 7 ∧ ¬ v.l 7) → ¬ v.x 8 4 → ¬ (v.x 7 19 ∧ ¬ v.l 7) → ¬ (v.x 1 7 ∧ (v.l 1 ↔ v.l 7)) → ¬ (v.x 3 1 ∧ v.l 1) → ¬ (v.x 10 22 ∧ v.l 22) → ¬ (v.x 21 1 ∧ v.l 1) → ¬ v.x 23 4 → ¬ (v.x 1 28 ∧ ¬ v.l 1) → ¬ (v.x 18 1 ∧ v.l 1) → False := fun z67 z204 z2 z21 z229 y97 z205 y76 z207 z136 z14 z127 z6 z158 z242 z206 z135 z213 z25 z210 z212 =>
    c783 z204 (fun w => c494 w z67) z205 (fun w => c498 w (fun w => c329 z67 w y97)) z2 z206 z127 z207 z6 (fun w => c504 w z67) (fun w => c506 w z67) (fun w => c682 w (fun w => c1057 w y97)) z242 z229 z210 z14 (fun w => c512 w z67) (fun w => c781 w z67 y76) z158 z135 z21 z212 z136 z213 z25 (fun w => c522 w z67) (fun w => c524 w z67) (fun w => c694 w (fun w => c1054 w y97))
  have c1119 : ¬ v.t 6 → ¬ v.l 1 → ¬ v.x 2 13 → ¬ v.x 5 7 → ¬ v.x 17 13 → ¬ v.x 4 25 → ¬ v.x 7 19 → ¬ v.x 23 4 → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ (¬ v.t 1 ∧ v.l 1) → ¬ v.x 8 4 → ¬ (v.x 1 28 ∧ ¬ v.l 1) → ¬ v.x 20 7 → ¬ (¬ v.t 16 ∧ v.l 16) → ¬ (v.x 1 25 ∧ ¬ v.l 1) → ¬ v.g 6 → v.g 7 → v.l 7 → False := fun z36 z61 z2 z4 z21 z14 z17 z25 z197 z200 z204 z6 z210 z23 z205 z229 z96 y97 y67 =>
    let z66 : ¬ v.l 6 := (fun w => c313 y97 w z36 y67)
    c799 z204 (fun w => c796 w z66) z205 (fun w => c797 w (obtainBit (fun w => c301 z36 w z96 y97))) z2 (fun w => c679 w z61) z4 (fun w => c788 w (fun w => c133 w z36)) z6 (fun w => c682 w (fun w => c1057 w y97)) z197 z229 z210 z14 z200 z17 z21 (fun w => c691 w z61) z23 (fun w => c792 w (obtainBit (fun w => c310 z66 w z96)) z61) z25 (fun w => c694 w (fun w => c1054 w y97))
  have c1120 : v.t 1 → ¬ v.g 1 → ¬ v.x 17 13 → ¬ (v.x 1 28 ∧ ¬ v.l 1) → ¬ (v.x 1 25 ∧ ¬ v.l 1) → v.g 7 → ¬ v.x 2 13 → ¬ (v.x 1 28 ∧ v.l 1) → ¬ (v.x 1 25 ∧ v.l 1) → False := fun y31 z91 z21 z210 z229 y97 z2 z199 z231 =>
    let z204 : ¬ (¬ v.t 1 ∧ v.l 1) := (fun w => c674 w y31)
    let y46 : v.t 16 := obtainBit (fun w => c220 y31 w z91 (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w))
    let y16 : v.x 7 16 := obtainBit (fun w => c169 y46 w)
    let z4 : ¬ v.x 5 7 := (fun w => c21 w y16)
    let z94 : ¬ v.g 4 := (fun w => c1113 w y97)
    let z34 : ¬ v.t 4 := (fun w => c883 y16 z94 w)
    let z14 : ¬ v.x 4 25 := (fun w => c128 w z34)
    let z17 : ¬ v.x 7 19 := (fun w => c914 w z94 z34)
    let z25 : ¬ v.x 23 4 := (fun w => c129 w z34)
    let z6 : ¬ v.x 8 4 := (fun w => c127 w z34)
    let z11 : ¬ v.x 1 7 := (fun w => c64 w y16)
    let z23 : ¬ v.x 20 7 := (fun w => c91 y16 w)
    let z96 : ¬ v.g 6 := (fun w => c284 (fun w => c130 w z4) (fun w => c177 w z23) (fun w => c267 z34 (fun w => c175 w z17) z94 w) w)
    let z19 : ¬ v.x 10 22 := (fun w => c182 w (fun w => c325 (obtainBit (fun w => c140 y16 w)) w y97 (fun w => c1005 z34 w)))
    let z242 : ¬ (v.x 1 7 ∧ (v.l 1 ↔ v.l 7)) := (fun w => c776 w z11)
    let z61 : ¬ v.l 1 := (fun w => c1117 w z4 z2 z21 z14 z17 z25 z91 z6 z199 (fun w => c684 w z11) (fun w => c650 w y46) z23 z231 z96 y97 (fun w => c480 w z19) z242)
    let z197 : ¬ (v.x 1 7 ∧ ¬ v.l 1) := (fun w => c658 w z11)
    let y76 : v.l 16 := obtainBit (fun w => c225 z61 w z91)
    let z200 : ¬ (v.x 7 16 ∧ ¬ v.l 16) := (fun w => c666 w y76)
    let z205 : ¬ (¬ v.t 16 ∧ v.l 16) := (fun w => c676 w y46)
    let z206 : ¬ (v.x 3 1 ∧ v.l 1) := (fun w => c679 w z61)
    let z212 : ¬ (v.x 18 1 ∧ v.l 1) := (fun w => c691 w z61)
    let y67 : v.l 7 := obtainBit (fun w => c1118 w z204 z2 z21 z229 y97 z205 y76 (fun w => c681 w z61) (fun w => c517 w z23) z14 (fun w => c499 w z4) z6 (fun w => c565 w z17) z242 z206 (fun w => c515 w z19) (fun w => c693 w z61) z25 z210 z212)
    let y36 : v.t 6 := obtainBit (fun w => c1119 w z61 z2 z4 z21 z14 z17 z25 z197 z200 z204 z6 z210 z23 z205 z229 z96 y97 y67)
    let y66 : v.l 6 := obtainBit (fun w => c311 y97 w y36 y67)
    c791 (obtainBit (fun w => c799 z204 (fun w => c795 w y36) z205 (fun w => c798 w (fun w => c316 y66 w z96)) z2 z206 z4 (fun w => c789 w y66 z61) z6 (fun w => c682 w (fun w => c1057 w y97)) z197 z229 z210 z14 z200 z17 z21 z212 z23 w z25 (fun w => c694 w (fun w => c1054 w y97)))) (fun w => c31 (obtainBit (fun w => c132 y36 w)) w)
  have c1121 : ¬ v.t 1 → v.g 7 → False := fun z31 y97 =>
    let z36 : ¬ v.t 6 := (fun w => c132 w (fun w => c114 w z31))
    let z51 : ¬ v.t 21 := (fun w => c179 w (fun w => c120 w z31))
    c301 z36 z51 (fun w => c300 z36 z51 w) y97
  have c1122 : ¬ v.x 5 7 → ¬ v.l 1 → ¬ v.t 6 → ¬ v.x 17 13 → ¬ v.x 4 25 → ¬ v.x 23 4 → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ v.x 8 4 → ¬ (v.x 1 28 ∧ ¬ v.l 1) → ¬ v.x 2 13 → ¬ (¬ v.t 16 ∧ v.l 16) → ¬ (v.x 1 25 ∧ ¬ v.l 1) → v.g 7 → v.l 7 → False := fun z4 z61 z36 z21 z14 z25 z200 z6 z210 z2 z205 z229 y97 y67 =>
    let z66 : ¬ v.l 6 := (fun w => c313 y97 w z36 y67)
    let y51 : v.t 21 := obtainBit (fun w => c1043 z36 w y97)
    let z94 : ¬ v.g 4 := (fun w => c1113 w y97)
    let z34 : ¬ v.t 4 := (fun w => c126 w z6 z14 z25)
    let z17 : ¬ v.x 7 19 := (fun w => c914 w z94 z34)
    let z96 : ¬ v.g 6 := (fun w => c304 z36 y51 w y97)
    let y23 : v.x 20 7 := obtainBit (fun w => c799 (fun w => c675 w z61) (fun w => c796 w z66) z205 (fun w => c797 w y51) z2 (fun w => c679 w z61) z4 (fun w => c788 w (fun w => c133 w z36)) z6 (fun w => c682 w (fun w => c1057 w y97)) (fun w => c658 w (fun w => c68 w (obtainBit (fun w => c179 y51 w)))) z229 z210 z14 z200 z17 z21 (fun w => c691 w z61) w (fun w => c792 w (obtainBit (fun w => c310 z66 w z96)) z61) z25 (fun w => c694 w (fun w => c1054 w y97)))
    c178 y23 (fun w => c286 (fun w => c130 w z4) w (fun w => c267 z34 (fun w => c175 w z17) z94 w) z96)
  have c1123 : v.x 5 7 → ¬ v.t 25 → ¬ v.t 11 → v.t 10 → False := fun y4 z55 z41 y40 =>
    let z39 : ¬ v.t 9 := (fun w => c147 w (fun w => c17 y4 w))
    let z54 : ¬ v.t 24 := (fun w => c185 w (fun w => c24 y4 w))
    c385 z41 (fun w => c190 w (fun w => c25 y4 w)) (obtainBit (fun w => c373 y40 z55 (fun w => c352 z39 z54 (fun w => c351 z39 z54 w) w) w))
  have c1124 : ¬ v.l 1 → v.l 7 → ¬ v.x 17 13 → ¬ v.x 4 25 → ¬ v.x 5 7 → ¬ v.x 8 4 → ¬ (v.x 1 28 ∧ ¬ v.l 1) → ¬ v.x 2 13 → ¬ (v.x 1 25 ∧ ¬ v.l 1) → v.g 7 → ¬ v.t 6 → v.g 1 → False := fun z61 y67 z21 z14 z4 z6 z210 z2 z229 y97 z36 y91 =>
    let z52 : ¬ v.t 22 := (fun w => c181 w (fun w => c1078 w y91))
    c184 (obtainBit (fun w => c1122 z4 z61 z36 z21 z14 w (fun w => c665 w (fun w => c170 w (fun w => c223 (obtainBit (fun w => c1121 w y97)) w y91 (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w)))) z6 z210 z2 (fun w => c677 w (fun w => c227 z61 w y91)) z229 y97 y67)) (fun w => c337 (fun w => c145 w z6) w (fun w => c323 (obtainBit (fun w => c317 w z52 y97)) z52 y97 w) (fun w => c866 (obtainBit (fun w => c1077 w y91)) w))
  have c1125 : v.l 7 → ¬ v.x 8 4 → ¬ v.x 17 13 → ¬ (v.x 11 7 ∧ ¬ v.l 7) → ¬ v.x 4 25 → ¬ (v.x 20 7 ∧ v.l 7) → ¬ v.x 2 13 → ¬ (v.x 1 28 ∧ v.l 1) → ¬ (v.x 1 25 ∧ v.l 1) → ¬ v.x 5 7 → ¬ (v.x 1 28 ∧ ¬ v.l 1) → ¬ (v.x 1 25 ∧ ¬ v.l 1) → v.g 7 → ¬ v.t 6 → False := fun y67 z6 z21 z112 z14 z119 z2 z199 z231 z4 z210 z229 y97 z36 =>
    let y31 : v.t 1 := obtainBit (fun w => c1121 w y97)
    let y91 : v.g 1 := obtainBit (fun w => c1120 y31 w z21 z210 z229 y97 z2 z199 z231)
    let y61 : v.l 1 := obtainBit (fun w => c1124 w y67 z21 z14 z4 z6 z210 z2 z229 y97 z36 y91)
    let y82 : v.l 22 := obtainBit (fun w => c331 y67 w y97)
    let y24 : v.x 21 1 := obtainBit (fun w => c179 (obtainBit (fun w => c1043 z36 w y97)) w)
    let z10 : ¬ v.x 14 1 := (fun w => c1057 w y97)
    let z44 : ¬ v.t 14 := (fun w => c165 w z10)
    let z29 : ¬ v.x 29 1 := (fun w => c1054 w y97)
    let z59 : ¬ v.t 29 := (fun w => c196 w z29)
    let z90 : ¬ v.g 0 := (fun w => c437 z44 z59 (fun w => c436 z44 z59 w) w)
    let z52 : ¬ v.t 22 := (fun w => c181 w (fun w => c1028 w y91 z90))
    let z25 : ¬ v.x 23 4 := (fun w => c184 w (fun w => c337 (fun w => c145 w z6) w (fun w => c323 (obtainBit (fun w => c317 w z52 y97)) z52 y97 w) (fun w => c866 (obtainBit (fun w => c1030 w z90 y91)) w)))
    let y147 : (v.x 7 19 ∧ v.l 7) := obtainBit (fun w => c782 (fun w => c648 w y31) (fun w => c456 w y67) (fun w => c651 w (obtainBit (fun w => c229 y61 w y91))) (fun w => c460 w y82) z2 (fun w => c652 w (fun w => c15 w y24)) (fun w => c461 w z4) (fun w => c654 w (fun w => c133 w z36)) z6 (fun w => c466 w y67) z112 (fun w => c656 w z10) (fun w => c776 w (fun w => c68 w y24)) z231 z199 z14 (fun w => c474 w y67) (fun w => c779 w (fun w => c170 w (fun w => c223 y31 w y91 (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w)))) w (fun w => c481 w y82) z21 (fun w => c667 w (fun w => c104 w y24)) z119 (fun w => c670 w y61) z25 (fun w => c487 w y67) (fun w => c489 w y67) (fun w => c671 w z29))
    c914 (obtainBit (fun w => c541 y147 w)) (fun w => c1113 w y97) (fun w => c126 w z6 z14 z25)
  have c1126 : v.l 1 → ¬ v.x 23 4 → ¬ (v.x 7 16 ∧ v.l 16) → ¬ v.x 17 13 → ¬ (¬ v.t 21 ∧ ¬ v.l 21) → ¬ v.x 4 25 → ¬ v.x 2 13 → ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ v.x 8 4 → ¬ v.x 7 19 → ¬ (v.x 14 1 ∧ v.l 1) → ¬ (v.x 1 28 ∧ v.l 1) → ¬ (v.x 18 1 ∧ ¬ v.l 1) → ¬ (v.x 29 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ v.x 5 7 → ¬ v.x 20 7 → ¬ (v.x 1 25 ∧ v.l 1) → ¬ (v.x 3 1 ∧ ¬ v.l 1) → ¬ (v.x 6 1 ∧ (v.l 6 ↔ v.l 1)) → ¬ (¬ v.t 6 ∧ ¬ v.l 6) → ¬ v.l 21 → v.g 1 → False := fun y61 z25 z211 z21 z245 z14 z2 z192 z6 z17 z196 z199 z201 z203 z209 z4 z23 z231 z194 z246 z244 z81 y91 =>
    c794 z192 z244 (fun w => c651 w (obtainBit (fun w => c229 y61 w y91))) z245 z2 z194 z4 z246 z6 z196 z209 z231 z199 z14 z211 z17 z21 z201 z23 (fun w => c793 w z81 y61) z25 z203
  have c1127 : ¬ v.x 8 4 → ¬ v.x 20 7 → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ (v.x 11 7 ∧ v.l 7) → ¬ v.x 4 25 → ¬ (v.x 1 28 ∧ ¬ v.l 1) → ¬ (v.x 1 28 ∧ v.l 1) → ¬ v.x 5 7 → ¬ (v.x 1 25 ∧ ¬ v.l 1) → ¬ (v.x 1 25 ∧ v.l 1) → v.g 7 → ¬ v.t 6 → ¬ (v.x 11 7 ∧ ¬ v.l 7) → False := fun z6 z23 z2 z21 z130 z14 z210 z199 z4 z229 z231 y97 z36 z112 =>
    let y31 : v.t 1 := obtainBit (fun w => c1121 w y97)
    let z67 : ¬ v.l 7 := (fun w => c1125 w z6 z21 z112 z14 (fun w => c482 w z23) z2 z199 z231 z4 z210 z229 y97 z36)
    let y91 : v.g 1 := obtainBit (fun w => c1120 y31 w z21 z210 z229 y97 z2 z199 z231)
    let z10 : ¬ v.x 14 1 := (fun w => c1057 w y97)
    let z44 : ¬ v.t 14 := (fun w => c165 w z10)
    let z29 : ¬ v.x 29 1 := (fun w => c1054 w y97)
    let z59 : ¬ v.t 29 := (fun w => c196 w z29)
    let z90 : ¬ v.g 0 := (fun w => c437 z44 z59 (fun w => c436 z44 z59 w) w)
    let z52 : ¬ v.t 22 := (fun w => c181 w (fun w => c1028 w y91 z90))
    let z25 : ¬ v.x 23 4 := (fun w => c184 w (fun w => c337 (fun w => c145 w z6) w (fun w => c323 (obtainBit (fun w => c317 w z52 y97)) z52 y97 w) (fun w => c866 (obtainBit (fun w => c1030 w z90 y91)) w)))
    let z16 : ¬ v.x 7 16 := (fun w => c170 w (fun w => c223 y31 w y91 (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w)))
    let z35 : ¬ v.t 5 := (fun w => c130 w z4)
    let z50 : ¬ v.t 20 := (fun w => c177 w z23)
    let z96 : ¬ v.g 6 := (fun w => c284 z35 z50 (fun w => c283 z35 z50 w) w)
    let y51 : v.t 21 := obtainBit (fun w => c301 z36 w z96 y97)
    let z17 : ¬ v.x 7 19 := (fun w => c914 w (fun w => c1113 w y97) (fun w => c126 w z6 z14 z25))
    let y24 : v.x 21 1 := obtainBit (fun w => c179 y51 w)
    let z22 : ¬ v.x 18 1 := (fun w => c104 w y24)
    let z11 : ¬ v.x 1 7 := (fun w => c68 w y24)
    let z3 : ¬ v.x 3 1 := (fun w => c15 w y24)
    let z5 : ¬ v.x 6 1 := (fun w => c133 w z36)
    let y66 : v.l 6 := obtainBit (fun w => c309 y97 w z36 z67)
    let z61 : ¬ v.l 1 := (fun w => c1126 w z25 (fun w => c688 w z16) z21 (fun w => c786 w y51) z14 z2 (fun w => c648 w y31) z6 z17 (fun w => c656 w z10) z199 (fun w => c667 w z22) (fun w => c671 w z29) (fun w => c684 w z11) z4 z23 z231 (fun w => c652 w z3) (fun w => c788 w z5) (fun w => c785 w y66) (fun w => c316 y66 w z96) y91)
    let z82 : ¬ v.l 22 := (fun w => c329 z67 w y97)
    c783 (fun w => c674 w y31) (fun w => c494 w z67) (fun w => c677 w (fun w => c227 z61 w y91)) (fun w => c498 w z82) z2 (fun w => c678 w z3) (fun w => c499 w z4) (fun w => c680 w z5) z6 (fun w => c504 w z67) z130 (fun w => c682 w z10) (fun w => c776 w z11) z229 z210 z14 (fun w => c512 w z67) (fun w => c779 w z16) (fun w => c565 w z17) (fun w => c516 w z82) z21 (fun w => c690 w z22) (fun w => c517 w z23) (fun w => c693 w z61) z25 (fun w => c522 w z67) (fun w => c524 w z67) (fun w => c694 w z29)
  have c1128 : v.x 8 4 → ¬ v.g 8 → ¬ v.g 9 → False := fun y6 z98 z99 =>
    c339 (obtainBit (fun w => c146 y6 w)) (fun w => c183 w (fun w => c34 y6 w)) z98 z99
  have c1129 : ¬ v.t 6 → ¬ v.x 4 25 → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ (v.x 11 7 ∧ v.l 7) → ¬ (v.x 1 28 ∧ ¬ v.l 1) → ¬ (v.x 1 28 ∧ v.l 1) → ¬ v.x 5 7 → ¬ (v.x 1 25 ∧ ¬ v.l 1) → ¬ (v.x 1 25 ∧ v.l 1) → v.g 7 → ¬ (v.x 11 7 ∧ ¬ v.l 7) → False := fun z36 z14 z2 z21 z130 z210 z199 z4 z229 z231 y97 z112 =>
    let y91 : v.g 1 := obtainBit (fun w => c1120 (obtainBit (fun w => c1121 w y97)) w z21 z210 z229 y97 z2 z199 z231)
    let z44 : ¬ v.t 14 := (fun w => c165 w (fun w => c1057 w y97))
    let z59 : ¬ v.t 29 := (fun w => c196 w (fun w => c1054 w y97))
    let z90 : ¬ v.g 0 := (fun w => c437 z44 z59 (fun w => c436 z44 z59 w) w)
    let z52 : ¬ v.t 22 := (fun w => c181 w (fun w => c1028 w y91 z90))
    let y40 : v.t 10 := obtainBit (fun w => c1030 w z90 y91)
    let z99 : ¬ v.g 9 := (fun w => c866 y40 w)
    let y23 : v.x 20 7 := obtainBit (fun w => c1127 (fun w => c1128 w (fun w => c323 (obtainBit (fun w => c317 w z52 y97)) z52 y97 w) z99) w z2 z21 z130 z14 z210 z199 z4 z229 z231 y97 z36 z112)
    c385 (fun w => c157 w (fun w => c47 w y23)) (fun w => c190 w (fun w => c107 y23 w)) (obtainBit (fun w => c373 y40 (fun w => c187 w (fun w => c977 w (fun w => c304 z36 (obtainBit (fun w => c1043 z36 w y97)) w y97) y97) z14) (fun w => c352 (fun w => c147 w (fun w => c40 w y23)) (fun w => c185 w (fun w => c106 y23 w)) z99 w) w))
  have c1130 : ¬ v.l 7 → ¬ (¬ v.t 16 ∧ v.l 16) → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ (¬ v.t 7 ∧ v.l 7) → ¬ (v.x 7 16 ∧ (v.l 7 ↔ v.l 16)) → ¬ (v.x 11 7 ∧ v.l 7) → ¬ (v.x 7 10 ∧ v.l 7) → ¬ (v.x 21 1 ∧ v.l 1) → ¬ v.x 4 25 → ¬ (v.x 5 7 ∧ ¬ v.l 7) → ¬ v.x 8 4 → ¬ (v.x 20 7 ∧ ¬ v.l 7) → ¬ (v.x 1 25 ∧ ¬ v.l 1) → ¬ (v.x 10 22 ∧ v.l 22) → ¬ v.x 23 4 → ¬ (v.x 1 28 ∧ ¬ v.l 1) → ¬ (v.x 18 1 ∧ v.l 1) → ¬ (v.x 3 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ (v.l 1 ↔ v.l 7)) → ¬ (v.x 6 1 ∧ v.l 1) → v.g 7 → False := fun z67 z205 z2 z21 z124 z243 z130 z133 z213 z14 z127 z6 z136 z229 z135 z25 z210 z212 z206 z242 z207 y97 =>
    c565 (obtainBit (fun w => c783 (fun w => c674 w (obtainBit (fun w => c1121 w y97))) z124 z205 (fun w => c498 w (fun w => c329 z67 w y97)) z2 z206 z127 z207 z6 (fun w => c504 w z67) z130 (fun w => c682 w (fun w => c1057 w y97)) z242 z229 z210 z14 z133 z243 w z135 z21 z212 z136 z213 z25 (fun w => c522 w z67) (fun w => c524 w z67) (fun w => c694 w (fun w => c1054 w y97)))) (fun w => c914 w (fun w => c1113 w y97) (fun w => c126 w z6 z14 z25))
  have c1131 : ¬ v.l 1 → ¬ v.x 4 25 → ¬ v.x 17 13 → ¬ v.x 2 13 → ¬ v.x 5 7 → ¬ (v.x 1 28 ∧ ¬ v.l 1) → ¬ (v.x 1 25 ∧ ¬ v.l 1) → v.t 6 → v.g 7 → ¬ (v.x 11 7 ∧ v.l 7) → v.g 1 → False := fun z61 z14 z21 z2 z4 z210 z229 y36 y97 z130 y91 =>
    let z205 : ¬ (¬ v.t 16 ∧ v.l 16) := (fun w => c677 w (fun w => c227 z61 w y91))
    let z19 : ¬ v.x 10 22 := (fun w => c1078 w y91)
    let z52 : ¬ v.t 22 := (fun w => c181 w z19)
    let y37 : v.t 7 := obtainBit (fun w => c317 w z52 y97)
    let z16 : ¬ v.x 7 16 := (fun w => c170 w (fun w => c223 (obtainBit (fun w => c1121 w y97)) w y91 (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w)))
    let z98 : ¬ v.g 8 := (fun w => c323 y37 z52 y97 w)
    let z99 : ¬ v.g 9 := (fun w => c866 (obtainBit (fun w => c1077 w y91)) w)
    let z6 : ¬ v.x 8 4 := (fun w => c1128 w z98 z99)
    let z25 : ¬ v.x 23 4 := (fun w => c184 w (fun w => c337 (fun w => c145 w z6) w z98 z99))
    let z34 : ¬ v.t 4 := (fun w => c126 w z6 z14 z25)
    let y5 : v.x 6 1 := obtainBit (fun w => c132 y36 w)
    let z94 : ¬ v.g 4 := (fun w => c902 y5 w)
    let z17 : ¬ v.x 7 19 := (fun w => c914 w z94 z34)
    let z24 : ¬ v.x 21 1 := (fun w => c31 y5 w)
    let z96 : ¬ v.g 6 := (fun w => c306 y36 (fun w => c179 w z24) w y97)
    let z23 : ¬ v.x 20 7 := (fun w => c178 w (fun w => c286 (fun w => c130 w z4) w (fun w => c267 z34 (fun w => c175 w z17) z94 w) z96))
    let z212 : ¬ (v.x 18 1 ∧ v.l 1) := (fun w => c691 w z61)
    let z206 : ¬ (v.x 3 1 ∧ v.l 1) := (fun w => c679 w z61)
    let z11 : ¬ v.x 1 7 := (fun w => c27 y5 w)
    let y66 : v.l 6 := obtainBit (fun w => c311 y97 w y36 (obtainBit (fun w => c1130 w z205 z2 z21 (fun w => c493 w y37) (fun w => c779 w z16) z130 (fun w => c511 w (fun w => c1027 w y91 (fun w => c1080 w y91))) (fun w => c693 w z61) z14 (fun w => c499 w z4) z6 (fun w => c517 w z23) z229 (fun w => c515 w z19) z25 z210 z212 z206 (fun w => c776 w z11) (fun w => c681 w z61) y97)))
    c799 (fun w => c675 w z61) (fun w => c795 w y36) z205 (fun w => c798 w (fun w => c316 y66 w z96)) z2 z206 z4 (fun w => c789 w y66 z61) z6 (fun w => c682 w (fun w => c1057 w y97)) (fun w => c658 w z11) z229 z210 z14 (fun w => c665 w z16) z17 z21 z212 z23 (fun w => c791 w z24) z25 (fun w => c694 w (fun w => c1054 w y97))
  have c1132 : ¬ v.x 4 25 → ¬ v.x 5 7 → ¬ v.x 17 13 → ¬ (v.x 1 28 ∧ v.l 1) → ¬ (v.x 1 25 ∧ v.l 1) → v.g 7 → ¬ v.x 2 13 → ¬ v.x 11 7 → v.l 10 → ¬ (v.x 1 25 ∧ (v.l 1 ↔ v.l 25)) → ¬ v.g 13 → ¬ v.x 10 13 → ¬ (v.x 1 28 ∧ ¬ v.l 1) → ¬ (v.x 1 25 ∧ ¬ v.l 1) → False := fun z14 z4 z21 z199 z231 y97 z2 z8 y70 z198 z103 z18 z210 z229 =>
    let y31 : v.t 1 := obtainBit (fun w => c1121 w y97)
    let z192 : ¬ (¬ v.t 1 ∧ ¬ v.l 1) := (fun w => c648 w y31)
    let y91 : v.g 1 := obtainBit (fun w => c1120 y31 w z21 z210 z229 y97 z2 z199 z231)
    let z130 : ¬ (v.x 11 7 ∧ v.l 7) := (fun w => c505 w z8)
    let z112 : ¬ (v.x 11 7 ∧ ¬ v.l 7) := (fun w => c467 w z8)
    let y36 : v.t 6 := obtainBit (fun w => c1129 w z14 z2 z21 z130 z210 z199 z4 z229 z231 y97 z112)
    let y61 : v.l 1 := obtainBit (fun w => c1131 w z14 z21 z2 z4 z210 z229 y36 y97 z130 y91)
    let z10 : ¬ v.x 14 1 := (fun w => c1057 w y97)
    let z196 : ¬ (v.x 14 1 ∧ v.l 1) := (fun w => c656 w z10)
    let z44 : ¬ v.t 14 := (fun w => c165 w z10)
    let z29 : ¬ v.x 29 1 := (fun w => c1054 w y97)
    let z59 : ¬ v.t 29 := (fun w => c196 w z29)
    let z104 : ¬ v.g 14 := (fun w => c436 z44 z59 w)
    let y27 : v.x 26 7 := obtainBit (fun w => c1111 y91 w z2 z8 z21 y61 z196 y70 z198 z103 z104 z18)
    let y37 : v.t 7 := obtainBit (fun w => c144 y27 w)
    let z193 : ¬ (¬ v.t 16 ∧ ¬ v.l 16) := (fun w => c651 w (obtainBit (fun w => c229 y61 w y91)))
    let y5 : v.x 6 1 := obtainBit (fun w => c132 y36 w)
    let z24 : ¬ v.x 21 1 := (fun w => c31 y5 w)
    let z16 : ¬ v.x 7 16 := (fun w => c93 w y27)
    let z17 : ¬ v.x 7 19 := (fun w => c96 w y27)
    let z25 : ¬ v.x 23 4 := (fun w => c129 w (fun w => c885 y27 (fun w => c1113 w y97) w))
    let z90 : ¬ v.g 0 := (fun w => c437 z44 z59 z104 w)
    let z19 : ¬ v.x 10 22 := (fun w => c1028 w y91 z90)
    let z7 : ¬ v.x 9 7 := (fun w => c42 w y27)
    let z26 : ¬ v.x 24 7 := (fun w => c109 w y27)
    let z6 : ¬ v.x 8 4 := (fun w => c1128 w (fun w => c323 y37 (fun w => c181 w z19) y97 w) (fun w => c351 (fun w => c147 w z7) (fun w => c185 w z26) w))
    let z11 : ¬ v.x 1 7 := (fun w => c27 y5 w)
    let z23 : ¬ v.x 20 7 := (fun w => c107 w y27)
    let y67 : v.l 7 := obtainBit (fun w => c1116 z24 (fun w => c688 w z16) z21 z14 z17 z25 z192 z6 z199 (fun w => c684 w z11) z193 z23 z231 z4 z2 y61 (fun w => c306 y36 (fun w => c179 w z24) w y97) w y97)
    c782 z192 (fun w => c455 w y37) z193 (fun w => c460 w (obtainBit (fun w => c331 y67 w y97))) z2 (fun w => c652 w (fun w => c9 w y5)) (fun w => c461 w z4) (fun w => c655 w y61) z6 (fun w => c465 w z7) z112 z196 (fun w => c776 w z11) z231 z199 z14 (fun w => c473 w (fun w => c1027 w y91 z90)) (fun w => c779 w z16) (fun w => c541 w z17) (fun w => c480 w z19) z21 (fun w => c667 w (fun w => c30 y5 w)) (fun w => c482 w z23) (fun w => c669 w z24) z25 (fun w => c486 w z26) (fun w => c489 w y67) (fun w => c671 w z29)
  have c1133 : v.x 4 25 → ¬ v.x 1 28 → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ v.x 11 7 → ¬ (v.x 1 25 ∧ v.l 25) → v.l 10 → v.g 1 → v.g 7 → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 1 25 ∧ (v.l 1 ↔ v.l 25)) → ¬ v.g 13 → ¬ v.x 10 13 → False := fun y14 z13 z2 z21 z8 z156 y70 y91 y97 z144 z198 z103 z18 =>
    let z94 : ¬ v.g 4 := (fun w => c1113 w y97)
    let y34 : v.t 4 := obtainBit (fun w => c128 y14 w)
    let z27 : ¬ v.x 26 7 := (fun w => c885 w z94 y34)
    let z10 : ¬ v.x 14 1 := (fun w => c1057 w y97)
    let z61 : ¬ v.l 1 := (fun w => c1111 y91 z27 z2 z8 z21 w (fun w => c656 w z10) y70 z198 z103 (fun w => c420 (fun w => c161 w z2 z18 z21) (fun w => c194 w z13) z103 w) z18)
    let z143 : ¬ (v.x 12 10 ∧ ¬ v.l 10) := (fun w => c533 w y70)
    let z148 : ¬ (v.x 10 13 ∧ ¬ v.l 10) := (fun w => c543 w z18)
    let z90 : ¬ v.g 0 := (fun w => c1080 w y91)
    let z171 : ¬ (v.x 7 10 ∧ v.l 10) := (fun w => c597 w (fun w => c1027 w y91 z90))
    let z172 : ¬ (v.x 10 22 ∧ v.l 10) := (fun w => c599 w (fun w => c1078 w y91))
    let z29 : ¬ v.x 29 1 := (fun w => c1054 w y97)
    let z151 : ¬ (v.x 27 10 ∧ ¬ v.l 10) := (fun w => c551 w y70)
    let y40 : v.t 10 := obtainBit (fun w => c1077 w y91)
    let y1 : v.x 0 10 := obtainBit (fun w => c1049 z61 y70 z8 z143 z2 z21 z13 y91 z148 z171 z172 z29 z10 z27 z151 z156 w y40)
    let y30 : v.t 0 := obtainBit (fun w => c111 y1 w)
    let y55 : v.t 25 := obtainBit (fun w => c189 y14 w)
    let z60 : ¬ v.l 0 := (fun w => c213 y91 w y30 z61)
    let z39 : ¬ v.t 9 := (fun w => c147 w (fun w => c991 w y34 z94))
    let z38 : ¬ v.t 8 := (fun w => c145 w (fun w => c33 w y14))
    let z53 : ¬ v.t 23 := (fun w => c183 w (fun w => c80 y14 w))
    c700 (obtainBit (fun w => c707 (fun w => c697 w y30) (fun w => c527 w y70) w (fun w => c528 w y55) (fun w => c703 w z60 y70) z2 z8 z143 z10 z156 z13 (fun w => c564 w (fun w => c384 y70 w (fun w => c352 z39 (fun w => c868 w z39 y55 y40) (fun w => c335 z38 z53 (fun w => c334 z38 z53 w) w) w))) z171 z148 z172 (fun w => c704 w (fun w => c5 y1 w)) z21 z27 z151 z29)) (obtainBit (fun w => c208 z60 w z90))
  have c1134 : v.l 10 → ¬ v.x 2 13 → ¬ v.x 11 7 → ¬ v.l 13 → False := fun y70 z2 z8 z73 =>
    let z43 : ¬ v.t 13 := (fun w => c1063 w y70 z8 z73 z2)
    let z12 : ¬ v.x 1 25 := (fun w => c1029 w z8 z73)
    let z18 : ¬ v.x 10 13 := (fun w => c163 w z43)
    let z103 : ¬ v.g 13 := (fun w => c987 w z12 z73 z18)
    let z21 : ¬ v.x 17 13 := (fun w => c1062 w z12 z73)
    let y97 : v.g 7 := obtainBit (fun w => c1112 w z43 z21 z2 z8 y70 z103 z12)
    let z44 : ¬ v.t 14 := (fun w => c165 w (fun w => c1057 w y97))
    let z59 : ¬ v.t 29 := (fun w => c196 w (fun w => c1054 w y97))
    let z104 : ¬ v.g 14 := (fun w => c436 z44 z59 w)
    let z13 : ¬ v.x 1 28 := (fun w => c195 w (fun w => c422 z43 w z103 z104))
    let z210 : ¬ (v.x 1 28 ∧ ¬ v.l 1) := (fun w => c686 w z13)
    let z229 : ¬ (v.x 1 25 ∧ ¬ v.l 1) := (fun w => c733 w z12)
    let z199 : ¬ (v.x 1 28 ∧ v.l 1) := (fun w => c663 w z13)
    let z231 : ¬ (v.x 1 25 ∧ v.l 1) := (fun w => c739 w z12)
    let y91 : v.g 1 := obtainBit (fun w => c1120 (obtainBit (fun w => c1121 w y97)) w z21 z210 z229 y97 z2 z199 z231)
    let z198 : ¬ (v.x 1 25 ∧ (v.l 1 ↔ v.l 25)) := (fun w => c660 w z12)
    let z14 : ¬ v.x 4 25 := (fun w => c1133 w z13 z2 z21 z8 (fun w => c561 w z12) y70 y91 y97 (fun w => c534 w z12) z198 z103 z18)
    c1132 z14 (fun w => c1123 w (fun w => c187 w z12 z14) (fun w => c157 w z8) (obtainBit (fun w => c1030 w (fun w => c437 z44 z59 z104 w) y91))) z21 z199 z231 y97 z2 z8 y70 z198 z103 z18 z210 z229
  have c1135 : ¬ (v.x 1 28 ∧ v.l 1) → ¬ (v.x 1 28 ∧ ¬ v.l 1) → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ (v.x 11 7 ∧ ¬ v.l 7) → ¬ v.x 4 25 → ¬ (v.x 1 25 ∧ v.l 1) → v.g 7 → ¬ v.x 5 7 → ¬ (v.x 7 16 ∧ v.l 16) → v.g 1 → ¬ (v.x 1 25 ∧ ¬ v.l 1) → ¬ (v.x 7 16 ∧ (v.l 7 ↔ v.l 16)) → ¬ (v.x 11 7 ∧ v.l 7) → False := fun z199 z210 z2 z21 z192 z112 z14 z231 y97 z4 z211 y91 z229 z243 z130 =>
    let z19 : ¬ v.x 10 22 := (fun w => c1078 w y91)
    let z52 : ¬ v.t 22 := (fun w => c181 w z19)
    let y37 : v.t 7 := obtainBit (fun w => c317 w z52 y97)
    let y36 : v.t 6 := obtainBit (fun w => c1129 w z14 z2 z21 z130 z210 z199 z4 z229 z231 y97 z112)
    let y61 : v.l 1 := obtainBit (fun w => c1131 w z14 z21 z2 z4 z210 z229 y36 y97 z130 y91)
    let z193 : ¬ (¬ v.t 16 ∧ ¬ v.l 16) := (fun w => c651 w (obtainBit (fun w => c229 y61 w y91)))
    let y5 : v.x 6 1 := obtainBit (fun w => c132 y36 w)
    let z24 : ¬ v.x 21 1 := (fun w => c31 y5 w)
    let z94 : ¬ v.g 4 := (fun w => c1113 w y97)
    let z98 : ¬ v.g 8 := (fun w => c323 y37 z52 y97 w)
    let z99 : ¬ v.g 9 := (fun w => c866 (obtainBit (fun w => c1077 w y91)) w)
    let z6 : ¬ v.x 8 4 := (fun w => c1128 w z98 z99)
    let z25 : ¬ v.x 23 4 := (fun w => c184 w (fun w => c337 (fun w => c145 w z6) w z98 z99))
    let z34 : ¬ v.t 4 := (fun w => c126 w z6 z14 z25)
    let z17 : ¬ v.x 7 19 := (fun w => c914 w z94 z34)
    let z11 : ¬ v.x 1 7 := (fun w => c27 y5 w)
    let z96 : ¬ v.g 6 := (fun w => c306 y36 (fun w => c179 w z24) w y97)
    let z23 : ¬ v.x 20 7 := (fun w => c178 w (fun w => c286 (fun w => c130 w z4) w (fun w => c267 z34 (fun w => c175 w z17) z94 w) z96))
    let y67 : v.l 7 := obtainBit (fun w => c1116 z24 z211 z21 z14 z17 z25 z192 z6 z199 (fun w => c684 w z11) z193 z23 z231 z4 z2 y61 z96 w y97)
    c782 z192 (fun w => c455 w y37) z193 (fun w => c460 w (obtainBit (fun w => c331 y67 w y97))) z2 (fun w => c653 w y61) (fun w => c461 w z4) (fun w => c655 w y61) z6 (fun w => c466 w y67) z112 (fun w => c656 w (fun w => c1057 w y97)) (fun w => c776 w z11) z231 z199 z14 (fun w => c473 w (fun w => c1027 w y91 (fun w => c1080 w y91))) z243 (fun w => c541 w z17) (fun w => c480 w z19) z21 (fun w => c668 w y61) (fun w => c482 w z23) (fun w => c670 w y61) z25 (fun w => c487 w y67) (fun w => c489 w y67) (fun w => c671 w (fun w => c1054 w y97))
  have c1136 : v.x 1 28 → v.g 7 → False := fun y13 y97 =>
    let z36 : ¬ v.t 6 := (fun w => c132 w (fun w => c29 w y13))
    let z51 : ¬ v.t 21 := (fun w => c179 w (fun w => c78 y13 w))
    c301 z36 z51 (fun w => c300 z36 z51 w) y97
  have c1138 : ¬ v.g 4 → ¬ v.g 7 → ¬ v.t 11 → ¬ v.x 1 25 → v.g 1 → False := fun z94 z97 z41 z12 y91 =>
    let y27 : v.x 26 7 := obtainBit (fun w => c190 (obtainBit (fun w => c385 z41 w (obtainBit (fun w => c1082 y91 z94 w z12 z97)))) w)
    c322 (obtainBit (fun w => c144 y27 w)) (fun w => c181 w (fun w => c1078 w y91)) z97 (fun w => c1005 (fun w => c885 y27 z94 w) w)
  have c1139 : ¬ v.t 4 → ¬ v.g 7 → ¬ v.t 22 → v.g 4 → False := fun z34 z97 z52 y94 =>
    c141 (obtainBit (fun w => c175 (obtainBit (fun w => c266 z34 w y94)) w)) (fun w => c322 w z52 z97 (fun w => c334 (fun w => c145 w (fun w => c127 w z34)) (fun w => c183 w (fun w => c129 w z34)) w))
  have c1140 : ¬ v.g 8 → ¬ v.x 4 25 → ¬ v.g 9 → v.t 4 → False := fun z98 z14 z99 y34 =>
    let z6 : ¬ v.x 8 4 := (fun w => c1128 w z98 z99)
    c337 (fun w => c145 w z6) (obtainBit (fun w => c184 (obtainBit (fun w => c126 y34 z6 z14 w)) w)) z98 z99
  have c1141 : v.x 10 13 → v.g 1 → False := fun y18 y91 =>
    let z30 : ¬ v.t 0 := (fun w => c110 w (fun w => c3 w y18))
    let z45 : ¬ v.t 15 := (fun w => c167 w (fun w => c98 y18 w))
    c199 z30 z45 (fun w => c198 z30 z45 w) y91
  have c1142 : ¬ v.x 4 25 → ¬ v.x 26 7 → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ v.x 11 7 → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (v.x 21 1 ∧ v.l 1) → ¬ (v.x 6 1 ∧ v.l 1) → ¬ (¬ v.t 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → v.g 1 → ¬ v.l 10 → ¬ v.x 14 1 → ¬ v.x 29 1 → v.x 0 10 → ¬ v.x 1 28 → ¬ v.x 1 25 → False := fun z14 z27 z2 z21 z8 z211 z213 z207 z204 z209 y91 z70 z10 z29 y1 z13 z12 =>
    let y40 : v.t 10 := obtainBit (fun w => c150 y1 w)
    let z152 : ¬ (¬ v.t 10 ∧ v.l 10) := (fun w => c553 w y40)
    let z145 : ¬ (v.x 4 25 ∧ ¬ v.l 25) := (fun w => c536 w z14)
    let z153 : ¬ (¬ v.t 25 ∧ v.l 25) := (fun w => c556 w (fun w => c380 z70 w (obtainBit (fun w => c373 y40 (fun w => c187 w z12 z14) w (fun w => c385 (fun w => c157 w z8) (fun w => c190 w z27) w)))))
    let z159 : ¬ (v.x 10 13 ∧ v.l 10) := (fun w => c567 w (fun w => c3 y1 w))
    let z155 : ¬ (v.x 12 10 ∧ v.l 10) := (fun w => c559 w (fun w => c1 y1 w))
    let z173 : ¬ (v.x 7 10 ∧ ¬ v.l 10) := (fun w => c602 w (fun w => c2 y1 w))
    let z174 : ¬ (v.x 10 22 ∧ ¬ v.l 10) := (fun w => c604 w (fun w => c4 y1 w))
    let z161 : ¬ (v.x 27 10 ∧ v.l 10) := (fun w => c571 w (fun w => c6 y1 w))
    let z61 : ¬ v.l 1 := (fun w => c1015 y1 (fun w => c534 w z12) z8 z10 z2 z29 z21 z145 z27 z153 z152 z159 z155 z173 z174 z161 z13 z70 w y91)
    c696 z204 z152 (fun w => c677 w (fun w => c227 z61 w y91)) z153 (fun w => c558 w z70) z2 (fun w => c679 w z61) z207 z8 z155 (fun w => c682 w z10) z209 (fun w => c660 w z12) (fun w => c686 w z13) z145 z173 z211 z159 z174 (fun w => c569 w (fun w => c5 y1 w)) z21 (fun w => c691 w z61) z213 z27 z161 (fun w => c694 w z29)
  have c1143 : ¬ v.g 7 → v.g 1 → ¬ v.x 2 13 → ¬ v.x 11 7 → ¬ v.l 13 → False := fun z97 y91 z2 z8 z73 =>
    let z19 : ¬ v.x 10 22 := (fun w => c1078 w y91)
    let z52 : ¬ v.t 22 := (fun w => c181 w z19)
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z12 : ¬ v.x 1 25 := (fun w => c1029 w z8 z73)
    let y94 : v.g 4 := obtainBit (fun w => c1138 w z97 z41 z12 y91)
    let y34 : v.t 4 := obtainBit (fun w => c1139 w z97 z52 y94)
    let y40 : v.t 10 := obtainBit (fun w => c1077 w y91)
    let z152 : ¬ (¬ v.t 10 ∧ v.l 10) := (fun w => c553 w y40)
    let y31 : v.t 1 := obtainBit (fun w => c1065 w y94)
    let z29 : ¬ v.x 29 1 := (fun w => c1092 w y94)
    let z21 : ¬ v.x 17 13 := (fun w => c1062 w z12 z73)
    let z16 : ¬ v.x 7 16 := (fun w => c170 w (fun w => c223 y31 w y91 (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w)))
    let z70 : ¬ v.l 10 := (fun w => c1134 w z2 z8 z73)
    let z18 : ¬ v.x 10 13 := (fun w => c1141 w y91)
    let z43 : ¬ v.t 13 := (fun w => c161 w z2 z18 z21)
    let z103 : ¬ v.g 13 := (fun w => c987 w z12 z73 z18)
    let z27 : ¬ v.x 26 7 := (fun w => c1075 y34 w (fun w => c733 w z12) z2 z43 (fun w => c739 w z12) z97 z103 z21)
    let z211 : ¬ (v.x 7 16 ∧ v.l 16) := (fun w => c688 w z16)
    let z90 : ¬ v.g 0 := (fun w => c1080 w y91)
    let z173 : ¬ (v.x 7 10 ∧ ¬ v.l 10) := (fun w => c602 w (fun w => c1027 w y91 z90))
    let z204 : ¬ (¬ v.t 1 ∧ v.l 1) := (fun w => c674 w y31)
    let z174 : ¬ (v.x 10 22 ∧ ¬ v.l 10) := (fun w => c604 w z19)
    let y1 : v.x 0 10 := obtainBit (fun w => c1038 z21 z2 (fun w => c665 w z16) (fun w => c598 w z70) z8 z27 (fun w => c648 w y31) (fun w => c599 w z19) y91 w z211 z173 z204 z174 z90 z52 z12 z97)
    let z10 : ¬ v.x 14 1 := (fun w => c1035 w y94)
    let z24 : ¬ v.x 21 1 := (fun w => c898 w y94)
    let z5 : ¬ v.x 6 1 := (fun w => c902 w y94)
    let z11 : ¬ v.x 1 7 := (fun w => c1095 w y94)
    let z59 : ¬ v.t 29 := (fun w => c196 w z29)
    let z13 : ¬ v.x 1 28 := (fun w => c195 w (fun w => c422 z43 w z103 (fun w => c436 (fun w => c165 w z10) z59 w)))
    let y14 : v.x 4 25 := obtainBit (fun w => c1142 w z27 z2 z21 z8 z211 (fun w => c692 w z24) (fun w => c680 w z5) z204 (fun w => c684 w z11) y91 z70 z10 z29 y1 z13 z12)
    let y55 : v.t 25 := obtainBit (fun w => c189 y14 w)
    let z101 : ¬ v.g 11 := (fun w => c385 z41 (fun w => c190 w z27) w)
    let y85 : v.l 25 := obtainBit (fun w => c378 z70 w (fun w => c376 y40 y55 w z101))
    let z153 : ¬ (¬ v.t 25 ∧ v.l 25) := (fun w => c555 w y55)
    let z159 : ¬ (v.x 10 13 ∧ v.l 10) := (fun w => c567 w z18)
    let z155 : ¬ (v.x 12 10 ∧ v.l 10) := (fun w => c560 w z70)
    let z161 : ¬ (v.x 27 10 ∧ v.l 10) := (fun w => c572 w z70)
    let z64 : ¬ v.l 4 := (fun w => c1097 y91 y31 w z2 (fun w => c694 w z29) (fun w => c1015 y1 (fun w => c534 w z12) z8 z10 z2 z29 z21 (fun w => c537 w y85) z27 z153 z152 z159 z155 z173 z174 z161 z13 z70 w y91) z43 z103 z59 z21 z101 z12 z97)
    let z79 : ¬ v.l 19 := (fun w => c278 z64 w y94)
    c606 (fun w => c491 w y34) z152 (fun w => c496 w z79) z153 (fun w => c558 w z70) z5 (fun w => c463 w (fun w => c33 w y14)) z8 z155 z11 (fun w => c561 w z12) (fun w => c596 w z64 y85) z173 z16 (fun w => c592 w z79) z159 z174 (fun w => c570 w z70) z24 (fun w => c484 w (fun w => c80 y14 w)) z27 z161
  have c1144 : v.x 4 25 → v.g 1 → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ v.x 11 7 → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ v.l 10 → v.g 7 → ¬ (v.x 1 25 ∧ (v.l 1 ↔ v.l 25)) → ¬ (v.x 1 25 ∧ v.l 25) → False := fun y14 y91 z2 z21 z8 z144 z70 y97 z198 z156 =>
    let z204 : ¬ (¬ v.t 1 ∧ v.l 1) := (fun w => c674 w (obtainBit (fun w => c1121 w y97)))
    let z152 : ¬ (¬ v.t 10 ∧ v.l 10) := (fun w => c554 w z70)
    let z29 : ¬ v.x 29 1 := (fun w => c1054 w y97)
    let z10 : ¬ v.x 14 1 := (fun w => c1057 w y97)
    let z94 : ¬ v.g 4 := (fun w => c1113 w y97)
    let y34 : v.t 4 := obtainBit (fun w => c128 y14 w)
    let z27 : ¬ v.x 26 7 := (fun w => c885 w z94 y34)
    let z90 : ¬ v.g 0 := (fun w => c1080 w y91)
    let z173 : ¬ (v.x 7 10 ∧ ¬ v.l 10) := (fun w => c602 w (fun w => c1027 w y91 z90))
    let z174 : ¬ (v.x 10 22 ∧ ¬ v.l 10) := (fun w => c604 w (fun w => c1078 w y91))
    let z211 : ¬ (v.x 7 16 ∧ v.l 16) := (fun w => c688 w (fun w => c883 w z94 y34))
    let z39 : ¬ v.t 9 := (fun w => c147 w (fun w => c991 w y34 z94))
    let y55 : v.t 25 := obtainBit (fun w => c189 y14 w)
    let z38 : ¬ v.t 8 := (fun w => c145 w (fun w => c33 w y14))
    let z53 : ¬ v.t 23 := (fun w => c183 w (fun w => c80 y14 w))
    let z145 : ¬ (v.x 4 25 ∧ ¬ v.l 25) := (fun w => c537 w (obtainBit (fun w => c378 z70 w (fun w => c352 z39 (fun w => c868 w z39 y55 (obtainBit (fun w => c1077 w y91))) (fun w => c335 z38 z53 (fun w => c334 z38 z53 w) w) w))))
    let z153 : ¬ (¬ v.t 25 ∧ v.l 25) := (fun w => c555 w y55)
    let z159 : ¬ (v.x 10 13 ∧ v.l 10) := (fun w => c568 w z70)
    let z155 : ¬ (v.x 12 10 ∧ v.l 10) := (fun w => c560 w z70)
    let z161 : ¬ (v.x 27 10 ∧ v.l 10) := (fun w => c572 w z70)
    let z13 : ¬ v.x 1 28 := (fun w => c1136 w y97)
    let z61 : ¬ v.l 1 := (fun w => c1015 (obtainBit (fun w => c1053 z29 z10 z8 y91 z27 z173 z144 z174 z90 z198 z211 z204 (fun w => c600 w z70) (fun w => c598 w z70) w z156 y97)) z144 z8 z10 z2 z29 z21 z145 z27 z153 z152 z159 z155 z173 z174 z161 z13 z70 w y91)
    c696 z204 z152 (fun w => c677 w (fun w => c227 z61 w y91)) z153 (fun w => c558 w z70) z2 (fun w => c679 w z61) (fun w => c681 w z61) z8 z155 (fun w => c682 w z10) (fun w => c685 w z61) z198 (fun w => c686 w z13) z145 z173 z211 z159 z174 (fun w => c570 w z70) z21 (fun w => c691 w z61) (fun w => c693 w z61) z27 z161 (fun w => c694 w z29)
  have c1145 : v.g 1 → ¬ v.x 2 13 → ¬ v.x 11 7 → ¬ v.l 13 → False := fun y91 z2 z8 z73 =>
    let y97 : v.g 7 := obtainBit (fun w => c1143 w y91 z2 z8 z73)
    let z13 : ¬ v.x 1 28 := (fun w => c1136 w y97)
    let z12 : ¬ v.x 1 25 := (fun w => c1029 w z8 z73)
    let z21 : ¬ v.x 17 13 := (fun w => c1062 w z12 z73)
    let z14 : ¬ v.x 4 25 := (fun w => c1144 w y91 z2 z21 z8 (fun w => c534 w z12) (fun w => c1134 w z2 z8 z73) y97 (fun w => c660 w z12) (fun w => c561 w z12))
    let z55 : ¬ v.t 25 := (fun w => c187 w z12 z14)
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let y40 : v.t 10 := obtainBit (fun w => c1077 w y91)
    let z16 : ¬ v.x 7 16 := (fun w => c843 w z55 y40 z41 (fun w => c866 y40 w))
    c1135 (fun w => c663 w z13) (fun w => c686 w z13) z2 z21 (fun w => c648 w (obtainBit (fun w => c1121 w y97))) (fun w => c467 w z8) z14 (fun w => c739 w z12) y97 (fun w => c1123 w z55 z41 y40) (fun w => c688 w z16) y91 (fun w => c733 w z12) (fun w => c779 w z16) (fun w => c505 w z8)
  have c1146 : ¬ v.x 24 7 → ¬ (v.x 10 22 ∧ v.l 22) → ¬ (¬ v.t 7 ∧ ¬ v.l 7) → ¬ (v.x 11 7 ∧ v.l 7) → ¬ v.x 23 4 → ¬ (v.x 26 7 ∧ v.l 7) → ¬ (v.x 1 7 ∧ v.l 7) → ¬ (v.x 7 10 ∧ v.l 7) → ¬ (v.x 7 16 ∧ v.l 7) → ¬ (v.x 7 19 ∧ v.l 7) → ¬ (v.x 5 7 ∧ v.l 7) → ¬ v.x 8 4 → ¬ (¬ v.t 22 ∧ ¬ v.l 22) → ¬ (v.x 20 7 ∧ v.l 7) → v.l 7 → ¬ v.g 9 → ¬ v.l 10 → v.g 10 → False := fun z26 z135 z106 z130 z25 z139 z131 z133 z134 z147 z109 z6 z108 z119 y67 z99 z70 y100 =>
    let y39 : v.t 9 := obtainBit (fun w => c352 w (fun w => c185 w z26) z99 y100)
    let z69 : ¬ v.l 9 := (fun w => c366 y100 w y39 z70)
    c803 (obtainBit (fun w => c810 z106 (fun w => c800 w y39) z108 w z109 z6 (fun w => c806 w z69 y67) z130 z131 z133 z134 z147 z135 z119 z25 (fun w => c807 w z26) z139)) (obtainBit (fun w => c361 z69 w z99))
  have c1147 : v.l 7 → ¬ v.x 23 4 → ¬ (v.x 11 7 ∧ v.l 7) → ¬ v.g 7 → ¬ (v.x 26 7 ∧ v.l 7) → ¬ (v.x 1 7 ∧ v.l 7) → ¬ (v.x 7 10 ∧ v.l 7) → ¬ (v.x 7 16 ∧ v.l 7) → ¬ (v.x 7 19 ∧ v.l 7) → ¬ (v.x 5 7 ∧ v.l 7) → ¬ v.x 8 4 → ¬ (¬ v.t 22 ∧ ¬ v.l 22) → ¬ (v.x 20 7 ∧ v.l 7) → ¬ v.g 9 → ¬ v.l 10 → v.g 10 → False := fun y67 z25 z130 z97 z139 z131 z133 z134 z147 z109 z6 z108 z119 z99 z70 y100 =>
    let z106 : ¬ (¬ v.t 7 ∧ ¬ v.l 7) := (fun w => c456 w y67)
    let z135 : ¬ (v.x 10 22 ∧ v.l 22) := (fun w => c516 w (fun w => c333 y67 w z97))
    let y26 : v.x 24 7 := obtainBit (fun w => c1146 w z135 z106 z130 z25 z139 z131 z133 z134 z147 z109 z6 z108 z119 y67 z99 z70 y100)
    let z7 : ¬ v.x 9 7 := (fun w => c41 w y26)
    let y69 : v.l 9 := obtainBit (fun w => c360 y100 w (fun w => c147 w z7) z70)
    c810 z106 (fun w => c801 w y69) z108 (fun w => c802 w (obtainBit (fun w => c186 y26 w))) z109 z6 (fun w => c804 w z7) z130 z131 z133 z134 z147 z135 z119 z25 (fun w => c809 w (fun w => c367 y69 w z99) y67) z139
  have c1148 : ¬ v.x 26 7 → ¬ (v.x 1 7 ∧ ¬ v.l 7) → ¬ (v.x 11 7 ∧ ¬ v.l 7) → ¬ (v.x 4 25 ∧ v.l 25) → ¬ v.l 10 → ¬ v.g 7 → ¬ (v.x 11 7 ∧ v.l 7) → ¬ (v.x 1 7 ∧ v.l 7) → ¬ v.g 6 → ¬ v.g 4 → ¬ v.t 25 → v.t 10 → ¬ v.x 1 25 → ¬ v.t 11 → False := fun z27 z113 z112 z157 z70 z97 z130 z131 z96 z94 z55 y40 z12 z41 =>
    let z101 : ¬ v.g 11 := (fun w => c385 z41 (fun w => c190 w z27) w)
    let y37 : v.t 7 := obtainBit (fun w => c1081 w y40 z101 z12 z94)
    let z34 : ¬ v.t 4 := (fun w => c990 y40 z55 z101 w z94)
    let z98 : ¬ v.g 8 := (fun w => c1005 z34 w)
    let y52 : v.t 22 := obtainBit (fun w => c322 y37 w z97 z98)
    let y100 : v.g 10 := obtainBit (fun w => c373 y40 z55 w z101)
    let z4 : ¬ v.x 5 7 := (fun w => c1123 w z55 z41 y40)
    let z99 : ¬ v.g 9 := (fun w => c866 y40 w)
    let z6 : ¬ v.x 8 4 := (fun w => c1128 w z98 z99)
    let z25 : ¬ v.x 23 4 := (fun w => c129 w z34)
    let z15 : ¬ v.x 7 10 := (fun w => c84 w (obtainBit (fun w => c181 y52 w)))
    let z16 : ¬ v.x 7 16 := (fun w => c843 w z55 y40 z41 z99)
    let z17 : ¬ v.x 7 19 := (fun w => c914 w z94 z34)
    let z23 : ¬ v.x 20 7 := (fun w => c178 w (fun w => c286 (fun w => c130 w z4) w (fun w => c267 z34 (fun w => c175 w z17) z94 w) z96))
    let z67 : ¬ v.l 7 := (fun w => c1147 w z25 z130 z97 (fun w => c523 w z27) z131 (fun w => c511 w z15) (fun w => c513 w z16) (fun w => c541 w z17) (fun w => c461 w z4) z6 (fun w => c459 w y52) (fun w => c482 w z23) z99 z70 y100)
    c573 (fun w => c493 w y37) (fun w => c553 w y40) (fun w => c497 w y52) (fun w => c556 w (fun w => c380 z70 w y100)) (fun w => c558 w z70) (fun w => c499 w z4) z6 (fun w => c504 w z67) z112 (fun w => c560 w z70) z113 (fun w => c561 w z12) z157 (fun w => c538 w z15) (fun w => c475 w z16) (fun w => c565 w z17) (fun w => c568 w z70) (fun w => c547 w z70 (obtainBit (fun w => c327 z67 w z97))) (fun w => c570 w z70) (fun w => c517 w z23) z25 (fun w => c522 w z67) (fun w => c488 w z27) (fun w => c572 w z70)
  have c1149 : v.t 10 → ¬ v.x 4 25 → ¬ v.x 1 25 → ¬ (v.x 11 7 ∧ (v.l 11 ↔ v.l 7)) → ¬ v.l 10 → ¬ (v.x 11 7 ∧ ¬ v.l 7) → ¬ (v.x 11 7 ∧ v.l 7) → ¬ v.t 11 → ¬ v.g 1 → ¬ v.g 2 → False := fun y40 z14 z12 z258 z70 z112 z130 z41 z91 z92 =>
    let z55 : ¬ v.t 25 := (fun w => c187 w z12 z14)
    let z99 : ¬ v.g 9 := (fun w => c866 y40 w)
    let z16 : ¬ v.x 7 16 := (fun w => c843 w z55 y40 z41 z99)
    let z31 : ¬ v.t 1 := (fun w => c220 w (fun w => c169 w z16) z91 z92)
    let z11 : ¬ v.x 1 7 := (fun w => c116 w z31)
    let z113 : ¬ (v.x 1 7 ∧ ¬ v.l 7) := (fun w => c469 w z11)
    let z97 : ¬ v.g 7 := (fun w => c1121 z31 w)
    let z94 : ¬ v.g 4 := (fun w => c1065 z31 w)
    let y27 : v.x 26 7 := obtainBit (fun w => c1148 w z113 z112 (fun w => c563 w z14) z70 z97 z130 (fun w => c507 w z11) (fun w => c300 (fun w => c132 w (fun w => c114 w z31)) (fun w => c179 w (fun w => c120 w z31)) w) z94 z55 y40 z12 z41)
    let y37 : v.t 7 := obtainBit (fun w => c144 y27 w)
    let z7 : ¬ v.x 9 7 := (fun w => c42 w y27)
    let z26 : ¬ v.x 24 7 := (fun w => c109 w y27)
    let z100 : ¬ v.g 10 := (fun w => c352 (fun w => c147 w z7) (fun w => c185 w z26) z99 w)
    let y101 : v.g 11 := obtainBit (fun w => c373 y40 z55 z100 w)
    let z71 : ¬ v.l 11 := (fun w => c379 y101 z70 y40 w)
    let z34 : ¬ v.t 4 := (fun w => c885 y27 z94 w)
    let z98 : ¬ v.g 8 := (fun w => c1005 z34 w)
    let y52 : v.t 22 := obtainBit (fun w => c322 y37 w z97 z98)
    let y19 : v.x 10 22 := obtainBit (fun w => c181 y52 w)
    let z1 : ¬ v.x 0 10 := (fun w => c4 w y19)
    let z6 : ¬ v.x 8 4 := (fun w => c1128 w z98 z99)
    let z9 : ¬ v.x 12 10 := (fun w => c52 w y19)
    let z15 : ¬ v.x 7 10 := (fun w => c88 w y27)
    let z18 : ¬ v.x 10 13 := (fun w => c97 w y19)
    let z28 : ¬ v.x 27 10 := (fun w => c102 y19 w)
    let z20 : ¬ v.x 15 10 := (fun w => c101 y19 w)
    let z25 : ¬ v.x 23 4 := (fun w => c129 w z34)
    let y67 : v.l 7 := obtainBit (fun w => c1024 w z70 (fun w => c536 w z14) (fun w => c459 w y52) (fun w => c455 w y37) (fun w => c465 w z7) z97 (fun w => c550 w z28) (fun w => c532 w z9) (fun w => c548 w z20) (fun w => c534 w z12) (fun w => c486 w z26) (fun w => c543 w z18) (fun w => c526 w y40) z25 z6 (fun w => c529 w (obtainBit (fun w => c378 z70 w z100))) (fun w => c530 w z1) (fun w => c538 w z15))
    c831 (fun w => c493 w y37) (fun w => c828 w z71) (fun w => c497 w y52) (fun w => c829 w (obtainBit (fun w => c191 y27 w))) z1 (fun w => c499 w (fun w => c1123 w z55 z41 y40)) z6 (fun w => c503 w z7) z258 z9 z113 z12 z14 (fun w => c511 w z15) (fun w => c475 w z16) (fun w => c565 w (fun w => c96 w y27)) z18 (fun w => c516 w (fun w => c333 y67 w z97)) z20 (fun w => c517 w (fun w => c107 w y27)) z25 (fun w => c521 w z26) (fun w => c825 w (fun w => c397 z71 w y101) y67) z28
  have c1150 : ¬ v.t 4 → ¬ v.g 7 → ¬ v.x 2 13 → ¬ v.x 0 10 → ¬ v.x 10 22 → ¬ v.x 11 7 → ¬ v.x 1 25 → ¬ v.x 12 10 → ¬ v.x 7 10 → ¬ v.x 10 13 → ¬ v.x 15 10 → ¬ v.x 17 13 → ¬ v.x 26 7 → ¬ v.x 27 10 → ¬ v.g 1 → False := fun z34 z97 z2 z1 z19 z8 z12 z9 z15 z18 z20 z21 z27 z28 z91 =>
    let z52 : ¬ v.t 22 := (fun w => c181 w z19)
    let z94 : ¬ v.g 4 := (fun w => c1139 z34 z97 z52 w)
    let z16 : ¬ v.x 7 16 := (fun w => c1004 w z52 z97 z94)
    let z31 : ¬ v.t 1 := (fun w => c220 w (fun w => c169 w z16) z91 (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w))
    let z6 : ¬ v.x 8 4 := (fun w => c127 w z34)
    let z25 : ¬ v.x 23 4 := (fun w => c129 w z34)
    let z37 : ¬ v.t 7 := (fun w => c322 w z52 z97 (fun w => c334 (fun w => c145 w z6) (fun w => c183 w z25) w))
    c0 z1 z2 (fun w => c113 w z31) (fun w => c135 w z37) (fun w => c114 w z31) z6 (fun w => c136 w z37) z8 z9 (fun w => c115 w z31) (fun w => c138 w z37) z12 (fun w => c118 w z31) (fun w => c128 w z34) z15 z16 (fun w => c914 w z94 z34) z18 z19 z20 z21 (fun w => c119 w z31) (fun w => c142 w z37) (fun w => c120 w z31) z25 (fun w => c143 w z37) z27 z28 (fun w => c121 w z31)
  have c1151 : ¬ v.g 8 → v.t 4 → ¬ v.x 4 25 → ¬ v.t 22 → ¬ v.g 7 → False := fun z98 y34 z14 z52 z97 =>
    let z37 : ¬ v.t 7 := (fun w => c322 w z52 z97 z98)
    c351 (fun w => c147 w (fun w => c136 w z37)) (fun w => c185 w (fun w => c143 w z37)) (obtainBit (fun w => c1140 z98 z14 w y34))
  have c1152 : v.g 4 → ¬ (¬ v.t 4 ∧ ¬ v.l 4) → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ v.g 1 → ¬ v.t 11 → ¬ v.t 13 → ¬ v.g 13 → ¬ v.g 11 → False := fun y94 z105 z2 z21 z91 z41 z43 z103 z101 =>
    let y46 : v.t 16 := obtainBit (fun w => c220 (obtainBit (fun w => c1065 w y94)) w z91 (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w))
    let z205 : ¬ (¬ v.t 16 ∧ v.l 16) := (fun w => c676 w y46)
    let z29 : ¬ v.x 29 1 := (fun w => c1092 w y94)
    let z59 : ¬ v.t 29 := (fun w => c196 w z29)
    let z13 : ¬ v.x 1 28 := (fun w => c195 w (fun w => c422 z43 w z103 (fun w => c436 (fun w => c165 w (fun w => c1035 w y94)) z59 w)))
    let z12 : ¬ v.x 1 25 := (fun w => c860 w y94)
    let z61 : ¬ v.l 1 := (fun w => c1110 z91 z105 y94 z21 z2 (fun w => c663 w z13) (fun w => c671 w z29) (fun w => c739 w z12) w z43)
    let z197 : ¬ (v.x 1 7 ∧ ¬ v.l 1) := (fun w => c658 w (fun w => c1095 w y94))
    let z214 : ¬ (v.x 29 1 ∧ ¬ v.l 1) := (fun w => c694 w z29)
    let z200 : ¬ (v.x 7 16 ∧ ¬ v.l 16) := (fun w => c666 w (obtainBit (fun w => c225 z61 w z91)))
    let z229 : ¬ (v.x 1 25 ∧ ¬ v.l 1) := (fun w => c733 w z12)
    c1098 y94 z205 z61 z2 z21 z197 z214 z200 z229 (obtainBit (fun w => c1070 w (fun w => c679 w z61) y94 z21 z229 z2 (fun w => c591 w (fun w => c90 (obtainBit (fun w => c169 y46 w)) w)) z197 z200 z205 (fun w => c686 w z13) (fun w => c691 w z61) z214)) z43 z103 z59
  have c1153 : ¬ v.g 7 → ¬ v.g 13 → ¬ v.g 1 → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ v.x 11 7 → ¬ v.g 11 → ¬ v.x 4 25 → ¬ v.x 0 10 → ¬ v.x 10 22 → ¬ v.x 1 25 → ¬ v.x 12 10 → ¬ v.x 7 10 → ¬ v.x 10 13 → ¬ v.x 15 10 → ¬ v.x 27 10 → False := fun z97 z103 z91 z2 z21 z8 z101 z14 z1 z19 z12 z9 z15 z18 z20 z28 =>
    let z52 : ¬ v.t 22 := (fun w => c181 w z19)
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z27 : ¬ v.x 26 7 := (fun w => c191 w (fun w => c388 z41 w z101 (fun w => c402 (fun w => c159 w z9) (fun w => c192 w z28) w)))
    let y34 : v.t 4 := obtainBit (fun w => c1150 w z97 z2 z1 z19 z8 z12 z9 z15 z18 z20 z21 z27 z28 z91)
    let z105 : ¬ (¬ v.t 4 ∧ ¬ v.l 4) := (fun w => c453 w y34)
    let z94 : ¬ v.g 4 := (fun w => c1152 w z105 z2 z21 z91 z41 (fun w => c161 w z2 z18 z21) z103 z101)
    let z16 : ¬ v.x 7 16 := (fun w => c883 w z94 y34)
    let z31 : ¬ v.t 1 := (fun w => c220 w (fun w => c169 w z16) z91 (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w))
    c1103 (obtainBit (fun w => c318 w z52 z97 (obtainBit (fun w => c1151 w y34 z14 z52 z97)))) z94 z27 (fun w => c509 w z14) z16 z8 (fun w => c116 w z31) (fun w => c114 w z31) (fun w => c120 w z31) z105 (fun w => c187 w z12 z14) z52 z97
  have c1154 : v.g 7 → ¬ v.g 1 → ¬ v.x 17 13 → ¬ (v.x 1 25 ∧ ¬ v.l 1) → ¬ v.x 2 13 → ¬ (v.x 1 25 ∧ v.l 1) → False := fun y97 z91 z21 z229 z2 z231 =>
    let z13 : ¬ v.x 1 28 := (fun w => c1136 w y97)
    c1120 (obtainBit (fun w => c1121 w y97)) z91 z21 (fun w => c686 w z13) z229 y97 z2 (fun w => c663 w z13) z231
  have c1155 : v.x 10 22 → v.x 7 16 → ¬ v.x 17 13 → ¬ (v.x 11 7 ∧ v.l 7) → ¬ v.t 11 → ¬ v.x 2 13 → ¬ v.x 1 25 → ¬ (v.x 11 7 ∧ (v.l 11 ↔ v.l 7)) → ¬ v.l 10 → ¬ (v.x 11 7 ∧ ¬ v.l 7) → False := fun y19 y16 z21 z130 z41 z2 z12 z258 z70 z112 =>
    let z30 : ¬ v.t 0 := (fun w => c110 w (fun w => c4 w y19))
    let z45 : ¬ v.t 15 := (fun w => c167 w (fun w => c101 y19 w))
    let z91 : ¬ v.g 1 := (fun w => c199 z30 z45 (fun w => c198 z30 z45 w) w)
    let y34 : v.t 4 := obtainBit (fun w => c128 (obtainBit (fun w => c1149 (obtainBit (fun w => c154 y19 w)) w z12 z258 z70 z112 z130 z41 z91 (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w))) w)
    let z56 : ¬ v.t 26 := (fun w => c190 w (fun w => c93 y16 w))
    let z101 : ¬ v.g 11 := (fun w => c385 z41 z56 w)
    c1152 (obtainBit (fun w => c271 y34 (fun w => c175 w (fun w => c90 y16 w)) w (fun w => c283 (fun w => c130 w (fun w => c21 w y16)) (fun w => c177 w (fun w => c91 y16 w)) w))) (fun w => c453 w y34) z2 z21 z91 z41 (fun w => c161 w z2 (fun w => c97 w y19) z21) (fun w => c403 (fun w => c159 w (fun w => c52 w y19)) (fun w => c192 w (fun w => c102 y19 w)) (fun w => c386 z41 z56 z101 w) w) z101
  have c1156 : v.x 7 16 → ¬ v.g 1 → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ v.l 10 → ¬ v.x 1 25 → False := fun y16 z91 z2 z21 z70 z12 =>
    let z8 : ¬ v.x 11 7 := (fun w => c45 w y16)
    let z130 : ¬ (v.x 11 7 ∧ v.l 7) := (fun w => c505 w z8)
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z258 : ¬ (v.x 11 7 ∧ (v.l 11 ↔ v.l 7)) := (fun w => c820 w z8)
    let z112 : ¬ (v.x 11 7 ∧ ¬ v.l 7) := (fun w => c467 w z8)
    let z52 : ¬ v.t 22 := (fun w => c181 w (fun w => c1155 w y16 z21 z130 z41 z2 z12 z258 z70 z112))
    let z97 : ¬ v.g 7 := (fun w => c1154 w z91 z21 (fun w => c733 w z12) z2 (fun w => c739 w z12))
    let y98 : v.g 8 := obtainBit (fun w => c322 (obtainBit (fun w => c140 y16 w)) z52 z97 w)
    let z40 : ¬ v.t 10 := (fun w => c1149 w (fun w => c850 w y98) z12 z258 z70 z112 z130 z41 z91 (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w))
    let z56 : ¬ v.t 26 := (fun w => c190 w (fun w => c93 y16 w))
    let z101 : ¬ v.g 11 := (fun w => c385 z41 z56 w)
    c1152 (obtainBit (fun w => c1004 y16 z52 z97 w)) (fun w => c453 w (obtainBit (fun w => c1005 w y98))) z2 z21 z91 z41 (fun w => c161 w z2 (fun w => c153 w z40) z21) (fun w => c403 (fun w => c159 w (fun w => c151 w z40)) (fun w => c192 w (fun w => c156 w z40)) (fun w => c386 z41 z56 z101 w) w) z101
  have c1157 : ¬ v.x 4 25 → ¬ v.g 13 → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ v.x 11 7 → ¬ v.g 1 → ¬ v.x 1 25 → ¬ v.l 10 → False := fun z14 z103 z2 z21 z8 z91 z12 z70 =>
    let z40 : ¬ v.t 10 := (fun w => c1149 w z14 z12 (fun w => c820 w z8) z70 (fun w => c467 w z8) (fun w => c505 w z8) (fun w => c157 w z8) z91 (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w))
    let z55 : ¬ v.t 25 := (fun w => c187 w z12 z14)
    c1153 (fun w => c1154 w z91 z21 (fun w => c733 w z12) z2 (fun w => c739 w z12)) z103 z91 z2 z21 z8 (fun w => c369 z40 z55 (fun w => c368 z40 z55 w) w) z14 (fun w => c150 w z40) (fun w => c154 w z40) z12 (fun w => c151 w z40) (fun w => c152 w z40) (fun w => c153 w z40) (fun w => c155 w z40) (fun w => c156 w z40)
  have c1158 : ¬ (v.x 4 25 ∧ ¬ v.l 4) → ¬ (v.x 7 19 ∧ ¬ v.l 19) → ¬ v.x 7 16 → ¬ v.x 21 1 → ¬ (¬ v.t 4 ∧ ¬ v.l 4) → ¬ v.x 26 7 → ¬ v.x 11 7 → ¬ (v.x 23 4 ∧ ¬ v.l 4) → ¬ (v.x 27 10 ∧ ¬ v.l 10) → ¬ (v.x 12 10 ∧ ¬ v.l 10) → ¬ (¬ v.t 10 ∧ ¬ v.l 10) → ¬ (¬ v.t 25 ∧ ¬ v.l 25) → ¬ (v.x 8 4 ∧ ¬ v.l 4) → ¬ v.x 6 1 → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ (v.x 0 10 ∧ ¬ v.l 10) → ¬ v.x 1 7 → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 10 22 ∧ v.l 10) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (v.x 15 10 ∧ ¬ v.l 10) → v.l 25 → ¬ (¬ v.t 4 ∧ v.l 4) → ¬ (¬ v.t 7 ∧ v.l 7) → ¬ (v.x 7 10 ∧ v.l 7) → ¬ (v.x 24 7 ∧ v.l 7) → ¬ (v.x 9 7 ∧ v.l 7) → v.l 7 → ¬ v.g 4 → ¬ v.l 22 → ¬ (v.x 7 19 ∧ (v.l 7 ↔ v.l 19)) → False := fun z132 z165 z16 z24 z105 z27 z8 z137 z151 z143 z140 z141 z128 z5 z148 z142 z11 z144 z172 z171 z150 y85 z123 z124 z133 z138 z129 y67 z94 z82 z117 =>
    let z64 : ¬ v.l 4 := (fun w => c880 w z133 z24 z124 z129 (fun w => c505 w z8) (fun w => c507 w z11) z132 z123 (fun w => c513 w z16) (fun w => c516 w z82) z5 z138 (fun w => c523 w z27) y67 z94)
    c601 z105 z140 (fun w => c458 w (obtainBit (fun w => c276 z64 w z94))) z141 z142 z5 z128 z8 z143 z11 z144 (fun w => c596 w z64 y85) z171 z16 z165 z148 z172 z150 z24 z137 z27 z151
  have c1159 : ¬ v.x 7 19 → ¬ (¬ v.t 4 ∧ ¬ v.l 4) → ¬ v.x 7 16 → ¬ v.x 21 1 → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ v.x 26 7 → ¬ v.x 11 7 → ¬ (v.x 23 4 ∧ ¬ v.l 4) → ¬ (v.x 27 10 ∧ ¬ v.l 10) → ¬ (v.x 12 10 ∧ ¬ v.l 10) → ¬ (¬ v.t 10 ∧ ¬ v.l 10) → ¬ (¬ v.t 25 ∧ ¬ v.l 25) → ¬ (v.x 8 4 ∧ ¬ v.l 4) → ¬ v.x 6 1 → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ (v.x 0 10 ∧ ¬ v.l 10) → ¬ v.x 1 7 → ¬ (v.x 10 22 ∧ v.l 10) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (v.x 15 10 ∧ ¬ v.l 10) → ¬ v.g 4 → v.l 25 → ¬ (¬ v.t 4 ∧ v.l 4) → ¬ (¬ v.t 7 ∧ v.l 7) → ¬ (v.x 7 10 ∧ v.l 7) → ¬ (v.x 24 7 ∧ v.l 7) → ¬ (v.x 9 7 ∧ v.l 7) → v.l 7 → ¬ v.l 22 → False := fun z17 z105 z16 z24 z144 z27 z8 z137 z151 z143 z140 z141 z128 z5 z148 z142 z11 z172 z171 z150 z94 y85 z123 z124 z133 z138 z129 y67 z82 =>
    let z165 : ¬ (v.x 7 19 ∧ ¬ v.l 19) := (fun w => c581 w z17)
    let z64 : ¬ v.l 4 := (fun w => c510 (obtainBit (fun w => c1158 w z165 z16 z24 z105 z27 z8 z137 z151 z143 z140 z141 z128 z5 z148 z142 z11 z144 z172 z171 z150 y85 z123 z124 z133 z138 z129 y67 z94 z82 (fun w => c477 w z17))) w)
    c458 (obtainBit (fun w => c601 z105 z140 w z141 z142 z5 z128 z8 z143 z11 z144 (fun w => c596 w z64 y85) z171 z16 z165 z148 z172 z150 z24 z137 z27 z151)) (obtainBit (fun w => c276 z64 w z94))
  have c1160 : ¬ v.l 4 → ¬ (¬ v.t 4 ∧ ¬ v.l 4) → ¬ v.x 7 16 → ¬ v.x 21 1 → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ v.x 26 7 → ¬ v.x 11 7 → ¬ (v.x 23 4 ∧ ¬ v.l 4) → ¬ (v.x 27 10 ∧ ¬ v.l 10) → ¬ (v.x 12 10 ∧ ¬ v.l 10) → ¬ (¬ v.t 10 ∧ ¬ v.l 10) → ¬ (¬ v.t 25 ∧ ¬ v.l 25) → ¬ (v.x 8 4 ∧ ¬ v.l 4) → ¬ v.x 6 1 → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ (v.x 0 10 ∧ ¬ v.l 10) → ¬ v.x 1 7 → ¬ (¬ v.t 19 ∧ ¬ v.l 19) → ¬ (v.x 10 22 ∧ v.l 10) → ¬ (v.x 7 10 ∧ v.l 10) → ¬ (v.x 15 10 ∧ ¬ v.l 10) → ¬ v.g 4 → v.l 25 → False := fun z64 z105 z16 z24 z144 z27 z8 z137 z151 z143 z140 z141 z128 z5 z148 z142 z11 z107 z172 z171 z150 z94 y85 =>
    c601 z105 z140 z107 z141 z142 z5 z128 z8 z143 z11 z144 (fun w => c596 w z64 y85) z171 z16 (fun w => c582 w (obtainBit (fun w => c276 z64 w z94))) z148 z172 z150 z24 z137 z27 z151
  have c1161 : ¬ v.g 13 → ¬ v.l 10 → ¬ v.x 11 7 → ¬ v.x 2 13 → ¬ v.x 17 13 → ¬ v.g 1 → ¬ v.x 1 25 → False := fun z103 z70 z8 z2 z21 z91 z12 =>
    let y14 : v.x 4 25 := obtainBit (fun w => c1157 w z103 z2 z21 z8 z91 z12 z70)
    let y34 : v.t 4 := obtainBit (fun w => c128 y14 w)
    let z123 : ¬ (¬ v.t 4 ∧ v.l 4) := (fun w => c491 w y34)
    let z97 : ¬ v.g 7 := (fun w => c1154 w z91 z21 (fun w => c733 w z12) z2 (fun w => c739 w z12))
    let z16 : ¬ v.x 7 16 := (fun w => c1156 w z91 z2 z21 z70 z12)
    let z31 : ¬ v.t 1 := (fun w => c220 w (fun w => c169 w z16) z91 (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w))
    let z94 : ¬ v.g 4 := (fun w => c1065 z31 w)
    let y52 : v.t 22 := obtainBit (fun w => c1102 y14 w z97 z94)
    let z6 : ¬ v.x 8 4 := (fun w => c33 w y14)
    let z38 : ¬ v.t 8 := (fun w => c145 w z6)
    let z25 : ¬ v.x 23 4 := (fun w => c80 y14 w)
    let z53 : ¬ v.t 23 := (fun w => c183 w z25)
    let z98 : ¬ v.g 8 := (fun w => c334 z38 z53 w)
    let y37 : v.t 7 := obtainBit (fun w => c320 w y52 z97 z98)
    let z124 : ¬ (¬ v.t 7 ∧ v.l 7) := (fun w => c493 w y37)
    let z105 : ¬ (¬ v.t 4 ∧ ¬ v.l 4) := (fun w => c453 w y34)
    let z24 : ¬ v.x 21 1 := (fun w => c120 w z31)
    let z144 : ¬ (v.x 1 25 ∧ ¬ v.l 25) := (fun w => c534 w z12)
    let z27 : ¬ v.x 26 7 := (fun w => c885 w z94 y34)
    let z137 : ¬ (v.x 23 4 ∧ ¬ v.l 4) := (fun w => c519 w z25)
    let y19 : v.x 10 22 := obtainBit (fun w => c181 y52 w)
    let z151 : ¬ (v.x 27 10 ∧ ¬ v.l 10) := (fun w => c550 w (fun w => c102 y19 w))
    let z143 : ¬ (v.x 12 10 ∧ ¬ v.l 10) := (fun w => c532 w (fun w => c52 w y19))
    let y40 : v.t 10 := obtainBit (fun w => c154 y19 w)
    let z140 : ¬ (¬ v.t 10 ∧ ¬ v.l 10) := (fun w => c526 w y40)
    let y55 : v.t 25 := obtainBit (fun w => c189 y14 w)
    let z141 : ¬ (¬ v.t 25 ∧ ¬ v.l 25) := (fun w => c528 w y55)
    let z128 : ¬ (v.x 8 4 ∧ ¬ v.l 4) := (fun w => c501 w z6)
    let z5 : ¬ v.x 6 1 := (fun w => c114 w z31)
    let z148 : ¬ (v.x 10 13 ∧ ¬ v.l 10) := (fun w => c543 w (fun w => c97 w y19))
    let z142 : ¬ (v.x 0 10 ∧ ¬ v.l 10) := (fun w => c530 w (fun w => c4 w y19))
    let z11 : ¬ v.x 1 7 := (fun w => c116 w z31)
    let z172 : ¬ (v.x 10 22 ∧ v.l 10) := (fun w => c600 w z70)
    let z171 : ¬ (v.x 7 10 ∧ v.l 10) := (fun w => c598 w z70)
    let z150 : ¬ (v.x 15 10 ∧ ¬ v.l 10) := (fun w => c548 w (fun w => c101 y19 w))
    let z7 : ¬ v.x 9 7 := (fun w => c991 w y34 z94)
    let z39 : ¬ v.t 9 := (fun w => c147 w z7)
    let z54 : ¬ v.t 24 := (fun w => c868 w z39 y55 y40)
    let y85 : v.l 25 := obtainBit (fun w => c378 z70 w (fun w => c352 z39 z54 (fun w => c335 z38 z53 z98 w) w))
    let z15 : ¬ v.x 7 10 := (fun w => c84 w y19)
    let z133 : ¬ (v.x 7 10 ∧ v.l 7) := (fun w => c511 w z15)
    let z26 : ¬ v.x 24 7 := (fun w => c186 w z54)
    let z138 : ¬ (v.x 24 7 ∧ v.l 7) := (fun w => c521 w z26)
    let z129 : ¬ (v.x 9 7 ∧ v.l 7) := (fun w => c503 w z7)
    let y67 : v.l 7 := obtainBit (fun w => c1024 w z70 (fun w => c537 w y85) (fun w => c459 w y52) (fun w => c455 w y37) (fun w => c465 w z7) z97 z151 z143 z150 z144 (fun w => c486 w z26) z148 z140 z25 z6 z141 z142 (fun w => c538 w z15))
    let z82 : ¬ v.l 22 := (fun w => c333 y67 w z97)
    let y49 : v.t 19 := obtainBit (fun w => c176 (obtainBit (fun w => c1159 w z105 z16 z24 z144 z27 z8 z137 z151 z143 z140 z141 z128 z5 z148 z142 z11 z172 z171 z150 z94 y85 z123 z124 z133 z138 z129 y67 z82)) w)
    let y64 : v.l 4 := obtainBit (fun w => c1160 w z105 z16 z24 z144 z27 z8 z137 z151 z143 z140 z141 z128 z5 z148 z142 z11 (fun w => c457 w y49) z172 z171 z150 z94 y85)
    c525 z123 z124 (fun w => c495 w y49) (fun w => c497 w y52) (fun w => c500 w y67) z5 z128 z129 (fun w => c505 w z8) (fun w => c507 w z11) (fun w => c510 w y64) z133 (fun w => c513 w z16) (fun w => c478 w y67 (fun w => c282 y64 w z94)) (fun w => c516 w z82) (fun w => c518 w y67) z24 z137 z138 (fun w => c523 w z27)
  have c1162 : ¬ v.x 2 13 → ¬ v.x 11 7 → ¬ v.l 13 → False := fun z2 z8 z73 =>
    let z12 : ¬ v.x 1 25 := (fun w => c1029 w z8 z73)
    let y103 : v.g 13 := obtainBit (fun w => c1161 w (fun w => c1134 w z2 z8 z73) z8 z2 (fun w => c1062 w z12 z73) (fun w => c1145 w z2 z8 z73) z12)
    let y18 : v.x 10 13 := obtainBit (fun w => c987 y103 z12 z73 w)
    let z42 : ¬ v.t 12 := (fun w => c159 w (fun w => c51 w y18))
    let z57 : ¬ v.t 27 := (fun w => c192 w (fun w => c100 y18 w))
    c403 z42 z57 (fun w => c402 z42 z57 w) y103
  have c1163 : v.l 7 → ¬ (v.x 1 7 ∧ v.l 7) → ¬ (¬ v.t 4 ∧ v.l 4) → ¬ (v.x 11 7 ∧ v.l 7) → ¬ (v.x 7 16 ∧ v.l 7) → ¬ (¬ v.t 7 ∧ v.l 7) → ¬ (v.x 7 10 ∧ v.l 7) → ¬ (v.x 24 7 ∧ v.l 7) → v.l 4 → ¬ v.x 21 1 → ¬ (v.x 9 7 ∧ v.l 7) → ¬ v.x 6 1 → ¬ (v.x 26 7 ∧ v.l 7) → ¬ v.g 4 → ¬ v.g 7 → False := fun y67 z131 z123 z130 z134 z124 z133 z138 y64 z24 z129 z5 z139 z94 z97 =>
    let z79 : ¬ v.l 19 := (fun w => c282 y64 w z94)
    let z82 : ¬ v.l 22 := (fun w => c333 y67 w z97)
    c525 z123 z124 (fun w => c496 w z79) (fun w => c498 w z82) (fun w => c500 w y67) z5 (fun w => c502 w y64) z129 z130 z131 (fun w => c510 w y64) z133 z134 (fun w => c478 w y67 z79) (fun w => c516 w z82) (fun w => c518 w y67) z24 (fun w => c520 w y64) z138 z139
  have c1164 : ¬ v.l 10 → ¬ v.l 7 → ¬ (¬ v.t 22 ∧ ¬ v.l 22) → ¬ v.g 7 → ¬ (¬ v.t 7 ∧ ¬ v.l 7) → ¬ (v.x 27 10 ∧ ¬ v.l 10) → ¬ (v.x 24 7 ∧ ¬ v.l 7) → ¬ (v.x 12 10 ∧ ¬ v.l 10) → ¬ (v.x 15 10 ∧ ¬ v.l 10) → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 9 7 ∧ ¬ v.l 7) → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ (¬ v.t 10 ∧ ¬ v.l 10) → ¬ v.x 23 4 → ¬ v.x 8 4 → ¬ (¬ v.t 25 ∧ ¬ v.l 25) → ¬ (v.x 0 10 ∧ ¬ v.l 10) → ¬ (v.x 7 10 ∧ (v.l 7 ↔ v.l 10)) → ¬ v.g 10 → False := fun z70 z67 z108 z97 z106 z151 z121 z143 z150 z144 z111 z148 z140 z25 z6 z141 z142 z146 z100 =>
    c552 z106 z140 z108 z141 z142 (fun w => c462 w z67) z6 z111 (fun w => c506 w z67) z143 (fun w => c508 w z67) z144 (fun w => c537 w (obtainBit (fun w => c378 z70 w z100))) z146 (fun w => c514 w z67) (fun w => c542 w z67) z148 (fun w => c547 w z70 (obtainBit (fun w => c327 z67 w z97))) z150 (fun w => c483 w z67) z25 z121 (fun w => c524 w z67) z151
  have c1165 : ¬ v.x 1 7 → v.l 4 → ¬ (¬ v.t 4 ∧ v.l 4) → ¬ v.x 26 7 → ¬ v.x 7 16 → ¬ (¬ v.t 25 ∧ v.l 25) → ¬ v.x 11 7 → ¬ (¬ v.t 10 ∧ v.l 10) → ¬ (v.x 27 10 ∧ v.l 10) → ¬ (v.x 1 25 ∧ v.l 25) → ¬ (v.x 12 10 ∧ v.l 10) → ¬ (v.x 0 10 ∧ v.l 10) → ¬ (v.x 10 13 ∧ v.l 10) → ¬ v.x 6 1 → ¬ v.x 21 1 → ¬ (v.x 15 10 ∧ v.l 10) → ¬ (v.x 7 10 ∧ ¬ v.l 10) → ¬ v.g 10 → ¬ (¬ v.t 22 ∧ ¬ v.l 22) → ¬ v.g 7 → ¬ (¬ v.t 7 ∧ ¬ v.l 7) → ¬ (v.x 27 10 ∧ ¬ v.l 10) → ¬ (v.x 24 7 ∧ ¬ v.l 7) → ¬ (v.x 12 10 ∧ ¬ v.l 10) → ¬ (v.x 15 10 ∧ ¬ v.l 10) → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 9 7 ∧ ¬ v.l 7) → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ (¬ v.t 10 ∧ ¬ v.l 10) → ¬ v.x 23 4 → ¬ v.x 8 4 → ¬ (¬ v.t 25 ∧ ¬ v.l 25) → ¬ (v.x 0 10 ∧ ¬ v.l 10) → ¬ (v.x 7 10 ∧ (v.l 7 ↔ v.l 10)) → ¬ (¬ v.t 7 ∧ v.l 7) → ¬ (v.x 7 10 ∧ v.l 7) → ¬ (v.x 24 7 ∧ v.l 7) → ¬ (v.x 9 7 ∧ v.l 7) → ¬ v.g 4 → False := fun z11 y64 z123 z27 z16 z153 z8 z152 z161 z156 z155 z154 z159 z5 z24 z160 z173 z100 z108 z97 z106 z151 z121 z143 z150 z144 z111 z148 z140 z25 z6 z141 z142 z146 z124 z133 z138 z129 z94 =>
    let z79 : ¬ v.l 19 := (fun w => c282 y64 w z94)
    let y70 : v.l 10 := obtainBit (fun w => c1164 w (fun w => c1163 w (fun w => c507 w z11) z123 (fun w => c505 w z8) (fun w => c513 w z16) z124 z133 z138 y64 z24 z129 z5 (fun w => c523 w z27) z94 z97) z108 z97 z106 z151 z121 z143 z150 z144 z111 z148 z140 z25 z6 z141 z142 z146 z100)
    c606 z123 z152 (fun w => c496 w z79) z153 z154 z5 (fun w => c463 w z6) z8 z155 z11 z156 (fun w => c595 w y64 (fun w => c384 y70 w z100)) z173 z16 (fun w => c592 w z79) z159 (fun w => c605 w y70) z160 z24 (fun w => c484 w z25) z27 z161
  have c1166 : v.x 1 7 → v.t 4 → False := fun y11 y34 =>
    let z33 : ¬ v.t 3 := (fun w => c124 w (fun w => c11 w y11))
    let z48 : ¬ v.t 18 := (fun w => c173 w (fun w => c66 y11 w))
    c283 (fun w => c130 w (fun w => c19 w y11)) (fun w => c177 w (fun w => c67 y11 w)) (obtainBit (fun w => c271 y34 (fun w => c175 w (fun w => c65 y11 w)) (fun w => c250 z33 z48 (fun w => c249 z33 z48 w) w) w))
  have c1167 : v.x 4 25 → ¬ v.x 7 16 → ¬ v.x 21 1 → ¬ v.x 11 7 → ¬ v.x 6 1 → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ v.g 4 → ¬ v.g 7 → ¬ (v.x 10 13 ∧ v.l 10) → False := fun y14 z16 z24 z8 z5 z148 z94 z97 z159 =>
    let y34 : v.t 4 := obtainBit (fun w => c128 y14 w)
    let y52 : v.t 22 := obtainBit (fun w => c1102 y14 w z97 z94)
    let y19 : v.x 10 22 := obtainBit (fun w => c181 y52 w)
    let y40 : v.t 10 := obtainBit (fun w => c154 y19 w)
    let z140 : ¬ (¬ v.t 10 ∧ ¬ v.l 10) := (fun w => c526 w y40)
    let z11 : ¬ v.x 1 7 := (fun w => c1166 w y34)
    let z27 : ¬ v.x 26 7 := (fun w => c885 w z94 y34)
    let y55 : v.t 25 := obtainBit (fun w => c189 y14 w)
    let z28 : ¬ v.x 27 10 := (fun w => c102 y19 w)
    let z12 : ¬ v.x 1 25 := (fun w => c73 w y14)
    let z9 : ¬ v.x 12 10 := (fun w => c52 w y19)
    let z1 : ¬ v.x 0 10 := (fun w => c4 w y19)
    let z20 : ¬ v.x 15 10 := (fun w => c101 y19 w)
    let z15 : ¬ v.x 7 10 := (fun w => c84 w y19)
    let z101 : ¬ v.g 11 := (fun w => c385 (fun w => c157 w z8) (fun w => c190 w z27) w)
    let z100 : ¬ v.g 10 := (fun w => c376 y40 y55 w z101)
    let y37 : v.t 7 := obtainBit (fun w => c849 w z94 y34)
    let z151 : ¬ (v.x 27 10 ∧ ¬ v.l 10) := (fun w => c550 w z28)
    let z7 : ¬ v.x 9 7 := (fun w => c991 w y34 z94)
    let z26 : ¬ v.x 24 7 := (fun w => c186 w (fun w => c868 w (fun w => c147 w z7) y55 y40))
    let z143 : ¬ (v.x 12 10 ∧ ¬ v.l 10) := (fun w => c532 w z9)
    let z150 : ¬ (v.x 15 10 ∧ ¬ v.l 10) := (fun w => c548 w z20)
    let z144 : ¬ (v.x 1 25 ∧ ¬ v.l 25) := (fun w => c534 w z12)
    let z25 : ¬ v.x 23 4 := (fun w => c80 y14 w)
    let z6 : ¬ v.x 8 4 := (fun w => c33 w y14)
    let z141 : ¬ (¬ v.t 25 ∧ ¬ v.l 25) := (fun w => c528 w y55)
    let z142 : ¬ (v.x 0 10 ∧ ¬ v.l 10) := (fun w => c530 w z1)
    let z64 : ¬ v.l 4 := (fun w => c1165 z11 w (fun w => c491 w y34) z27 z16 (fun w => c555 w y55) z8 (fun w => c553 w y40) (fun w => c571 w z28) (fun w => c561 w z12) (fun w => c559 w z9) (fun w => c557 w z1) z159 z5 z24 (fun w => c569 w z20) (fun w => c602 w z15) z100 (fun w => c459 w y52) z97 (fun w => c455 w y37) z151 (fun w => c486 w z26) z143 z150 z144 (fun w => c465 w z7) z148 z140 z25 z6 z141 z142 (fun w => c538 w z15) (fun w => c493 w y37) (fun w => c511 w z15) (fun w => c521 w z26) (fun w => c503 w z7) z94)
    let y79 : v.l 19 := obtainBit (fun w => c276 z64 w z94)
    let z70 : ¬ v.l 10 := (fun w => c1083 y40 z24 (fun w => c467 w z8) y79 z94 (fun w => c472 w z64) (fun w => c469 w z11) z5 (fun w => c488 w z27) z97 z159 w z101 z12 y34)
    c601 (fun w => c453 w y34) z140 (fun w => c458 w y79) z141 z142 z5 (fun w => c501 w z6) z8 z143 z11 z144 (fun w => c596 w z64 (obtainBit (fun w => c378 z70 w z100))) (fun w => c597 w z15) z16 (fun w => c582 w y79) z148 (fun w => c600 w z70) z150 z24 (fun w => c519 w z25) z27 z151
  have c1169 : ¬ v.l 1 → ¬ (v.x 1 7 ∧ ¬ v.l 1) → v.t 2 → ¬ (v.x 17 13 ∧ v.l 13) → ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ (v.x 3 1 ∧ ¬ v.l 1) → ¬ v.t 17 → ¬ (v.x 6 1 ∧ ¬ v.l 1) → v.l 28 → ¬ (v.x 2 13 ∧ v.l 13) → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ (v.x 18 1 ∧ ¬ v.l 1) → ¬ (v.x 21 1 ∧ ¬ v.l 1) → ¬ v.g 1 → ¬ (v.x 10 13 ∧ v.l 13) → ¬ (v.x 1 25 ∧ ¬ v.l 1) → v.t 13 → False := fun z61 z197 y32 z191 z192 z194 z47 z195 y88 z189 z200 z201 z202 z91 z224 z229 y43 =>
    c841 (fun w => c626 w y88) z189 y32 y43 z47 z191 z192 (fun w => c651 w (obtainBit (fun w => c225 z61 w z91))) z194 z195 (fun w => c657 w z61) z197 z200 z201 z202 (fun w => c672 w z61) z224 z229 (fun w => c737 w z61 y88)
  have c1170 : ¬ v.x 1 7 → v.t 1 → v.l 28 → ¬ v.x 3 1 → ¬ v.x 18 1 → ¬ v.l 13 → ¬ v.x 6 1 → ¬ v.x 21 1 → ¬ v.x 1 25 → v.t 2 → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ v.g 1 → v.t 13 → False := fun z11 y31 y88 z3 z22 z73 z5 z24 z12 y32 z200 z91 y43 =>
    let z47 : ¬ v.t 17 := (fun w => c171 w (fun w => c1062 w z12 z73))
    let y92 : v.g 2 := obtainBit (fun w => c237 y32 z47 w (fun w => c249 (fun w => c124 w z3) (fun w => c173 w z22) w))
    let y62 : v.l 2 := obtainBit (fun w => c230 y92 (obtainBit (fun w => c1169 w (fun w => c658 w z11) y32 (fun w => c646 w z73) (fun w => c648 w y31) (fun w => c652 w z3) z47 (fun w => c654 w z5) y88 (fun w => c642 w z73) z200 (fun w => c667 w z22) (fun w => c669 w z24) z91 (fun w => c721 w z73) (fun w => c733 w z12) y43)) y31 w)
    c1008 z11 z12 (fun w => c623 w y43) y88 y92 z3 z22 z73 z5 (fun w => c716 w (obtainBit (fun w => c246 y62 w y92))) (fun w => c718 w y62 z73) z24
  have c1171 : v.x 1 7 → v.t 13 → ¬ v.g 13 → False := fun y11 y43 z103 =>
    c436 (fun w => c165 w (fun w => c55 w y11)) (fun w => c196 w (fun w => c71 y11 w)) (obtainBit (fun w => c424 y43 (fun w => c194 w (fun w => c62 y11 w)) z103 w))
  have c1172 : ¬ v.x 7 16 → v.l 28 → ¬ v.x 3 1 → ¬ v.x 18 1 → ¬ v.l 13 → ¬ v.x 6 1 → ¬ v.x 21 1 → ¬ v.x 1 25 → v.t 2 → ¬ v.x 1 7 → ¬ v.g 1 → v.t 13 → False := fun z16 y88 z3 z22 z73 z5 z24 z12 y32 z11 z91 y43 =>
    c237 y32 (fun w => c171 w (fun w => c1062 w z12 z73)) (fun w => c216 (fun w => c1170 z11 w y88 z3 z22 z73 z5 z24 z12 y32 (fun w => c665 w z16) z91 y43) (fun w => c169 w z16) z91 w) (fun w => c249 (fun w => c124 w z3) (fun w => c173 w z22) w)
  have c1173 : ¬ v.x 11 7 → ¬ v.l 13 → False := fun z8 z73 =>
    let z12 : ¬ v.x 1 25 := (fun w => c1029 w z8 z73)
    let y2 : v.x 2 13 := obtainBit (fun w => c1162 w z8 z73)
    let z103 : ¬ v.g 13 := (fun w => c987 w z12 z73 (fun w => c7 y2 w))
    let y43 : v.t 13 := obtainBit (fun w => c162 y2 w)
    let z3 : ¬ v.x 3 1 := (fun w => c988 w z103 y43)
    let z22 : ¬ v.x 18 1 := (fun w => c989 w z103 y43)
    let z33 : ¬ v.t 3 := (fun w => c124 w z3)
    let z48 : ¬ v.t 18 := (fun w => c173 w z22)
    let z94 : ¬ v.g 4 := (fun w => c250 z33 z48 (fun w => c249 z33 z48 w) w)
    let z97 : ¬ v.g 7 := (fun w => c1042 y43 w z103)
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let y16 : v.x 7 16 := obtainBit (fun w => c1172 w (obtainBit (fun w => c429 z73 w z103)) z3 z22 z73 (fun w => c835 w z103 y43) (fun w => c1002 w z103 y43) z12 (obtainBit (fun w => c123 y2 w)) (fun w => c1171 w y43 z103) (fun w => c1138 z94 z97 z41 z12 w) y43)
    let z39 : ¬ v.t 9 := (fun w => c147 w (fun w => c38 w y16))
    let z54 : ¬ v.t 24 := (fun w => c185 w (fun w => c92 y16 w))
    c154 (obtainBit (fun w => c181 (obtainBit (fun w => c1004 y16 w z97 z94)) w)) (fun w => c373 w (fun w => c187 w z12 (fun w => c128 w (fun w => c883 y16 z94 w))) (fun w => c352 z39 z54 (fun w => c351 z39 z54 w) w) (fun w => c385 z41 (fun w => c190 w (fun w => c93 y16 w)) w))
  have c1175 : ¬ v.l 10 → ¬ v.x 10 13 → ¬ (¬ v.t 11 ∧ v.l 11) → ¬ v.x 4 25 → ¬ (v.x 26 7 ∧ (v.l 26 ↔ v.l 7)) → ¬ v.x 27 10 → ¬ (v.x 1 7 ∧ ¬ v.l 7) → ¬ v.x 12 10 → ¬ v.x 8 4 → ¬ v.x 0 10 → ¬ v.x 23 4 → ¬ (v.x 5 7 ∧ ¬ v.l 7) → ¬ (v.x 24 7 ∧ v.l 7) → ¬ (v.x 7 10 ∧ v.l 7) → ¬ (v.x 7 16 ∧ ¬ v.l 7) → ¬ (v.x 20 7 ∧ ¬ v.l 7) → ¬ (v.x 9 7 ∧ v.l 7) → ¬ (v.x 7 19 ∧ ¬ v.l 7) → ¬ v.x 15 10 → ¬ (¬ v.t 7 ∧ v.l 7) → ¬ (¬ v.t 22 ∧ v.l 22) → ¬ v.g 7 → ¬ (¬ v.t 22 ∧ ¬ v.l 22) → ¬ (¬ v.t 7 ∧ ¬ v.l 7) → ¬ (v.x 24 7 ∧ ¬ v.l 7) → ¬ (v.x 9 7 ∧ ¬ v.l 7) → ¬ (v.x 7 10 ∧ (v.l 7 ↔ v.l 10)) → ¬ v.g 10 → v.g 11 → v.t 10 → False := fun z70 z18 z260 z14 z259 z28 z113 z9 z6 z1 z25 z127 z138 z133 z116 z136 z129 z158 z20 z124 z126 z97 z108 z106 z121 z111 z146 z100 y101 y40 =>
    let z71 : ¬ v.l 11 := (fun w => c379 y101 z70 y40 w)
    let y85 : v.l 25 := obtainBit (fun w => c378 z70 w z100)
    let y67 : v.l 7 := obtainBit (fun w => c1024 w z70 (fun w => c536 w z14) z108 z106 z111 z97 (fun w => c550 w z28) (fun w => c532 w z9) (fun w => c548 w z20) (fun w => c535 w y85) z121 (fun w => c543 w z18) (fun w => c526 w y40) z25 z6 (fun w => c529 w y85) (fun w => c530 w z1) z146)
    c831 z124 z260 z126 (fun w => c830 w (fun w => c397 z71 w y101)) z1 z127 z6 z129 (fun w => c822 w z71 y67) z9 z113 (fun w => c188 w (fun w => c375 y40 w z100 y101)) z14 z133 z116 z158 z18 (fun w => c516 w (fun w => c333 y67 w z97)) z20 z136 z25 z138 z259 z28
  have c1176 : ¬ v.t 4 → ¬ v.g 7 → ¬ (v.x 7 16 ∧ v.l 7) → ¬ (v.x 7 10 ∧ ¬ v.l 7) → ¬ (v.x 20 7 ∧ v.l 7) → v.t 7 → ¬ (v.x 1 7 ∧ v.l 7) → ¬ (v.x 7 19 ∧ v.l 7) → ¬ (v.x 5 7 ∧ v.l 7) → ¬ (v.x 9 7 ∧ v.l 7) → ¬ (v.x 9 7 ∧ ¬ v.l 7) → ¬ (v.x 7 10 ∧ (v.l 7 ↔ v.l 10)) → ¬ v.g 10 → ¬ (v.x 24 7 ∧ v.l 7) → ¬ (v.x 24 7 ∧ ¬ v.l 7) → ¬ (v.x 26 7 ∧ (v.l 26 ↔ v.l 7)) → ¬ (v.x 1 7 ∧ ¬ v.l 7) → ¬ (v.x 5 7 ∧ ¬ v.l 7) → ¬ (v.x 7 10 ∧ v.l 7) → ¬ (v.x 7 16 ∧ ¬ v.l 7) → ¬ (v.x 20 7 ∧ ¬ v.l 7) → ¬ (v.x 7 19 ∧ ¬ v.l 7) → v.t 11 → ¬ v.t 26 → False := fun z34 z97 z134 z115 z119 y37 z131 z147 z109 z129 z111 z146 z100 z138 z121 z259 z113 z127 z133 z116 z136 z158 y41 z56 =>
    let z106 : ¬ (¬ v.t 7 ∧ ¬ v.l 7) := (fun w => c455 w y37)
    let z6 : ¬ v.x 8 4 := (fun w => c127 w z34)
    let z25 : ¬ v.x 23 4 := (fun w => c129 w z34)
    let y52 : v.t 22 := obtainBit (fun w => c322 y37 w z97 (fun w => c334 (fun w => c145 w z6) (fun w => c183 w z25) w))
    let z108 : ¬ (¬ v.t 22 ∧ ¬ v.l 22) := (fun w => c459 w y52)
    let y19 : v.x 10 22 := obtainBit (fun w => c181 y52 w)
    let z9 : ¬ v.x 12 10 := (fun w => c52 w y19)
    let z28 : ¬ v.x 27 10 := (fun w => c102 y19 w)
    let y101 : v.g 11 := obtainBit (fun w => c390 y41 z56 w (fun w => c402 (fun w => c159 w z9) (fun w => c192 w z28) w))
    let z18 : ¬ v.x 10 13 := (fun w => c97 w y19)
    let z14 : ¬ v.x 4 25 := (fun w => c128 w z34)
    let z1 : ¬ v.x 0 10 := (fun w => c4 w y19)
    let z20 : ¬ v.x 15 10 := (fun w => c101 y19 w)
    let z124 : ¬ (¬ v.t 7 ∧ v.l 7) := (fun w => c493 w y37)
    let z126 : ¬ (¬ v.t 22 ∧ v.l 22) := (fun w => c497 w y52)
    let y40 : v.t 10 := obtainBit (fun w => c154 y19 w)
    let y70 : v.l 10 := obtainBit (fun w => c1175 w z18 (fun w => c827 w y41) z14 z259 z28 z113 z9 z6 z1 z25 z127 z138 z133 z116 z136 z129 z158 z20 z124 z126 z97 z108 z106 z121 z111 z146 z100 y101 y40)
    let y71 : v.l 11 := obtainBit (fun w => c383 y101 y70 y40 w)
    let z85 : ¬ v.l 25 := (fun w => c384 y70 w z100)
    let z67 : ¬ v.l 7 := (fun w => c1021 w y70 (fun w => c563 w z14) z126 z124 z97 z129 (fun w => c571 w z28) (fun w => c569 w z20) (fun w => c567 w z18) (fun w => c557 w z1) z138 z146 (fun w => c556 w z85) (fun w => c553 w y40) z6 z25 (fun w => c559 w z9) (fun w => c562 w z85))
    c826 z106 (fun w => c816 w y41) z108 (fun w => c819 w (obtainBit (fun w => c399 y71 w y101))) z1 z109 z6 z111 (fun w => c821 w y71 z67) z9 z131 (fun w => c188 w (fun w => c375 y40 w z100 y101)) z14 z115 z134 z147 z18 (fun w => c481 w (obtainBit (fun w => c327 z67 w z97))) z20 z119 z25 z121 z259 z28
  have c1177 : ¬ v.x 18 1 → ¬ v.g 13 → ¬ v.x 17 13 → v.t 7 → v.g 4 → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (¬ v.t 4 ∧ ¬ v.l 4) → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (v.x 7 19 ∧ ¬ v.l 19) → ¬ (v.x 7 19 ∧ v.l 19) → ¬ v.g 7 → ¬ v.t 16 → False := fun z22 z103 z21 y37 y94 z197 z105 z200 z209 z211 z165 z169 z97 z46 =>
    let z43 : ¬ v.t 13 := (fun w => c988 (obtainBit (fun w => c124 (obtainBit (fun w => c899 w (fun w => c173 w z22) y94)) w)) z103 w)
    let z2 : ¬ v.x 2 13 := (fun w => c162 w z43)
    let z12 : ¬ v.x 1 25 := (fun w => c860 w y94)
    c232 (fun w => c122 w z2) (fun w => c171 w z21) (obtainBit (fun w => c220 (obtainBit (fun w => c1065 w y94)) z46 (fun w => c1071 z22 y94 z2 z21 z200 (fun w => c733 w z12) z197 z169 w z105 z165 z209 z211 (fun w => c739 w z12) z43 y37 z97 z103) w))
  have c1178 : ¬ v.g 13 → ¬ (¬ v.t 4 ∧ v.l 4) → ¬ (v.x 7 19 ∧ v.l 19) → ¬ v.x 17 13 → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ (v.x 21 1 ∧ ¬ v.l 1) → ¬ (v.x 6 1 ∧ ¬ v.l 1) → ¬ (v.x 6 1 ∧ v.l 1) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ (v.x 21 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → v.g 4 → ¬ (v.x 7 19 ∧ ¬ v.l 19) → ¬ v.t 16 → v.t 7 → ¬ (¬ v.t 4 ∧ ¬ v.l 4) → ¬ v.g 7 → False := fun z103 z123 z169 z21 z197 z200 z202 z195 z207 z211 z213 z209 y94 z165 z46 y37 z105 z97 =>
    let y31 : v.t 1 := obtainBit (fun w => c1065 w y94)
    let y22 : v.x 18 1 := obtainBit (fun w => c1177 w z103 z21 y37 y94 z197 z105 z200 z209 z211 z165 z169 z97 z46)
    let z43 : ¬ v.t 13 := (fun w => c989 y22 z103 w)
    let z2 : ¬ v.x 2 13 := (fun w => c162 w z43)
    let y91 : v.g 1 := obtainBit (fun w => c220 y31 z46 w (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w))
    let z10 : ¬ v.x 14 1 := (fun w => c1035 w y94)
    let y48 : v.t 18 := obtainBit (fun w => c174 y22 w)
    let z29 : ¬ v.x 29 1 := (fun w => c1092 w y94)
    let z203 : ¬ (v.x 29 1 ∧ v.l 1) := (fun w => c671 w z29)
    let z13 : ¬ v.x 1 28 := (fun w => c77 w y22)
    let z199 : ¬ (v.x 1 28 ∧ v.l 1) := (fun w => c663 w z13)
    let z12 : ¬ v.x 1 25 := (fun w => c860 w y94)
    let z231 : ¬ (v.x 1 25 ∧ v.l 1) := (fun w => c739 w z12)
    let z3 : ¬ v.x 3 1 := (fun w => c14 w y22)
    let z234 : ¬ (v.x 3 1 ∧ (v.l 3 ↔ v.l 1)) := (fun w => c746 w z3)
    let z33 : ¬ v.t 3 := (fun w => c124 w z3)
    let z229 : ¬ (v.x 1 25 ∧ ¬ v.l 1) := (fun w => c733 w z12)
    let z214 : ¬ (v.x 29 1 ∧ ¬ v.l 1) := (fun w => c694 w z29)
    let z210 : ¬ (v.x 1 28 ∧ ¬ v.l 1) := (fun w => c686 w z13)
    let z64 : ¬ v.l 4 := (fun w => c1073 w z33 z21 (fun w => c652 w z3) z2 z165 z229 z199 z203 z209 z211 z231 y94 y91 z197 z234 z214 z200 z210 (fun w => c755 w y48))
    let y63 : v.l 3 := obtainBit (fun w => c258 y94 w z33 z64)
    let z61 : ¬ v.l 1 := (fun w => c1074 w y91 (fun w => c656 w z10) (fun w => c744 w y48) z203 z207 z209 z43 z213 z199 z231 z211 z234 (fun w => c743 w y63) (fun w => c265 y63 w (fun w => c909 w y94)))
    c771 (fun w => c674 w y31) z123 (fun w => c677 w (fun w => c227 z61 w y91)) (fun w => c496 w (fun w => c278 z64 w y94)) z2 (fun w => c678 w z3) z195 (fun w => c464 w z64) (fun w => c682 w z10) z197 z229 z210 (fun w => c472 w z64) z200 z169 z21 (fun w => c691 w z61) z202 (fun w => c485 w z64) z214
  have c1179 : ¬ v.x 21 1 → ¬ (v.x 6 1 ∧ ¬ v.l 1) → ¬ v.l 13 → ¬ (v.x 6 1 ∧ v.l 1) → ¬ v.t 6 → False := fun z24 z195 z73 z207 z36 =>
    let z51 : ¬ v.t 21 := (fun w => c179 w z24)
    let z97 : ¬ v.g 7 := (fun w => c301 z36 z51 (fun w => c300 z36 z51 w) w)
    let y8 : v.x 11 7 := obtainBit (fun w => c1173 w z73)
    let z16 : ¬ v.x 7 16 := (fun w => c45 y8 w)
    let z15 : ¬ v.x 7 10 := (fun w => c44 y8 w)
    let z23 : ¬ v.x 20 7 := (fun w => c47 y8 w)
    let y37 : v.t 7 := obtainBit (fun w => c137 y8 w)
    let z11 : ¬ v.x 1 7 := (fun w => c43 y8 w)
    let z17 : ¬ v.x 7 19 := (fun w => c46 y8 w)
    let z4 : ¬ v.x 5 7 := (fun w => c18 w y8)
    let z7 : ¬ v.x 9 7 := (fun w => c35 w y8)
    let z39 : ¬ v.t 9 := (fun w => c147 w z7)
    let z26 : ¬ v.x 24 7 := (fun w => c48 y8 w)
    let z54 : ¬ v.t 24 := (fun w => c185 w z26)
    let z27 : ¬ v.x 26 7 := (fun w => c49 y8 w)
    let y34 : v.t 4 := obtainBit (fun w => c1176 w z97 (fun w => c513 w z16) (fun w => c473 w z15) (fun w => c482 w z23) y37 (fun w => c507 w z11) (fun w => c541 w z17) (fun w => c461 w z4) (fun w => c503 w z7) (fun w => c465 w z7) (fun w => c538 w z15) (fun w => c352 z39 z54 (fun w => c351 z39 z54 w) w) (fun w => c521 w z26) (fun w => c486 w z26) (fun w => c823 w z27) (fun w => c469 w z11) (fun w => c499 w z4) (fun w => c511 w z15) (fun w => c475 w z16) (fun w => c517 w z23) (fun w => c565 w z17) (obtainBit (fun w => c158 y8 w)) (fun w => c190 w z27))
    let y94 : v.g 4 := obtainBit (fun w => c271 y34 (fun w => c175 w z17) w (fun w => c283 (fun w => c130 w z4) (fun w => c177 w z23) w))
    let z12 : ¬ v.x 1 25 := (fun w => c860 w y94)
    let z21 : ¬ v.x 17 13 := (fun w => c1062 w z12 z73)
    let z46 : ¬ v.t 16 := (fun w => c169 w z16)
    let y18 : v.x 10 13 := obtainBit (fun w => c987 (obtainBit (fun w => c1178 w (fun w => c491 w y34) (fun w => c591 w z17) z21 (fun w => c658 w z11) (fun w => c665 w z16) (fun w => c669 w z24) z195 z207 (fun w => c688 w z16) (fun w => c692 w z24) (fun w => c684 w z11) y94 (fun w => c581 w z17) z46 y37 (fun w => c453 w y34) z97)) z12 z73 w)
    c232 (fun w => c122 w (fun w => c7 w y18)) (fun w => c171 w z21) (obtainBit (fun w => c220 (obtainBit (fun w => c1065 w y94)) z46 (fun w => c1141 y18 w) w))
  have c1180 : v.x 2 13 → v.x 21 1 → ¬ v.l 13 → False := fun y2 y24 z73 =>
    c997 y24 (fun w => c165 w (fun w => c59 w y24)) (obtainBit (fun w => c162 y2 w)) (fun w => c987 w (fun w => c75 w y24) z73 (fun w => c7 y2 w))
  have c1183 : v.l 7 → ¬ v.x 17 13 → v.g 7 → ¬ v.t 6 → ¬ v.x 4 25 → ¬ v.x 2 13 → ¬ (v.x 1 28 ∧ v.l 1) → ¬ (v.x 1 25 ∧ v.l 1) → ¬ v.x 5 7 → ¬ (v.x 1 28 ∧ ¬ v.l 1) → ¬ (v.x 1 25 ∧ ¬ v.l 1) → ¬ v.x 8 4 → ¬ (v.x 20 7 ∧ v.l 7) → False := fun y67 z21 y97 z36 z14 z2 z199 z231 z4 z210 z229 z6 z119 =>
    c1125 y67 z6 z21 (fun w => c468 w y67) z14 z119 z2 z199 z231 z4 z210 z229 y97 z36
  have c1184 : ¬ v.x 6 1 → ¬ v.l 13 → False := fun z5 z73 =>
    let z207 : ¬ (v.x 6 1 ∧ v.l 1) := (fun w => c680 w z5)
    let z36 : ¬ v.t 6 := (fun w => c132 w z5)
    let y24 : v.x 21 1 := obtainBit (fun w => c1179 w (fun w => c654 w z5) z73 z207 z36)
    let y31 : v.t 1 := obtainBit (fun w => c120 y24 w)
    let y8 : v.x 11 7 := obtainBit (fun w => c1173 w z73)
    let z3 : ¬ v.x 3 1 := (fun w => c15 w y24)
    let z33 : ¬ v.t 3 := (fun w => c124 w z3)
    let z22 : ¬ v.x 18 1 := (fun w => c104 w y24)
    let z48 : ¬ v.t 18 := (fun w => c173 w z22)
    let z34 : ¬ v.t 4 := (fun w => c886 y8 (fun w => c250 z33 z48 (fun w => c249 z33 z48 w) w) w)
    let z25 : ¬ v.x 23 4 := (fun w => c129 w z34)
    let z16 : ¬ v.x 7 16 := (fun w => c45 y8 w)
    let z12 : ¬ v.x 1 25 := (fun w => c75 w y24)
    let z21 : ¬ v.x 17 13 := (fun w => c1062 w z12 z73)
    let y51 : v.t 21 := obtainBit (fun w => c180 y24 w)
    let z14 : ¬ v.x 4 25 := (fun w => c128 w z34)
    let z2 : ¬ v.x 2 13 := (fun w => c1180 w y24 z73)
    let z7 : ¬ v.x 9 7 := (fun w => c35 w y8)
    let z26 : ¬ v.x 24 7 := (fun w => c48 y8 w)
    let z6 : ¬ v.x 8 4 := (fun w => c1128 w (fun w => c1005 z34 w) (fun w => c351 (fun w => c147 w z7) (fun w => c185 w z26) w))
    let z17 : ¬ v.x 7 19 := (fun w => c46 y8 w)
    let z10 : ¬ v.x 14 1 := (fun w => c59 w y24)
    let z13 : ¬ v.x 1 28 := (fun w => c78 w y24)
    let z199 : ¬ (v.x 1 28 ∧ v.l 1) := (fun w => c663 w z13)
    let z29 : ¬ v.x 29 1 := (fun w => c108 y24 w)
    let z11 : ¬ v.x 1 7 := (fun w => c43 y8 w)
    let z4 : ¬ v.x 5 7 := (fun w => c18 w y8)
    let z23 : ¬ v.x 20 7 := (fun w => c47 y8 w)
    let z231 : ¬ (v.x 1 25 ∧ v.l 1) := (fun w => c739 w z12)
    let z35 : ¬ v.t 5 := (fun w => c130 w z4)
    let z50 : ¬ v.t 20 := (fun w => c177 w z23)
    let z96 : ¬ v.g 6 := (fun w => c284 z35 z50 (fun w => c283 z35 z50 w) w)
    let y97 : v.g 7 := obtainBit (fun w => c303 z36 y51 z96 w)
    let z210 : ¬ (v.x 1 28 ∧ ¬ v.l 1) := (fun w => c686 w z13)
    let z229 : ¬ (v.x 1 25 ∧ ¬ v.l 1) := (fun w => c733 w z12)
    let z67 : ¬ v.l 7 := (fun w => c1183 w z21 y97 z36 z14 z2 z199 z231 z4 z210 z229 z6 (fun w => c482 w z23))
    let y66 : v.l 6 := obtainBit (fun w => c309 y97 w z36 z67)
    let y91 : v.g 1 := obtainBit (fun w => c1120 y31 w z21 z210 z229 y97 z2 z199 z231)
    let z61 : ¬ v.l 1 := (fun w => c1126 w z25 (fun w => c688 w z16) z21 (fun w => c786 w y51) z14 z2 (fun w => c648 w y31) z6 z17 (fun w => c656 w z10) z199 (fun w => c667 w z22) (fun w => c671 w z29) (fun w => c684 w z11) z4 z23 z231 (fun w => c652 w z3) (fun w => c788 w z5) (fun w => c785 w y66) (fun w => c316 y66 w z96) y91)
    let z44 : ¬ v.t 14 := (fun w => c165 w z10)
    let z59 : ¬ v.t 29 := (fun w => c196 w z29)
    c783 (fun w => c674 w y31) (fun w => c493 w (obtainBit (fun w => c137 y8 w))) (fun w => c677 w (fun w => c227 z61 w y91)) (fun w => c498 w (fun w => c329 z67 w y97)) z2 (fun w => c678 w z3) (fun w => c499 w z4) z207 z6 (fun w => c503 w z7) (fun w => c506 w z67) (fun w => c682 w z10) (fun w => c776 w z11) z229 z210 z14 (fun w => c511 w (fun w => c44 y8 w)) (fun w => c779 w z16) (fun w => c565 w z17) (fun w => c515 w (fun w => c1028 w y91 (fun w => c437 z44 z59 (fun w => c436 z44 z59 w) w))) z21 (fun w => c690 w z22) (fun w => c517 w z23) (fun w => c693 w z61) z25 (fun w => c521 w z26) (fun w => c523 w (fun w => c49 y8 w)) (fun w => c694 w z29)
  have c1185 : ¬ v.l 7 → v.g 1 → ¬ (v.x 21 1 ∧ (v.l 21 ↔ v.l 1)) → ¬ v.x 17 13 → ¬ v.x 7 19 → ¬ v.x 20 7 → ¬ (¬ v.t 1 ∧ ¬ v.l 1) → ¬ v.x 8 4 → ¬ (v.x 14 1 ∧ v.l 1) → ¬ (v.x 1 28 ∧ v.l 1) → ¬ (v.x 29 1 ∧ v.l 1) → ¬ (v.x 1 7 ∧ v.l 1) → ¬ v.x 5 7 → ¬ v.x 4 25 → ¬ (v.x 1 25 ∧ v.l 1) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ v.x 23 4 → ¬ v.x 2 13 → ¬ v.g 6 → v.t 6 → ¬ (v.x 1 25 ∧ ¬ v.l 1) → ¬ (v.x 1 28 ∧ ¬ v.l 1) → v.g 7 → False := fun z67 y91 z247 z21 z17 z23 z192 z6 z196 z199 z203 z209 z4 z14 z231 z211 z25 z2 z96 y36 z229 z210 y97 =>
    let y61 : v.l 1 := obtainBit (fun w => c1131 w z14 z21 z2 z4 z210 z229 y36 y97 (fun w => c506 w z67) y91)
    let z66 : ¬ v.l 6 := (fun w => c315 y97 w y36 z67)
    let y5 : v.x 6 1 := obtainBit (fun w => c132 y36 w)
    c794 z192 (fun w => c784 w y36) (fun w => c651 w (obtainBit (fun w => c229 y61 w y91))) (fun w => c787 w (obtainBit (fun w => c310 z66 w z96))) z2 (fun w => c652 w (fun w => c9 w y5)) z4 (fun w => c790 w z66 y61) z6 z196 z209 z231 z199 z14 z211 z17 z21 (fun w => c667 w (fun w => c30 y5 w)) z23 z247 z25 z203
  have c1186 : v.l 1 → ¬ v.x 2 13 → ¬ (v.x 10 22 ∧ ¬ v.l 22) → ¬ v.x 17 13 → ¬ (v.x 7 16 ∧ (v.l 7 ↔ v.l 16)) → ¬ v.x 4 25 → ¬ (v.x 24 7 ∧ ¬ v.l 7) → ¬ (v.x 11 7 ∧ ¬ v.l 7) → ¬ (¬ v.t 22 ∧ ¬ v.l 22) → ¬ (v.x 7 10 ∧ ¬ v.l 7) → ¬ (v.x 20 7 ∧ v.l 7) → ¬ (¬ v.t 7 ∧ ¬ v.l 7) → ¬ v.x 8 4 → ¬ v.x 23 4 → ¬ (v.x 7 19 ∧ v.l 7) → v.g 1 → ¬ (v.x 5 7 ∧ v.l 7) → ¬ (v.x 26 7 ∧ ¬ v.l 7) → ¬ (v.x 1 25 ∧ v.l 1) → ¬ (v.x 14 1 ∧ v.l 1) → ¬ (v.x 1 28 ∧ v.l 1) → ¬ (v.x 1 7 ∧ (v.l 1 ↔ v.l 7)) → ¬ (v.x 9 7 ∧ ¬ v.l 7) → ¬ (v.x 29 1 ∧ v.l 1) → False := fun y61 z2 z118 z21 z243 z14 z121 z112 z108 z115 z119 z106 z6 z25 z147 y91 z109 z122 z231 z196 z199 z242 z111 z203 =>
    c782 (fun w => c649 w y61) z106 (fun w => c651 w (obtainBit (fun w => c229 y61 w y91))) z108 z2 (fun w => c653 w y61) z109 (fun w => c655 w y61) z6 z111 z112 z196 z242 z231 z199 z14 z115 z243 z147 z118 z21 (fun w => c668 w y61) z119 (fun w => c670 w y61) z25 z121 z122 z203
  have c1187 : v.g 1 → ¬ (v.x 21 1 ∧ (v.l 21 ↔ v.l 1)) → ¬ v.x 17 13 → ¬ v.x 4 25 → ¬ v.x 5 7 → ¬ v.x 20 7 → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ (v.x 7 16 ∧ ¬ v.l 16) → ¬ v.x 8 4 → ¬ (v.x 3 1 ∧ v.l 1) → ¬ (v.x 14 1 ∧ ¬ v.l 1) → ¬ (v.x 1 28 ∧ ¬ v.l 1) → ¬ (v.x 18 1 ∧ v.l 1) → ¬ (v.x 29 1 ∧ ¬ v.l 1) → ¬ v.x 23 4 → ¬ v.x 7 19 → ¬ (v.x 1 25 ∧ ¬ v.l 1) → ¬ (v.x 10 22 ∧ ¬ v.l 22) → ¬ (v.x 7 16 ∧ (v.l 7 ↔ v.l 16)) → ¬ (v.x 24 7 ∧ ¬ v.l 7) → ¬ (v.x 7 10 ∧ ¬ v.l 7) → ¬ (¬ v.t 7 ∧ ¬ v.l 7) → ¬ (v.x 26 7 ∧ ¬ v.l 7) → ¬ (v.x 1 25 ∧ v.l 1) → ¬ (v.x 14 1 ∧ v.l 1) → ¬ (v.x 1 28 ∧ v.l 1) → ¬ (v.x 1 7 ∧ (v.l 1 ↔ v.l 7)) → ¬ (v.x 9 7 ∧ ¬ v.l 7) → ¬ (v.x 29 1 ∧ v.l 1) → ¬ v.g 6 → v.t 6 → v.g 7 → ¬ (v.x 1 7 ∧ v.l 1) → ¬ (v.x 7 16 ∧ v.l 16) → ¬ v.g 3 → ¬ v.t 16 → v.t 1 → False := fun y91 z247 z21 z14 z4 z23 z197 z200 z6 z206 z208 z210 z212 z214 z25 z17 z229 z118 z243 z121 z115 z106 z122 z231 z196 z199 z242 z111 z203 z96 y36 y97 z209 z211 z93 z46 y31 =>
    let z2 : ¬ v.x 2 13 := (fun w => c123 w (fun w => c237 w (fun w => c171 w z21) (fun w => c221 y31 z46 y91 w) z93))
    let y67 : v.l 7 := obtainBit (fun w => c1185 w y91 z247 z21 z17 z23 (fun w => c648 w y31) z6 z196 z199 z203 z209 z4 z14 z231 z211 z25 z2 z96 y36 z229 z210 y97)
    let z61 : ¬ v.l 1 := (fun w => c1186 w z2 z118 z21 z243 z14 z121 (fun w => c468 w y67) (fun w => c460 w (obtainBit (fun w => c331 y67 w y97))) z115 (fun w => c482 w z23) z106 z6 z25 (fun w => c541 w z17) y91 (fun w => c461 w z4) z122 z231 z196 z199 z242 z111 z203)
    let y66 : v.l 6 := obtainBit (fun w => c311 y97 w y36 y67)
    c799 (fun w => c674 w y31) (fun w => c795 w y36) (fun w => c677 w (fun w => c227 z61 w y91)) (fun w => c798 w (fun w => c316 y66 w z96)) z2 z206 z4 (fun w => c789 w y66 z61) z6 z208 z197 z229 z210 z14 z200 z17 z21 z212 z23 z247 z25 z214
  have c1188 : ¬ v.l 13 → False := fun z73 =>
    let y5 : v.x 6 1 := obtainBit (fun w => c1184 w z73)
    let y31 : v.t 1 := obtainBit (fun w => c114 y5 w)
    let z24 : ¬ v.x 21 1 := (fun w => c31 y5 w)
    let z12 : ¬ v.x 1 25 := (fun w => c28 y5 w)
    let z21 : ¬ v.x 17 13 := (fun w => c1062 w z12 z73)
    let y8 : v.x 11 7 := obtainBit (fun w => c1173 w z73)
    let z3 : ¬ v.x 3 1 := (fun w => c9 w y5)
    let z33 : ¬ v.t 3 := (fun w => c124 w z3)
    let z22 : ¬ v.x 18 1 := (fun w => c30 y5 w)
    let z48 : ¬ v.t 18 := (fun w => c173 w z22)
    let z93 : ¬ v.g 3 := (fun w => c249 z33 z48 w)
    let z34 : ¬ v.t 4 := (fun w => c886 y8 (fun w => c250 z33 z48 z93 w) w)
    let z4 : ¬ v.x 5 7 := (fun w => c18 w y8)
    let z23 : ¬ v.x 20 7 := (fun w => c47 y8 w)
    let z11 : ¬ v.x 1 7 := (fun w => c27 y5 w)
    let z16 : ¬ v.x 7 16 := (fun w => c45 y8 w)
    let z98 : ¬ v.g 8 := (fun w => c1005 z34 w)
    let z7 : ¬ v.x 9 7 := (fun w => c35 w y8)
    let z26 : ¬ v.x 24 7 := (fun w => c48 y8 w)
    let z10 : ¬ v.x 14 1 := (fun w => c26 y5 w)
    let z13 : ¬ v.x 1 28 := (fun w => c29 y5 w)
    let z210 : ¬ (v.x 1 28 ∧ ¬ v.l 1) := (fun w => c686 w z13)
    let z29 : ¬ v.x 29 1 := (fun w => c32 y5 w)
    let z229 : ¬ (v.x 1 25 ∧ ¬ v.l 1) := (fun w => c733 w z12)
    let y37 : v.t 7 := obtainBit (fun w => c137 y8 w)
    let y36 : v.t 6 := obtainBit (fun w => c133 y5 w)
    let z35 : ¬ v.t 5 := (fun w => c130 w z4)
    let z50 : ¬ v.t 20 := (fun w => c177 w z23)
    let z96 : ¬ v.g 6 := (fun w => c284 z35 z50 (fun w => c283 z35 z50 w) w)
    let y97 : v.g 7 := obtainBit (fun w => c305 y36 (fun w => c179 w z24) z96 w)
    let z231 : ¬ (v.x 1 25 ∧ v.l 1) := (fun w => c739 w z12)
    let z199 : ¬ (v.x 1 28 ∧ v.l 1) := (fun w => c663 w z13)
    let z91 : ¬ v.g 1 := (fun w => c1187 w (fun w => c791 w z24) z21 (fun w => c128 w z34) z4 z23 (fun w => c658 w z11) (fun w => c665 w z16) (fun w => c1128 w z98 (fun w => c351 (fun w => c147 w z7) (fun w => c185 w z26) w)) (fun w => c678 w z3) (fun w => c682 w z10) z210 (fun w => c690 w z22) (fun w => c694 w z29) (fun w => c129 w z34) (fun w => c46 y8 w) z229 (fun w => c480 w (fun w => c182 w (fun w => c325 y37 w y97 z98))) (fun w => c779 w z16) (fun w => c486 w z26) (fun w => c473 w (fun w => c44 y8 w)) (fun w => c455 w y37) (fun w => c488 w (fun w => c49 y8 w)) z231 (fun w => c656 w z10) z199 (fun w => c776 w z11) (fun w => c465 w z7) (fun w => c671 w z29) z96 y36 y97 (fun w => c684 w z11) (fun w => c688 w z16) z93 (fun w => c169 w z16) y31)
    let y2 : v.x 2 13 := obtainBit (fun w => c1120 y31 z91 z21 z210 z229 y97 w z199 z231)
    c987 (obtainBit (fun w => c424 (obtainBit (fun w => c162 y2 w)) (fun w => c194 w z13) w (fun w => c436 (fun w => c165 w z10) (fun w => c196 w z29) w))) z12 z73 (fun w => c7 y2 w)
  have c1189 : v.l 7 → ¬ (v.x 7 10 ∧ ¬ v.l 7) → ¬ (¬ v.t 7 ∧ ¬ v.l 7) → ¬ v.x 8 4 → ¬ (v.x 10 22 ∧ ¬ v.l 22) → ¬ v.x 1 25 → ¬ v.x 4 25 → ¬ (v.x 7 16 ∧ v.l 7) → ¬ (v.x 5 7 ∧ v.l 7) → ¬ (v.x 20 7 ∧ v.l 7) → ¬ (v.x 9 7 ∧ ¬ v.l 7) → ¬ (v.x 1 7 ∧ v.l 7) → ¬ (¬ v.t 28 ∧ ¬ v.l 28) → ¬ v.x 23 4 → ¬ v.x 0 10 → ¬ (v.x 24 7 ∧ ¬ v.l 7) → ¬ v.x 15 10 → ¬ (v.x 10 13 ∧ v.l 13) → v.g 7 → False := fun y67 z115 z106 z6 z118 z12 z14 z134 z109 z119 z111 z131 z182 z25 z1 z121 z20 z224 y97 =>
    let y73 : v.l 13 := obtainBit (fun w => c1188 w)
    c541 (obtainBit (fun w => c772 z106 (fun w => c624 w y73) (fun w => c460 w (obtainBit (fun w => c331 y67 w y97))) z182 z1 (fun w => c628 w y73) z109 z6 z111 (fun w => c468 w y67) z131 z12 (fun w => c629 w (fun w => c1136 w y97)) z14 z115 z134 w z224 z118 z20 (fun w => c1011 w) z119 z25 z121 (fun w => c489 w y67))) (fun w => c914 w (fun w => c1113 w y97) (fun w => c126 w z6 z14 z25))
  have c1190 : ¬ v.x 27 10 → ¬ v.g 12 → ¬ v.x 10 13 → ¬ v.x 1 25 → ¬ v.x 4 25 → ¬ (v.x 11 7 ∧ v.l 7) → ¬ (v.x 7 16 ∧ ¬ v.l 7) → ¬ (v.x 1 7 ∧ ¬ v.l 7) → ¬ (v.x 5 7 ∧ ¬ v.l 7) → ¬ (¬ v.t 7 ∧ v.l 7) → ¬ v.x 8 4 → ¬ (v.x 7 10 ∧ v.l 7) → ¬ (v.x 20 7 ∧ ¬ v.l 7) → ¬ (v.x 24 7 ∧ v.l 7) → ¬ (v.x 9 7 ∧ v.l 7) → ¬ (v.x 7 19 ∧ ¬ v.l 7) → ¬ (v.x 26 7 ∧ v.l 7) → ¬ v.x 23 4 → ¬ (¬ v.t 22 ∧ v.l 22) → v.g 13 → False := fun z28 z102 z18 z12 z14 z130 z116 z113 z127 z124 z6 z133 z136 z138 z129 z158 z139 z25 z126 y103 =>
    let y42 : v.t 12 := obtainBit (fun w => c403 w (fun w => c192 w z28) z102 y103)
    let y72 : v.l 12 := obtainBit (fun w => c413 y103 w y42 (obtainBit (fun w => c986 z102 y103 z12 z18 w)))
    c775 z124 (fun w => c618 w y42) z126 (fun w => c621 w (fun w => c418 y72 w z102)) (fun w => c929 w y103) z127 z6 z129 z130 (fun w => c766 w y72) z113 z12 z14 z133 z116 z158 z18 (fun w => c515 w (fun w => c877 w z102 y103)) (fun w => c893 w z102 y103) z136 z25 z138 z139 (fun w => c767 w z28)
  have c1191 : ¬ v.g 12 → ¬ v.l 7 → ¬ v.x 1 25 → ¬ (v.x 1 7 ∧ ¬ v.l 7) → ¬ v.x 4 25 → ¬ (v.x 5 7 ∧ ¬ v.l 7) → ¬ v.x 8 4 → ¬ (v.x 7 16 ∧ ¬ v.l 7) → ¬ (v.x 20 7 ∧ ¬ v.l 7) → ¬ v.x 10 13 → ¬ v.x 23 4 → v.g 7 → v.g 13 → False := fun z102 z67 z12 z113 z14 z127 z6 z116 z136 z18 z25 y97 y103 =>
    let z124 : ¬ (¬ v.t 7 ∧ v.l 7) := (fun w => c494 w z67)
    let y73 : v.l 13 := obtainBit (fun w => c986 z102 y103 z12 z18 w)
    let z82 : ¬ v.l 22 := (fun w => c329 z67 w y97)
    let z126 : ¬ (¬ v.t 22 ∧ v.l 22) := (fun w => c498 w z82)
    let z129 : ¬ (v.x 9 7 ∧ v.l 7) := (fun w => c504 w z67)
    let z130 : ¬ (v.x 11 7 ∧ v.l 7) := (fun w => c506 w z67)
    let z133 : ¬ (v.x 7 10 ∧ v.l 7) := (fun w => c512 w z67)
    let z138 : ¬ (v.x 24 7 ∧ v.l 7) := (fun w => c522 w z67)
    let z158 : ¬ (v.x 7 19 ∧ ¬ v.l 7) := (fun w => c565 w (fun w => c914 w (fun w => c1113 w y97) (fun w => c126 w z6 z14 z25)))
    let z139 : ¬ (v.x 26 7 ∧ v.l 7) := (fun w => c524 w z67)
    let z9 : ¬ v.x 12 10 := (fun w => c54 w (obtainBit (fun w => c1190 w z102 z18 z12 z14 z130 z116 z113 z127 z124 z6 z133 z136 z138 z129 z158 z139 z25 z126 y103)))
    c768 (obtainBit (fun w => c775 z124 (fun w => c955 w y103 y73) z126 (fun w => c961 w z102 y103 y73) (fun w => c929 w y103) z127 z6 z129 z130 (fun w => c765 w z9) z113 z12 z14 z133 z116 z158 z18 (fun w => c516 w z82) (fun w => c893 w z102 y103) z136 z25 z138 z139 w)) (obtainBit (fun w => c412 (fun w => c415 y103 w (fun w => c159 w z9) y73) w z102))
  have c1192 : v.x 27 10 → v.g 12 → v.g 13 → False := fun y28 y102 y103 =>
    c406 (fun w => c159 w (fun w => c54 w y28)) (obtainBit (fun w => c193 y28 w)) y102 y103
  have c1193 : v.g 12 → v.g 13 → False := fun y102 y103 =>
    let z57 : ¬ v.t 27 := (fun w => c192 w (fun w => c1192 w y102 y103))
    c408 (obtainBit (fun w => c402 w z57 y102)) z57 y102 y103
  have c1194 : v.x 7 16 → ¬ v.t 25 → v.t 10 → ¬ v.g 9 → False := fun y16 z55 y40 z99 =>
    c385 (fun w => c157 w (fun w => c45 w y16)) (fun w => c190 w (fun w => c93 y16 w)) (obtainBit (fun w => c373 y40 z55 (fun w => c352 (fun w => c147 w (fun w => c38 w y16)) (fun w => c185 w (fun w => c92 y16 w)) z99 w) w))
  have c1195 : v.x 11 7 → ¬ v.x 1 25 → ¬ v.x 4 25 → ¬ v.x 8 4 → ¬ v.x 10 13 → ¬ v.x 23 4 → v.g 7 → v.g 13 → False := fun y8 z12 z14 z6 z18 z25 y97 y103 =>
    let z16 : ¬ v.x 7 16 := (fun w => c45 y8 w)
    let z4 : ¬ v.x 5 7 := (fun w => c18 w y8)
    let z23 : ¬ v.x 20 7 := (fun w => c47 y8 w)
    let z11 : ¬ v.x 1 7 := (fun w => c43 y8 w)
    let z67 : ¬ v.l 7 := (fun w => c1189 w (fun w => c473 w (fun w => c44 y8 w)) (fun w => c455 w (obtainBit (fun w => c137 y8 w))) z6 (fun w => c480 w (fun w => c971 w y103)) z12 z14 (fun w => c513 w z16) (fun w => c461 w z4) (fun w => c482 w z23) (fun w => c465 w (fun w => c35 w y8)) (fun w => c507 w z11) (fun w => c626 w (obtainBit (fun w => c433 (obtainBit (fun w => c987 y103 z12 w z18)) w y103))) z25 (fun w => c929 w y103) (fun w => c486 w (fun w => c48 y8 w)) (fun w => c930 w y103) (fun w => c720 w z18) y97)
    c1191 (fun w => c1193 w y103) z67 z12 (fun w => c469 w z11) z14 (fun w => c499 w z4) z6 (fun w => c475 w z16) (fun w => c517 w z23) z18 z25 y97 y103
  have c1196 : ¬ v.x 1 25 → ¬ (v.x 27 10 ∧ ¬ v.l 27) → ¬ v.x 10 13 → ¬ (v.x 12 10 ∧ ¬ v.l 12) → ¬ v.x 4 25 → ¬ v.x 8 4 → ¬ v.x 23 4 → v.g 7 → v.g 13 → False := fun z12 z241 z18 z240 z14 z6 z25 y97 y103 =>
    let y73 : v.l 13 := obtainBit (fun w => c987 y103 z12 w z18)
    let z20 : ¬ v.x 15 10 := (fun w => c930 w y103)
    let z8 : ¬ v.x 11 7 := (fun w => c1195 w z12 z14 z6 z18 z25 y97 y103)
    let z55 : ¬ v.t 25 := (fun w => c187 w z12 z14)
    let y40 : v.t 10 := obtainBit (fun w => c867 w y103)
    let z38 : ¬ v.t 8 := (fun w => c145 w z6)
    let z53 : ¬ v.t 23 := (fun w => c183 w z25)
    let z16 : ¬ v.x 7 16 := (fun w => c1194 w z55 y40 (fun w => c335 z38 z53 (fun w => c334 z38 z53 w) w))
    let z13 : ¬ v.x 1 28 := (fun w => c1136 w y97)
    let z181 : ¬ (¬ v.t 13 ∧ ¬ v.l 13) := (fun w => c623 w (obtainBit (fun w => c419 w (fun w => c194 w z13) y103)))
    let z186 : ¬ (v.x 17 13 ∧ ¬ v.l 13) := (fun w => c1011 w)
    let y27 : v.x 26 7 := obtainBit (fun w => c946 y103 w z8 (fun w => c543 w z18) y73 (fun w => c534 w z12) z181 (fun w => c561 w z12) (fun w => c631 w z18) z186)
    let z11 : ¬ v.x 1 7 := (fun w => c70 w y27)
    let z4 : ¬ v.x 5 7 := (fun w => c1123 w z55 (fun w => c157 w z8) y40)
    let z19 : ¬ v.x 10 22 := (fun w => c971 w y103)
    let y37 : v.t 7 := obtainBit (fun w => c317 w (fun w => c181 w z19) y97)
    let z102 : ¬ v.g 12 := (fun w => c1193 w y103)
    let z15 : ¬ v.x 7 10 := (fun w => c882 w z102 y103)
    let z23 : ¬ v.x 20 7 := (fun w => c107 w y27)
    let z26 : ¬ v.x 24 7 := (fun w => c109 w y27)
    let z7 : ¬ v.x 9 7 := (fun w => c42 w y27)
    let z17 : ¬ v.x 7 19 := (fun w => c914 w (fun w => c1113 w y97) (fun w => c126 w z6 z14 z25))
    let z1 : ¬ v.x 0 10 := (fun w => c929 w y103)
    c954 (obtainBit (fun w => c953 w (fun w => c955 w y103 y73) z12 z18 z25 z20 z14 (fun w => c505 w z8) (fun w => c475 w z16) (fun w => c469 w z11) (fun w => c499 w z4) (fun w => c493 w y37) z6 (fun w => c511 w z15) (fun w => c515 w z19) (fun w => c517 w z23) (fun w => c521 w z26) (fun w => c503 w z7) (fun w => c565 w z17) z1 (fun w => c961 w z102 y103 y73) z240 z241 y97)) z12 z14 z6 z20 z25 (fun w => c626 w (obtainBit (fun w => c433 y73 w y103))) (fun w => c461 w z4) (fun w => c455 w y37) (fun w => c467 w z8) (fun w => c473 w z15) (fun w => c480 w z19) (fun w => c482 w z23) (fun w => c486 w z26) (fun w => c465 w z7) (fun w => c507 w z11) (fun w => c513 w z16) (fun w => c541 w z17) z181 z1 (fun w => c628 w y73) (fun w => c629 w z13) z186 (fun w => c720 w z18) y97
  have c1197 : v.x 1 25 → v.g 7 → False := fun y12 y97 =>
    let z36 : ¬ v.t 6 := (fun w => c132 w (fun w => c28 w y12))
    let z51 : ¬ v.t 21 := (fun w => c179 w (fun w => c75 y12 w))
    c301 z36 z51 (fun w => c300 z36 z51 w) y97
  have c1198 : v.g 7 → ¬ v.x 23 4 → ¬ v.x 8 4 → ¬ v.x 10 13 → ¬ v.x 4 25 → v.t 13 → False := fun y97 z25 z6 z18 z14 y43 =>
    let y103 : v.g 13 := obtainBit (fun w => c1042 y43 y97 w)
    let z102 : ¬ v.g 12 := (fun w => c1193 w y103)
    let z12 : ¬ v.x 1 25 := (fun w => c1197 w y97)
    let y73 : v.l 13 := obtainBit (fun w => c1188 w)
    let z55 : ¬ v.t 25 := (fun w => c187 w z12 z14)
    let z8 : ¬ v.x 11 7 := (fun w => c1195 w z12 z14 z6 z18 z25 y97 y103)
    let y40 : v.t 10 := obtainBit (fun w => c863 w z102 y103)
    let z4 : ¬ v.x 5 7 := (fun w => c1123 w z55 (fun w => c157 w z8) y40)
    let z19 : ¬ v.x 10 22 := (fun w => c877 w z102 y103)
    let z181 : ¬ (¬ v.t 13 ∧ ¬ v.l 13) := (fun w => c623 w y43)
    let z186 : ¬ (v.x 17 13 ∧ ¬ v.l 13) := (fun w => c1011 w)
    let y27 : v.x 26 7 := obtainBit (fun w => c946 y103 w z8 (fun w => c543 w z18) y73 (fun w => c534 w z12) z181 (fun w => c561 w z12) (fun w => c631 w z18) z186)
    let z23 : ¬ v.x 20 7 := (fun w => c107 w y27)
    let z11 : ¬ v.x 1 7 := (fun w => c70 w y27)
    let z38 : ¬ v.t 8 := (fun w => c145 w z6)
    let z53 : ¬ v.t 23 := (fun w => c183 w z25)
    let z16 : ¬ v.x 7 16 := (fun w => c1194 w z55 y40 (fun w => c335 z38 z53 (fun w => c334 z38 z53 w) w))
    let z67 : ¬ v.l 7 := (fun w => c954 w z12 z14 z6 (fun w => c893 w z102 y103) z25 (fun w => c626 w (obtainBit (fun w => c433 y73 w y103))) (fun w => c461 w z4) (fun w => c455 w (obtainBit (fun w => c317 w (fun w => c181 w z19) y97))) (fun w => c467 w z8) (fun w => c473 w (fun w => c882 w z102 y103)) (fun w => c480 w z19) (fun w => c482 w z23) (fun w => c486 w (fun w => c109 w y27)) (fun w => c465 w (fun w => c42 w y27)) (fun w => c507 w z11) (fun w => c513 w z16) (fun w => c541 w (fun w => c914 w (fun w => c1113 w y97) (fun w => c126 w z6 z14 z25))) z181 (fun w => c929 w y103) (fun w => c628 w y73) (fun w => c629 w (fun w => c1136 w y97)) z186 (fun w => c720 w z18) y97)
    c1191 z102 z67 z12 (fun w => c469 w z11) z14 (fun w => c499 w z4) z6 (fun w => c475 w z16) (fun w => c517 w z23) z18 z25 y97 y103
  have c1199 : v.g 13 → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ (v.x 1 25 ∧ v.l 25) → ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) → ¬ v.g 7 → ¬ v.g 8 → False := fun y103 z144 z148 z156 z185 z97 z98 =>
    let z37 : ¬ v.t 7 := (fun w => c322 w (fun w => c181 w (fun w => c971 w y103)) z97 z98)
    let y73 : v.l 13 := obtainBit (fun w => c1188 w)
    c946 y103 (fun w => c144 w z37) (fun w => c137 w z37) z148 y73 z144 (fun w => c624 w y73) z156 z185 (fun w => c1011 w)
  have c1200 : ¬ v.l 2 → ¬ v.x 7 16 → ¬ v.x 6 1 → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ (v.x 17 13 ∧ (v.l 17 ↔ v.l 13)) → ¬ v.x 1 25 → ¬ v.x 18 1 → ¬ v.x 3 1 → ¬ (¬ v.t 13 ∧ v.l 13) → ¬ v.x 1 7 → ¬ (v.x 1 28 ∧ v.l 28) → v.g 2 → ¬ v.x 21 1 → ¬ v.x 0 10 → ¬ v.x 15 10 → False := fun z62 z16 z5 z188 z225 z12 z22 z3 z187 z11 z190 y92 z24 z1 z20 =>
    let y73 : v.l 13 := obtainBit (fun w => c1179 z24 (fun w => c654 w z5) w (fun w => c680 w z5) (fun w => c132 w z5))
    c732 (fun w => c727 w z62) z187 (fun w => c729 w (fun w => c244 z62 w y92)) z188 z1 (fun w => c719 w z62 y73) z3 z5 z11 z12 z190 z16 (fun w => c731 w y73) z20 z225 z22 z24
  have c1201 : ¬ v.t 22 → v.g 2 → v.t 13 → ¬ v.x 10 13 → ¬ v.g 1 → ¬ (v.x 1 25 ∧ v.l 1) → ¬ (v.x 17 13 ∧ (v.l 17 ↔ v.l 13)) → ¬ v.x 1 25 → ¬ v.t 25 → ¬ v.g 9 → ¬ v.g 7 → ¬ v.g 8 → False := fun z52 y92 y43 z18 z91 z231 z225 z12 z55 z99 z97 z98 =>
    let z37 : ¬ v.t 7 := (fun w => c322 w z52 z97 z98)
    let z16 : ¬ v.x 7 16 := (fun w => c140 w z37)
    let y31 : v.t 1 := obtainBit (fun w => c216 w (fun w => c169 w z16) z91 y92)
    let z187 : ¬ (¬ v.t 13 ∧ v.l 13) := (fun w => c637 w y43)
    let z103 : ¬ v.g 13 := (fun w => c1199 w (fun w => c534 w z12) (fun w => c543 w z18) (fun w => c561 w z12) (fun w => c631 w z18) z97 z98)
    let z5 : ¬ v.x 6 1 := (fun w => c835 w z103 y43)
    let y73 : v.l 13 := obtainBit (fun w => c1188 w)
    let z88 : ¬ v.l 28 := (fun w => c435 y73 w z103)
    let z188 : ¬ (¬ v.t 28 ∧ v.l 28) := (fun w => c640 w z88)
    let z22 : ¬ v.x 18 1 := (fun w => c989 w z103 y43)
    let z3 : ¬ v.x 3 1 := (fun w => c988 w z103 y43)
    let z11 : ¬ v.x 1 7 := (fun w => c138 w z37)
    let z24 : ¬ v.x 21 1 := (fun w => c1002 w z103 y43)
    let z40 : ¬ v.t 10 := (fun w => c1081 z37 w (fun w => c385 (fun w => c157 w (fun w => c137 w z37)) (fun w => c190 w (fun w => c144 w z37)) w) z12 (fun w => c266 (fun w => c1140 z98 (fun w => c189 w z55) z99 w) (fun w => c175 w (fun w => c141 w z37)) w))
    let z1 : ¬ v.x 0 10 := (fun w => c150 w z40)
    let z20 : ¬ v.x 15 10 := (fun w => c155 w z40)
    let y61 : v.l 1 := obtainBit (fun w => c226 y92 w y31 (obtainBit (fun w => c1200 w z16 z5 z188 z225 z12 z22 z3 z187 z11 (fun w => c644 w z88) y92 z24 z1 z20)))
    c741 (fun w => c674 w y31) z187 (fun w => c677 w (fun w => c231 y61 w z91)) z188 z1 (fun w => c628 w y73) (fun w => c678 w z3) (fun w => c680 w z5) (fun w => c683 w y61) (fun w => c684 w z11) z231 (fun w => c736 w y61 z88) (fun w => c688 w z16) (fun w => c730 w z18) z20 (fun w => c1011 w) (fun w => c690 w z22) (fun w => c692 w z24) (fun w => c695 w y61)
  have c1202 : ¬ v.x 1 25 → ¬ v.g 9 → ¬ v.g 1 → ¬ (v.x 17 13 ∧ (v.l 17 ↔ v.l 13)) → ¬ v.x 4 25 → v.t 13 → ¬ v.x 10 13 → ¬ v.g 7 → ¬ v.g 8 → v.t 2 → ¬ v.t 17 → False := fun z12 z99 z91 z225 z14 y43 z18 z97 z98 y32 z47 =>
    let z55 : ¬ v.t 25 := (fun w => c187 w z12 z14)
    let z103 : ¬ v.g 13 := (fun w => c1199 w (fun w => c534 w z12) (fun w => c543 w z18) (fun w => c561 w z12) (fun w => c631 w z18) z97 z98)
    let z3 : ¬ v.x 3 1 := (fun w => c988 w z103 y43)
    let z22 : ¬ v.x 18 1 := (fun w => c989 w z103 y43)
    let y92 : v.g 2 := obtainBit (fun w => c237 y32 z47 w (fun w => c249 (fun w => c124 w z3) (fun w => c173 w z22) w))
    let z231 : ¬ (v.x 1 25 ∧ v.l 1) := (fun w => c739 w z12)
    let y19 : v.x 10 22 := obtainBit (fun w => c181 (obtainBit (fun w => c1201 w y92 y43 z18 z91 z231 z225 z12 z55 z99 z97 z98)) w)
    let z16 : ¬ v.x 7 16 := (fun w => c1194 w z55 (obtainBit (fun w => c154 y19 w)) z99)
    let y31 : v.t 1 := obtainBit (fun w => c216 w (fun w => c169 w z16) z91 y92)
    let z187 : ¬ (¬ v.t 13 ∧ v.l 13) := (fun w => c637 w y43)
    let z5 : ¬ v.x 6 1 := (fun w => c835 w z103 y43)
    let y73 : v.l 13 := obtainBit (fun w => c1188 w)
    let z88 : ¬ v.l 28 := (fun w => c435 y73 w z103)
    let z188 : ¬ (¬ v.t 28 ∧ v.l 28) := (fun w => c640 w z88)
    let z11 : ¬ v.x 1 7 := (fun w => c1171 w y43 z103)
    let z24 : ¬ v.x 21 1 := (fun w => c1002 w z103 y43)
    let z1 : ¬ v.x 0 10 := (fun w => c4 w y19)
    let z20 : ¬ v.x 15 10 := (fun w => c101 y19 w)
    let y61 : v.l 1 := obtainBit (fun w => c226 y92 w y31 (obtainBit (fun w => c1200 w z16 z5 z188 z225 z12 z22 z3 z187 z11 (fun w => c644 w z88) y92 z24 z1 z20)))
    c741 (fun w => c674 w y31) z187 (fun w => c677 w (fun w => c231 y61 w z91)) z188 z1 (fun w => c628 w y73) (fun w => c678 w z3) (fun w => c680 w z5) (fun w => c683 w y61) (fun w => c684 w z11) z231 (fun w => c736 w y61 z88) (fun w => c688 w z16) (fun w => c730 w z18) z20 (fun w => c634 w (fun w => c172 w z47)) (fun w => c690 w z22) (fun w => c692 w z24) (fun w => c695 w y61)
  have c1203 : ¬ v.x 23 4 → ¬ v.x 8 4 → ¬ v.g 1 → ¬ (v.x 17 13 ∧ (v.l 17 ↔ v.l 13)) → ¬ v.x 4 25 → ¬ v.x 10 13 → v.t 2 → ¬ v.t 17 → v.t 13 → False := fun z25 z6 z91 z225 z14 z18 y32 z47 y43 =>
    let z38 : ¬ v.t 8 := (fun w => c145 w z6)
    let z53 : ¬ v.t 23 := (fun w => c183 w z25)
    let z98 : ¬ v.g 8 := (fun w => c334 z38 z53 w)
    let z97 : ¬ v.g 7 := (fun w => c1198 w z25 z6 z18 z14 y43)
    let y12 : v.x 1 25 := obtainBit (fun w => c1202 w (fun w => c335 z38 z53 z98 w) z91 z225 z14 y43 z18 z97 z98 y32 z47)
    let z37 : ¬ v.t 7 := (fun w => c322 w (fun w => c181 w (fun w => c971 w (obtainBit (fun w => c424 y43 (fun w => c194 w (fun w => c72 y12 w)) w (fun w => c436 (fun w => c165 w (fun w => c56 w y12)) (fun w => c196 w (fun w => c76 y12 w)) w))))) z97 z98)
    c942 y12 (fun w => c144 w z37) (fun w => c137 w z37) (fun w => c631 w z18) (fun w => c634 w (fun w => c172 w z47)) (fun w => c543 w z18) (obtainBit (fun w => c1188 w)) y43
  have c1204 : v.x 1 25 → v.t 4 → v.t 13 → False := fun y12 y34 y43 =>
    c424 y43 (fun w => c194 w (fun w => c72 y12 w)) (fun w => c887 y12 y34 w) (fun w => c436 (fun w => c165 w (fun w => c56 w y12)) (fun w => c196 w (fun w => c76 y12 w)) w)
  have c1205 : ¬ v.g 13 → v.t 4 → ¬ v.t 25 → ¬ (v.x 4 25 ∧ ¬ v.l 4) → v.t 13 → False := fun z103 y34 z55 z132 y43 =>
    let z33 : ¬ v.t 3 := (fun w => c124 w (fun w => c988 w z103 y43))
    let z48 : ¬ v.t 18 := (fun w => c173 w (fun w => c989 w z103 y43))
    let z94 : ¬ v.g 4 := (fun w => c250 z33 z48 (fun w => c249 z33 z48 w) w)
    let z27 : ¬ v.x 26 7 := (fun w => c885 w z94 y34)
    let z8 : ¬ v.x 11 7 := (fun w => c886 w z94 y34)
    c154 (obtainBit (fun w => c181 (obtainBit (fun w => c1103 (obtainBit (fun w => c849 w z94 y34)) z94 z27 z132 (fun w => c883 w z94 y34) z8 (fun w => c1166 w y34) (fun w => c835 w z103 y43) (fun w => c1002 w z103 y43) (fun w => c453 w y34) z55 w (fun w => c1042 y43 w z103))) w)) (fun w => c990 w z55 (fun w => c385 (fun w => c157 w z8) (fun w => c190 w z27) w) y34 z94)
  have c1206 : (v.x 12 10 ∧ ¬ v.l 12) → v.g 13 → False := fun y240 y103 =>
    c413 y103 (fun w => c766 y240 w) (obtainBit (fun w => c160 (obtainBit (fun w => c765 y240 w)) w)) (obtainBit (fun w => c1188 w))
  have c1207 : (v.x 27 10 ∧ ¬ v.l 27) → v.g 13 → False := fun y241 y103 =>
    let y28 : v.x 27 10 := obtainBit (fun w => c767 y241 w)
    c415 y103 (obtainBit (fun w => c412 w (fun w => c768 y241 w) (fun w => c1192 y28 w y103))) (fun w => c159 w (fun w => c54 w y28)) (obtainBit (fun w => c1188 w))
  have c1208 : v.x 11 7 → v.t 4 → ¬ v.x 10 13 → ¬ v.x 0 10 → ¬ (v.x 8 4 ∧ v.l 4) → ¬ v.x 15 10 → ¬ (¬ v.t 27 ∧ v.l 27) → ¬ (v.x 4 25 ∧ v.l 4) → ¬ (v.x 12 10 ∧ ¬ v.l 12) → ¬ (¬ v.t 12 ∧ v.l 12) → ¬ (v.x 27 10 ∧ ¬ v.l 27) → ¬ (v.x 4 25 ∧ ¬ v.l 4) → ¬ (¬ v.t 28 ∧ ¬ v.l 28) → ¬ (v.x 1 28 ∧ ¬ v.l 28) → False := fun y8 y34 z18 z1 z110 z20 z180 z114 z240 z179 z241 z132 z182 z184 =>
    let y94 : v.g 4 := obtainBit (fun w => c886 y8 w y34)
    let z5 : ¬ v.x 6 1 := (fun w => c902 w y94)
    let y73 : v.l 13 := obtainBit (fun w => c1184 z5 w)
    let z17 : ¬ v.x 7 19 := (fun w => c46 y8 w)
    let z16 : ¬ v.x 7 16 := (fun w => c45 y8 w)
    let z11 : ¬ v.x 1 7 := (fun w => c43 y8 w)
    let y64 : v.l 4 := obtainBit (fun w => c959 w z180 z18 (fun w => c591 w z17) z1 z20 z16 (fun w => c491 w y34) z114 z110 z179 z11 z240 z241 y94)
    c860 (obtainBit (fun w => c758 (fun w => c453 w y34) (fun w => c624 w y73) (fun w => c458 w (obtainBit (fun w => c280 y64 w y94))) z182 z1 (fun w => c628 w y73) z5 (fun w => c502 w y64) z11 w z184 z132 z16 (fun w => c581 w z17) (fun w => c720 w z18) z20 (fun w => c1011 w) (fun w => c898 w y94) (fun w => c520 w y64))) y94
  have c1209 : ¬ v.x 8 4 → ¬ v.x 4 25 → v.t 13 → ¬ v.x 10 13 → ¬ v.g 1 → ¬ (v.x 17 13 ∧ (v.l 17 ↔ v.l 13)) → v.t 2 → ¬ v.t 17 → False := fun z6 z14 y43 z18 z91 z225 y32 z47 =>
    let y34 : v.t 4 := obtainBit (fun w => c129 (obtainBit (fun w => c1203 w z6 z91 z225 z14 z18 y32 z47 y43)) w)
    let z12 : ¬ v.x 1 25 := (fun w => c1204 w y34 y43)
    let z55 : ¬ v.t 25 := (fun w => c187 w z12 z14)
    let z132 : ¬ (v.x 4 25 ∧ ¬ v.l 4) := (fun w => c509 w z14)
    let y103 : v.g 13 := obtainBit (fun w => c1205 w y34 z55 z132 y43)
    let y73 : v.l 13 := obtainBit (fun w => c1188 w)
    let z180 : ¬ (¬ v.t 27 ∧ v.l 27) := (fun w => c961 w (fun w => c1193 w y103) y103 y73)
    let z1 : ¬ v.x 0 10 := (fun w => c929 w y103)
    let z110 : ¬ (v.x 8 4 ∧ v.l 4) := (fun w => c463 w z6)
    let z20 : ¬ v.x 15 10 := (fun w => c930 w y103)
    let z114 : ¬ (v.x 4 25 ∧ v.l 4) := (fun w => c471 w z14)
    let z240 : ¬ (v.x 12 10 ∧ ¬ v.l 12) := (fun w => c1206 w y103)
    let z179 : ¬ (¬ v.t 12 ∧ v.l 12) := (fun w => c955 w y103 y73)
    let z241 : ¬ (v.x 27 10 ∧ ¬ v.l 27) := (fun w => c1207 w y103)
    let y88 : v.l 28 := obtainBit (fun w => c433 y73 w y103)
    let z182 : ¬ (¬ v.t 28 ∧ ¬ v.l 28) := (fun w => c626 w y88)
    let z184 : ¬ (v.x 1 28 ∧ ¬ v.l 28) := (fun w => c630 w y88)
    let z181 : ¬ (¬ v.t 13 ∧ ¬ v.l 13) := (fun w => c623 w y43)
    let z186 : ¬ (v.x 17 13 ∧ ¬ v.l 13) := (fun w => c634 w (fun w => c172 w z47))
    let y27 : v.x 26 7 := obtainBit (fun w => c946 y103 w (fun w => c1208 w y34 z18 z1 z110 z20 z180 z114 z240 z179 z241 z132 z182 z184) (fun w => c543 w z18) y73 (fun w => c534 w z12) z181 (fun w => c561 w z12) (fun w => c631 w z18) z186)
    let z17 : ¬ v.x 7 19 := (fun w => c96 w y27)
    let y40 : v.t 10 := obtainBit (fun w => c867 w y103)
    let z16 : ¬ v.x 7 16 := (fun w => c1194 w z55 y40 (fun w => c866 y40 w))
    let z11 : ¬ v.x 1 7 := (fun w => c1166 w y34)
    let y94 : v.g 4 := obtainBit (fun w => c885 y27 w y34)
    c960 (obtainBit (fun w => c959 w z180 z18 (fun w => c591 w z17) z1 z20 z16 (fun w => c491 w y34) z114 z110 z179 z11 z240 z241 y94)) (fun w => c501 w z6) z11 z16 (fun w => c453 w y34) z1 z182 z132 (fun w => c581 w z17) z181 z20 (fun w => c628 w y73) z184 z186 (fun w => c720 w z18) y94
  have c1210 : ¬ v.x 11 7 → v.t 7 → v.g 13 → ¬ v.x 7 16 → ¬ v.x 1 7 → ¬ (¬ v.t 4 ∧ v.l 4) → ¬ (¬ v.t 4 ∧ ¬ v.l 4) → ¬ v.x 10 13 → v.g 4 → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 1 25 ∧ v.l 25) → False := fun z8 y37 y103 z16 z11 z123 z105 z18 y94 z144 z156 =>
    let z148 : ¬ (v.x 10 13 ∧ ¬ v.l 10) := (fun w => c543 w z18)
    let z185 : ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) := (fun w => c631 w z18)
    let y73 : v.l 13 := obtainBit (fun w => c987 y103 (fun w => c860 w y94) w z18)
    let z181 : ¬ (¬ v.t 13 ∧ ¬ v.l 13) := (fun w => c624 w y73)
    let z186 : ¬ (v.x 17 13 ∧ ¬ v.l 13) := (fun w => c1011 w)
    let y27 : v.x 26 7 := obtainBit (fun w => c946 y103 w z8 z148 y73 z144 z181 z156 z185 z186)
    let z17 : ¬ v.x 7 19 := (fun w => c96 w y27)
    let y40 : v.t 10 := obtainBit (fun w => c867 w y103)
    c964 (fun w => c850 w (obtainBit (fun w => c1199 y103 z144 z148 z156 z185 (fun w => c1113 y94 w) w))) y103 (fun w => c591 w z17) z16 z123 z11 (fun w => c1206 w y103) (fun w => c1207 w y103) y94 z105 (fun w => c581 w z17) z181 z186 (fun w => c720 w z18) z18 y73 (obtainBit (fun w => c191 y27 w)) (fun w => c157 w z8) (fun w => c352 (fun w => c147 w (fun w => c42 w y27)) (fun w => c185 w (fun w => c109 w y27)) (fun w => c866 y40 w) w) y40
  have c1211 : v.g 4 → ¬ (v.x 4 25 ∧ ¬ v.l 4) → ¬ v.x 7 16 → ¬ v.x 10 13 → v.t 4 → ¬ (v.x 4 25 ∧ v.l 4) → v.g 13 → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 1 25 ∧ v.l 25) → v.g 8 → False := fun y94 z132 z16 z18 y34 z114 y103 z144 z156 y98 =>
    let z11 : ¬ v.x 1 7 := (fun w => c1095 w y94)
    let z105 : ¬ (¬ v.t 4 ∧ ¬ v.l 4) := (fun w => c453 w y34)
    let y8 : v.x 11 7 := obtainBit (fun w => c1210 w (obtainBit (fun w => c318 w (fun w => c181 w (fun w => c971 w y103)) (fun w => c1113 y94 w) y98)) y103 z16 z11 (fun w => c491 w y34) z105 z18 y94 z144 z156)
    let z1 : ¬ v.x 0 10 := (fun w => c929 w y103)
    let z20 : ¬ v.x 15 10 := (fun w => c930 w y103)
    let y73 : v.l 13 := obtainBit (fun w => c987 y103 (fun w => c860 w y94) w z18)
    let y88 : v.l 28 := obtainBit (fun w => c433 y73 w y103)
    let z182 : ¬ (¬ v.t 28 ∧ ¬ v.l 28) := (fun w => c626 w y88)
    let z184 : ¬ (v.x 1 28 ∧ ¬ v.l 28) := (fun w => c630 w y88)
    c464 (obtainBit (fun w => c1208 y8 y34 z18 z1 w z20 (fun w => c961 w (fun w => c1193 w y103) y103 y73) z114 (fun w => c1206 w y103) (fun w => c955 w y103 y73) (fun w => c1207 w y103) z132 z182 z184)) (fun w => c963 w z132 z16 z105 z1 z182 z11 (fun w => c581 w (fun w => c46 y8 w)) (fun w => c624 w y73) z20 (fun w => c628 w y73) z184 (fun w => c1011 w) (fun w => c720 w z18) y94)
  have c1212 : ¬ v.x 4 25 → ¬ v.x 10 13 → v.t 13 → ¬ v.g 1 → ¬ (v.x 17 13 ∧ (v.l 17 ↔ v.l 13)) → v.t 2 → ¬ v.t 17 → False := fun z14 z18 y43 z91 z225 y32 z47 =>
    let y6 : v.x 8 4 := obtainBit (fun w => c1209 w z14 y43 z18 z91 z225 y32 z47)
    let y34 : v.t 4 := obtainBit (fun w => c127 y6 w)
    let z12 : ¬ v.x 1 25 := (fun w => c1204 w y34 y43)
    let z55 : ¬ v.t 25 := (fun w => c187 w z12 z14)
    let z132 : ¬ (v.x 4 25 ∧ ¬ v.l 4) := (fun w => c509 w z14)
    let y103 : v.g 13 := obtainBit (fun w => c1205 w y34 z55 z132 y43)
    let y40 : v.t 10 := obtainBit (fun w => c867 w y103)
    let z99 : ¬ v.g 9 := (fun w => c866 y40 w)
    let z144 : ¬ (v.x 1 25 ∧ ¬ v.l 25) := (fun w => c534 w z12)
    let z156 : ¬ (v.x 1 25 ∧ v.l 25) := (fun w => c561 w z12)
    let z94 : ¬ v.g 4 := (fun w => c1211 w z132 (fun w => c1194 w z55 y40 z99) z18 y34 (fun w => c471 w z14) y103 z144 z156 (obtainBit (fun w => c1128 y6 w z99)))
    c946 y103 (fun w => c885 w z94 y34) (fun w => c886 w z94 y34) (fun w => c543 w z18) (obtainBit (fun w => c1188 w)) z144 (fun w => c623 w y43) z156 (fun w => c631 w z18) (fun w => c634 w (fun w => c172 w z47))
  have c1213 : v.g 13 → v.t 4 → ¬ (v.x 10 13 ∧ ¬ v.l 10) → ¬ (v.x 1 25 ∧ ¬ v.l 25) → ¬ (v.x 1 25 ∧ v.l 25) → ¬ (v.x 10 13 ∧ (v.l 10 ↔ v.l 13)) → ¬ v.g 8 → v.t 25 → False := fun y103 y34 z148 z144 z156 z185 z98 y55 =>
    let z8 : ¬ v.x 11 7 := (fun w => c975 y34 y55 y103 w)
    let y73 : v.l 13 := obtainBit (fun w => c1173 z8 w)
    let y27 : v.x 26 7 := obtainBit (fun w => c946 y103 w z8 z148 y73 z144 (fun w => c624 w y73) z156 z185 (fun w => c1011 w))
    c283 (fun w => c130 w (fun w => c25 w y27)) (fun w => c177 w (fun w => c107 w y27)) (obtainBit (fun w => c271 y34 (fun w => c175 w (fun w => c96 w y27)) (fun w => c1113 w (obtainBit (fun w => c1199 y103 z144 z148 z156 z185 w z98))) w))
  have c1214 : v.x 2 13 → ¬ v.g 1 → False := fun y2 z91 =>
    let z18 : ¬ v.x 10 13 := (fun w => c7 y2 w)
    let y43 : v.t 13 := obtainBit (fun w => c162 y2 w)
    let z21 : ¬ v.x 17 13 := (fun w => c8 y2 w)
    let y14 : v.x 4 25 := obtainBit (fun w => c1212 w z18 y43 z91 (fun w => c722 w z21) (obtainBit (fun w => c123 y2 w)) (fun w => c171 w z21))
    let y34 : v.t 4 := obtainBit (fun w => c128 y14 w)
    let z148 : ¬ (v.x 10 13 ∧ ¬ v.l 10) := (fun w => c543 w z18)
    let z12 : ¬ v.x 1 25 := (fun w => c73 w y14)
    let z103 : ¬ v.g 13 := (fun w => c1213 w y34 z148 (fun w => c534 w z12) (fun w => c561 w z12) (fun w => c631 w z18) (fun w => c334 (fun w => c145 w (fun w => c33 w y14)) (fun w => c183 w (fun w => c80 y14 w)) w) (obtainBit (fun w => c189 y14 w)))
    let z33 : ¬ v.t 3 := (fun w => c124 w (fun w => c988 w z103 y43))
    let z48 : ¬ v.t 18 := (fun w => c173 w (fun w => c989 w z103 y43))
    let z94 : ¬ v.g 4 := (fun w => c250 z33 z48 (fun w => c249 z33 z48 w) w)
    c1167 y14 (fun w => c883 w z94 y34) (fun w => c1002 w z103 y43) (fun w => c886 w z94 y34) (fun w => c835 w z103 y43) z148 z94 (fun w => c1042 y43 w z103) (fun w => c567 w z18)
  have c1215 : v.x 6 1 → ¬ v.g 13 → ¬ v.t 16 → ¬ v.g 1 → False := fun y5 z103 z46 z91 =>
    c232 (fun w => c122 w (fun w => c1214 w z91)) (fun w => c171 w (fun w => c164 w (fun w => c835 y5 z103 w))) (obtainBit (fun w => c220 (obtainBit (fun w => c114 y5 w)) z46 z91 w))
  have c1216 : ¬ v.t 13 → ¬ v.g 13 → ¬ v.x 11 7 → ¬ v.g 1 → ¬ v.t 16 → False := fun z43 z103 z8 z91 z46 =>
    let z2 : ¬ v.x 2 13 := (fun w => c162 w z43)
    let z21 : ¬ v.x 17 13 := (fun w => c164 w z43)
    let z31 : ¬ v.t 1 := (fun w => c220 w z46 z91 (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w))
    let z12 : ¬ v.x 1 25 := (fun w => c117 w z31)
    c1161 z103 (fun w => c1112 (fun w => c1121 z31 w) z43 z21 z2 z8 w z103 z12) z8 z2 z21 z91 z12
  have c1217 : ¬ v.t 1 → v.t 13 → ¬ v.g 13 → False := fun z31 y43 z103 =>
    c436 (fun w => c165 w (fun w => c115 w z31)) (fun w => c196 w (fun w => c121 w z31)) (obtainBit (fun w => c424 y43 (fun w => c194 w (fun w => c118 w z31)) z103 w))
  have c1220 : ¬ v.l 2 → ¬ v.x 1 25 → ¬ v.x 6 1 → v.g 2 → ¬ (¬ v.t 28 ∧ v.l 28) → ¬ v.x 18 1 → ¬ v.x 3 1 → ¬ v.x 1 7 → ¬ (v.x 1 28 ∧ v.l 28) → ¬ v.x 21 1 → ¬ v.x 7 16 → v.t 13 → ¬ v.g 1 → ¬ v.t 25 → ¬ v.g 9 → ¬ v.g 8 → ¬ v.g 7 → False := fun z62 z12 z5 y92 z188 z22 z3 z11 z190 z24 z16 y43 z91 z55 z99 z98 z97 =>
    let z77 : ¬ v.l 17 := (fun w => c244 z62 w y92)
    let z2 : ¬ v.x 2 13 := (fun w => c1214 w z91)
    let y73 : v.l 13 := obtainBit (fun w => c1179 z24 (fun w => c654 w z5) w (fun w => c680 w z5) (fun w => c132 w z5))
    let z225 : ¬ (v.x 17 13 ∧ (v.l 17 ↔ v.l 13)) := (fun w => c724 w z77 y73)
    let y19 : v.x 10 22 := obtainBit (fun w => c181 (obtainBit (fun w => c1201 w y92 y43 (fun w => c99 w (obtainBit (fun w => c171 (obtainBit (fun w => c232 (fun w => c122 w z2) w y92)) w))) z91 (fun w => c739 w z12) z225 z12 z55 z99 z97 z98)) w)
    c732 (fun w => c727 w z62) (fun w => c637 w y43) (fun w => c729 w z77) z188 (fun w => c4 w y19) (fun w => c717 w z2) z3 z5 z11 z12 z190 z16 (fun w => c731 w y73) (fun w => c101 y19 w) z225 z22 z24
  have c1221 : ¬ v.x 1 25 → ¬ v.g 13 → ¬ v.x 11 7 → ¬ v.g 1 → ¬ v.x 7 16 → ¬ v.x 4 25 → False := fun z12 z103 z8 z91 z16 z14 =>
    let z46 : ¬ v.t 16 := (fun w => c169 w z16)
    let y43 : v.t 13 := obtainBit (fun w => c1216 w z103 z8 z91 z46)
    let z3 : ¬ v.x 3 1 := (fun w => c988 w z103 y43)
    let z206 : ¬ (v.x 3 1 ∧ v.l 1) := (fun w => c678 w z3)
    let z5 : ¬ v.x 6 1 := (fun w => c1215 w z103 z46 z91)
    let z207 : ¬ (v.x 6 1 ∧ v.l 1) := (fun w => c680 w z5)
    let y31 : v.t 1 := obtainBit (fun w => c1217 w y43 z103)
    let y92 : v.g 2 := obtainBit (fun w => c220 y31 z46 z91 w)
    let y73 : v.l 13 := obtainBit (fun w => c1173 z8 w)
    let z88 : ¬ v.l 28 := (fun w => c435 y73 w z103)
    let z22 : ¬ v.x 18 1 := (fun w => c989 w z103 y43)
    let z11 : ¬ v.x 1 7 := (fun w => c1171 w y43 z103)
    let z24 : ¬ v.x 21 1 := (fun w => c1002 w z103 y43)
    let z55 : ¬ v.t 25 := (fun w => c187 w z12 z14)
    let z34 : ¬ v.t 4 := (fun w => c1205 z103 w z55 (fun w => c509 w z14) y43)
    let z38 : ¬ v.t 8 := (fun w => c145 w (fun w => c127 w z34))
    let z53 : ¬ v.t 23 := (fun w => c183 w (fun w => c129 w z34))
    let z98 : ¬ v.g 8 := (fun w => c334 z38 z53 w)
    let y61 : v.l 1 := obtainBit (fun w => c226 y92 w y31 (obtainBit (fun w => c1220 w z12 z5 y92 (fun w => c640 w z88) z22 z3 z11 (fun w => c644 w z88) z24 z16 y43 z91 z55 (fun w => c335 z38 z53 z98 w) z98 (fun w => c1042 y43 w z103))))
    let z208 : ¬ (v.x 14 1 ∧ ¬ v.l 1) := (fun w => c683 w y61)
    let z209 : ¬ (v.x 1 7 ∧ v.l 1) := (fun w => c684 w z11)
    let z211 : ¬ (v.x 7 16 ∧ v.l 16) := (fun w => c688 w z16)
    let z212 : ¬ (v.x 18 1 ∧ v.l 1) := (fun w => c690 w z22)
    let z213 : ¬ (v.x 21 1 ∧ v.l 1) := (fun w => c692 w z24)
    let z214 : ¬ (v.x 29 1 ∧ ¬ v.l 1) := (fun w => c695 w y61)
    let z228 : ¬ (v.x 10 13 ∧ ¬ v.l 13) := (fun w => c731 w y73)
    let z230 : ¬ (v.x 1 28 ∧ (v.l 1 ↔ v.l 28)) := (fun w => c736 w y61 z88)
    let z231 : ¬ (v.x 1 25 ∧ v.l 1) := (fun w => c739 w z12)
    let z186 : ¬ (v.x 17 13 ∧ ¬ v.l 13) := (fun w => c1011 w)
    let z204 : ¬ (¬ v.t 1 ∧ v.l 1) := (fun w => c674 w y31)
    let z205 : ¬ (¬ v.t 16 ∧ v.l 16) := (fun w => c677 w (fun w => c231 y61 w z91))
    let z18 : ¬ v.x 10 13 := (fun w => c99 w (obtainBit (fun w => c171 (obtainBit (fun w => c232 (fun w => c122 w (fun w => c1214 w z91)) w y92)) w)))
    c144 (obtainBit (fun w => c951 w z8 z206 z207 z208 z209 z211 z212 z213 z214 z228 z230 z231 z186 y43 z204 y73 z205 (fun w => c543 w z18) (fun w => c631 w z18))) (fun w => c952 z103 z98 w (fun w => c300 (fun w => c132 w z5) (fun w => c179 w z24) w) z186 z204 z205 z206 z207 z208 z209 z211 z212 z213 z214 z228 z230 z231 y43 y73)
  have c1222 : ¬ v.g 13 → ¬ v.x 7 16 → ¬ v.g 4 → ¬ v.g 1 → ¬ v.x 11 7 → False := fun z103 z16 z94 z91 z8 =>
    let z46 : ¬ v.t 16 := (fun w => c169 w z16)
    let y43 : v.t 13 := obtainBit (fun w => c1216 w z103 z8 z91 z46)
    let z18 : ¬ v.x 10 13 := (fun w => c99 w (obtainBit (fun w => c171 (obtainBit (fun w => c232 (fun w => c122 w (fun w => c1214 w z91)) w (obtainBit (fun w => c220 (obtainBit (fun w => c1217 w y43 z103)) z46 z91 w)))) w)))
    let y12 : v.x 1 25 := obtainBit (fun w => c1221 w z103 z8 z91 z16 (fun w => c1167 w z16 (fun w => c1002 w z103 y43) z8 (fun w => c1215 w z103 z46 z91) (fun w => c543 w z18) z94 (fun w => c1042 y43 w z103) (fun w => c567 w z18)))
    c436 (fun w => c165 w (fun w => c56 w y12)) (fun w => c196 w (fun w => c76 y12 w)) (obtainBit (fun w => c424 y43 (fun w => c194 w (fun w => c72 y12 w)) z103 w))
  have c1223 : ¬ v.t 7 → v.t 13 → ¬ v.g 4 → ¬ v.g 1 → ¬ v.t 16 → v.t 10 → False := fun z37 y43 z94 z91 z46 y40 =>
    let z8 : ¬ v.x 11 7 := (fun w => c137 w z37)
    let z27 : ¬ v.x 26 7 := (fun w => c144 w z37)
    let y12 : v.x 1 25 := obtainBit (fun w => c1081 z37 y40 (fun w => c385 (fun w => c157 w z8) (fun w => c190 w z27) w) w z94)
    let z18 : ¬ v.x 10 13 := (fun w => c99 w (obtainBit (fun w => c171 (obtainBit (fun w => c232 (fun w => c122 w (fun w => c1214 w z91)) w (obtainBit (fun w => c220 (obtainBit (fun w => c117 y12 w)) z46 z91 w)))) w)))
    c942 y12 z27 z8 (fun w => c631 w z18) (fun w => c1011 w) (fun w => c543 w z18) (obtainBit (fun w => c1173 z8 w)) y43
  have c1224 : v.t 13 → ¬ v.g 7 → ¬ v.g 4 → ¬ v.t 11 → ¬ v.t 22 → v.t 10 → ¬ v.g 1 → ¬ v.t 16 → False := fun y43 z97 z94 z41 z52 y40 z91 z46 =>
    let y34 : v.t 4 := obtainBit (fun w => c1005 w (obtainBit (fun w => c322 (obtainBit (fun w => c1223 w y43 z94 z91 z46 y40)) z52 z97 w)))
    c385 z41 (fun w => c190 w (fun w => c885 w z94 y34)) (obtainBit (fun w => c990 y40 (fun w => c187 w (fun w => c1204 w y34 y43) (fun w => c1102 w z52 z97 z94)) w y34 z94))
  have c1225 : ¬ v.t 13 → ¬ v.t 16 → ¬ v.g 1 → v.g 13 → False := fun z43 z46 z91 y103 =>
    c220 (obtainBit (fun w => c118 (obtainBit (fun w => c194 (obtainBit (fun w => c419 z43 w y103)) w)) w)) z46 z91 (fun w => c232 (fun w => c122 w (fun w => c162 w z43)) (fun w => c171 w (fun w => c164 w z43)) w)
  have c1226 : ¬ v.x 7 16 → ¬ v.g 4 → ¬ v.x 11 7 → ¬ v.g 1 → False := fun z16 z94 z8 z91 =>
    let y103 : v.g 13 := obtainBit (fun w => c1222 w z16 z94 z91 z8)
    let z46 : ¬ v.t 16 := (fun w => c169 w z16)
    let y43 : v.t 13 := obtainBit (fun w => c1225 w z46 z91 y103)
    let z52 : ¬ v.t 22 := (fun w => c181 w (fun w => c971 w y103))
    let y40 : v.t 10 := obtainBit (fun w => c867 w y103)
    let y97 : v.g 7 := obtainBit (fun w => c1224 y43 w z94 (fun w => c157 w z8) z52 y40 z91 z46)
    let z13 : ¬ v.x 1 28 := (fun w => c1136 w y97)
    let z12 : ¬ v.x 1 25 := (fun w => c1197 w y97)
    let z18 : ¬ v.x 10 13 := (fun w => c99 w (obtainBit (fun w => c1120 (obtainBit (fun w => c1121 w y97)) z91 w (fun w => c686 w z13) (fun w => c733 w z12) y97 (fun w => c1214 w z91) (fun w => c663 w z13) (fun w => c739 w z12))))
    let y27 : v.x 26 7 := obtainBit (fun w => c946 y103 w z8 (fun w => c543 w z18) (obtainBit (fun w => c1173 z8 w)) (fun w => c534 w z12) (fun w => c623 w y43) (fun w => c561 w z12) (fun w => c631 w z18) (fun w => c1011 w))
    let z98 : ¬ v.g 8 := (fun w => c323 (obtainBit (fun w => c1223 w y43 z94 z91 z46 y40)) z52 y97 w)
    let z99 : ¬ v.g 9 := (fun w => c866 y40 w)
    let z6 : ¬ v.x 8 4 := (fun w => c1128 w z98 z99)
    c283 (fun w => c130 w (fun w => c25 w y27)) (fun w => c177 w (fun w => c107 w y27)) (obtainBit (fun w => c271 (obtainBit (fun w => c128 (obtainBit (fun w => c1196 z12 (fun w => c1207 w y103) z18 (fun w => c1206 w y103) w z6 (fun w => c184 w (fun w => c337 (fun w => c145 w z6) w z98 z99)) y97 y103)) w)) (fun w => c175 w (fun w => c96 w y27)) z94 w))
  have c1227 : ¬ v.x 1 25 → v.x 7 16 → ¬ v.g 1 → ¬ v.g 4 → ¬ v.g 11 → False := fun z12 y16 z91 z94 z101 =>
    let z34 : ¬ v.t 4 := (fun w => c883 y16 z94 w)
    let z39 : ¬ v.t 9 := (fun w => c147 w (fun w => c38 w y16))
    let z54 : ¬ v.t 24 := (fun w => c185 w (fun w => c92 y16 w))
    let z40 : ¬ v.t 10 := (fun w => c373 w (fun w => c187 w z12 (fun w => c128 w z34)) (fun w => c352 z39 z54 (fun w => c351 z39 z54 w) w) z101)
    let y97 : v.g 7 := obtainBit (fun w => c322 (obtainBit (fun w => c140 y16 w)) (fun w => c181 w (fun w => c154 w z40)) w (fun w => c1005 z34 w))
    c164 (obtainBit (fun w => c1154 y97 z91 w (fun w => c733 w z12) (fun w => c1214 w z91) (fun w => c739 w z12))) (fun w => c1042 w y97 (fun w => c863 z40 (fun w => c386 (fun w => c157 w (fun w => c45 w y16)) (fun w => c190 w (fun w => c93 y16 w)) z101 w) w))
  have c1228 : ¬ v.g 4 → ¬ v.x 11 7 → ¬ v.g 1 → False := fun z94 z8 z91 =>
    let y16 : v.x 7 16 := obtainBit (fun w => c1226 w z94 z8 z91)
    let z41 : ¬ v.t 11 := (fun w => c157 w z8)
    let z56 : ¬ v.t 26 := (fun w => c190 w (fun w => c93 y16 w))
    let z101 : ¬ v.g 11 := (fun w => c385 z41 z56 w)
    let y12 : v.x 1 25 := obtainBit (fun w => c1227 w y16 z91 z94 z101)
    let z5 : ¬ v.x 6 1 := (fun w => c28 w y12)
    let z24 : ¬ v.x 21 1 := (fun w => c75 y12 w)
    let z35 : ¬ v.t 5 := (fun w => c130 w (fun w => c21 w y16))
    let z50 : ¬ v.t 20 := (fun w => c177 w (fun w => c91 y16 w))
    let z97 : ¬ v.g 7 := (fun w => c301 (fun w => c132 w z5) (fun w => c179 w z24) (fun w => c284 z35 z50 (fun w => c283 z35 z50 w) w) w)
    let z34 : ¬ v.t 4 := (fun w => c883 y16 z94 w)
    let z3 : ¬ v.x 3 1 := (fun w => c12 w y12)
    let z22 : ¬ v.x 18 1 := (fun w => c74 y12 w)
    let z11 : ¬ v.x 1 7 := (fun w => c64 w y16)
    c877 (obtainBit (fun w => c181 (obtainBit (fun w => c322 (obtainBit (fun w => c140 y16 w)) w z97 (fun w => c1005 z34 w))) w)) (fun w => c386 z41 z56 z101 w) (obtainBit (fun w => c1026 z34 z94 (fun w => c652 w z3) (fun w => c654 w z5) (fun w => c667 w z22) (fun w => c669 w z24) (fun w => c776 w z11) z97 z8 (fun w => c658 w z11) (fun w => c678 w z3) (fun w => c680 w z5) (fun w => c690 w z22) (fun w => c692 w z24) (fun w => c684 w z11) (obtainBit (fun w => c117 y12 w)) (fun w => c56 w y12) (fun w => c76 y12 w) (fun w => c72 y12 w) (obtainBit (fun w => c188 y12 w)) w))
  have c1229 : ¬ v.t 4 → ¬ v.x 11 7 → ¬ v.g 1 → False := fun z34 z8 z91 =>
    let y94 : v.g 4 := obtainBit (fun w => c1228 w z8 z91)
    c90 (obtainBit (fun w => c1221 (fun w => c860 w y94) (fun w => c971 (obtainBit (fun w => c181 (obtainBit (fun w => c1139 z34 (fun w => c1113 y94 w) w y94)) w)) w) z8 z91 w (fun w => c128 w z34))) (obtainBit (fun w => c175 (obtainBit (fun w => c266 z34 w y94)) w))
  have c1230 : v.t 13 → ¬ v.g 13 → v.g 4 → False := fun y43 z103 y94 =>
    c250 (fun w => c124 w (fun w => c988 w z103 y43)) (fun w => c173 w (fun w => c989 w z103 y43)) (fun w => c909 w y94) y94
  have c1231 : ¬ v.g 13 → ¬ v.x 11 7 → ¬ v.g 1 → False := fun z103 z8 z91 =>
    let y94 : v.g 4 := obtainBit (fun w => c1228 w z8 z91)
    let z43 : ¬ v.t 13 := (fun w => c1230 w z103 y94)
    let z21 : ¬ v.x 17 13 := (fun w => c164 w z43)
    let z2 : ¬ v.x 2 13 := (fun w => c1214 w z91)
    let z12 : ¬ v.x 1 25 := (fun w => c860 w y94)
    c1112 (fun w => c1113 y94 w) z43 z21 z2 z8 (obtainBit (fun w => c1161 z103 w z8 z2 z21 z91 z12)) z103 z12
  have c1232 : ¬ v.t 13 → ¬ v.x 11 7 → ¬ v.g 1 → False := fun z43 z8 z91 =>
    let y103 : v.g 13 := obtainBit (fun w => c1231 w z8 z91)
    let z18 : ¬ v.x 10 13 := (fun w => c163 w z43)
    let y73 : v.l 13 := obtainBit (fun w => c1162 (fun w => c162 w z43) z8 w)
    let z12 : ¬ v.x 1 25 := (fun w => c860 w (obtainBit (fun w => c1228 w z8 z91)))
    c93 (obtainBit (fun w => c169 (obtainBit (fun w => c1225 z43 w z91 y103)) w)) (obtainBit (fun w => c946 y103 w z8 (fun w => c543 w z18) y73 (fun w => c534 w z12) (fun w => c624 w y73) (fun w => c561 w z12) (fun w => c631 w z18) (fun w => c634 w (fun w => c164 w z43))))
  have c1233 : v.x 7 16 → ¬ v.x 1 25 → ¬ v.g 7 → ¬ v.t 22 → ¬ v.t 11 → v.t 10 → False := fun y16 z12 z97 z52 z41 y40 =>
    c187 (obtainBit (fun w => c843 y16 w y40 z41 (fun w => c351 (fun w => c147 w (fun w => c38 w y16)) (fun w => c185 w (fun w => c92 y16 w)) w))) z12 (fun w => c850 w (obtainBit (fun w => c322 (obtainBit (fun w => c140 y16 w)) z52 z97 w)))
  have c1234 : ¬ v.x 11 7 → ¬ v.g 1 → False := fun z8 z91 =>
    let y103 : v.g 13 := obtainBit (fun w => c1231 w z8 z91)
    let y94 : v.g 4 := obtainBit (fun w => c1228 w z8 z91)
    let z12 : ¬ v.x 1 25 := (fun w => c860 w y94)
    let z16 : ¬ v.x 7 16 := (fun w => c1233 w z12 (fun w => c1113 y94 w) (fun w => c181 w (fun w => c971 w y103)) (fun w => c157 w z8) (obtainBit (fun w => c867 w y103)))
    let z18 : ¬ v.x 10 13 := (fun w => c99 w (obtainBit (fun w => c171 (obtainBit (fun w => c232 (fun w => c122 w (fun w => c1214 w z91)) w (obtainBit (fun w => c220 (obtainBit (fun w => c1065 w y94)) (fun w => c169 w z16) z91 w)))) w)))
    let z144 : ¬ (v.x 1 25 ∧ ¬ v.l 25) := (fun w => c534 w z12)
    let z156 : ¬ (v.x 1 25 ∧ v.l 25) := (fun w => c561 w z12)
    let y34 : v.t 4 := obtainBit (fun w => c1229 w z8 z91)
    c144 (obtainBit (fun w => c946 y103 w z8 (fun w => c543 w z18) (obtainBit (fun w => c1173 z8 w)) z144 (fun w => c623 w (obtainBit (fun w => c1232 w z8 z91))) z156 (fun w => c631 w z18) (fun w => c1011 w))) (fun w => c1210 z8 w y103 z16 (fun w => c1095 w y94) (fun w => c491 w y34) (fun w => c453 w y34) z18 y94 z144 z156)
  have c1235 : ¬ v.g 7 → v.g 13 → ¬ v.g 1 → False := fun z97 y103 z91 =>
    let y8 : v.x 11 7 := obtainBit (fun w => c1234 w z91)
    let y98 : v.g 8 := obtainBit (fun w => c322 (obtainBit (fun w => c137 y8 w)) (fun w => c181 w (fun w => c971 w y103)) z97 w)
    let y34 : v.t 4 := obtainBit (fun w => c1005 w y98)
    let y94 : v.g 4 := obtainBit (fun w => c271 y34 (fun w => c175 w (fun w => c46 y8 w)) w (fun w => c283 (fun w => c130 w (fun w => c18 w y8)) (fun w => c177 w (fun w => c47 y8 w)) w))
    let z16 : ¬ v.x 7 16 := (fun w => c45 y8 w)
    let z14 : ¬ v.x 4 25 := (fun w => c850 w y98)
    let z12 : ¬ v.x 1 25 := (fun w => c860 w y94)
    c171 (obtainBit (fun w => c232 (fun w => c122 w (fun w => c1214 w z91)) w (obtainBit (fun w => c220 (obtainBit (fun w => c1065 w y94)) (fun w => c169 w z16) z91 w)))) (fun w => c99 (obtainBit (fun w => c1211 y94 (fun w => c509 w z14) z16 w y34 (fun w => c471 w z14) y103 (fun w => c534 w z12) (fun w => c561 w z12) y98)) w)
  have c1236 : v.g 13 → ¬ v.g 1 → False := fun y103 z91 =>
    let y8 : v.x 11 7 := obtainBit (fun w => c1234 w z91)
    let y37 : v.t 7 := obtainBit (fun w => c137 y8 w)
    let z19 : ¬ v.x 10 22 := (fun w => c971 w y103)
    let y97 : v.g 7 := obtainBit (fun w => c1235 w y103 z91)
    let z7 : ¬ v.x 9 7 := (fun w => c35 w y8)
    let z26 : ¬ v.x 24 7 := (fun w => c48 y8 w)
    let z6 : ¬ v.x 8 4 := (fun w => c1128 w (fun w => c323 y37 (fun w => c181 w z19) y97 w) (fun w => c351 (fun w => c147 w z7) (fun w => c185 w z26) w))
    let z4 : ¬ v.x 5 7 := (fun w => c18 w y8)
    let z35 : ¬ v.t 5 := (fun w => c130 w z4)
    let z23 : ¬ v.x 20 7 := (fun w => c47 y8 w)
    let z50 : ¬ v.t 20 := (fun w => c177 w z23)
    let z95 : ¬ v.g 5 := (fun w => c283 z35 z50 w)
    let z12 : ¬ v.x 1 25 := (fun w => c977 w (fun w => c284 z35 z50 z95 w) y97)
    let z34 : ¬ v.t 4 := (fun w => c271 w (fun w => c175 w (fun w => c46 y8 w)) (fun w => c1113 w y97) z95)
    let z14 : ¬ v.x 4 25 := (fun w => c128 w z34)
    let z16 : ¬ v.x 7 16 := (fun w => c45 y8 w)
    let z11 : ¬ v.x 1 7 := (fun w => c43 y8 w)
    let z25 : ¬ v.x 23 4 := (fun w => c129 w z34)
    let z13 : ¬ v.x 1 28 := (fun w => c1136 w y97)
    let z18 : ¬ v.x 10 13 := (fun w => c99 w (obtainBit (fun w => c1120 (obtainBit (fun w => c1121 w y97)) z91 w (fun w => c686 w z13) (fun w => c733 w z12) y97 (fun w => c1214 w z91) (fun w => c663 w z13) (fun w => c739 w z12))))
    c1191 (fun w => c1193 w y103) (fun w => c1189 w (fun w => c473 w (fun w => c44 y8 w)) (fun w => c455 w y37) z6 (fun w => c480 w z19) z12 z14 (fun w => c513 w z16) (fun w => c461 w z4) (fun w => c482 w z23) (fun w => c465 w z7) (fun w => c507 w z11) (fun w => c626 w (obtainBit (fun w => c433 (obtainBit (fun w => c1188 w)) w y103))) z25 (fun w => c929 w y103) (fun w => c486 w z26) (fun w => c930 w y103) (fun w => c720 w z18) y97) z12 (fun w => c469 w z11) z14 (fun w => c499 w z4) z6 (fun w => c475 w z16) (fun w => c517 w z23) z18 z25 y97 y103
  have c1237 : v.g 7 → ¬ v.g 1 → False := fun y97 z91 =>
    let z13 : ¬ v.x 1 28 := (fun w => c1136 w y97)
    let z12 : ¬ v.x 1 25 := (fun w => c1197 w y97)
    c164 (obtainBit (fun w => c1120 (obtainBit (fun w => c1121 w y97)) z91 w (fun w => c686 w z13) (fun w => c733 w z12) y97 (fun w => c1214 w z91) (fun w => c663 w z13) (fun w => c739 w z12))) (fun w => c1042 w y97 (fun w => c1236 w z91))
  have c1238 : ¬ v.g 1 → False := fun z91 =>
    let y8 : v.x 11 7 := obtainBit (fun w => c1234 w z91)
    let z16 : ¬ v.x 7 16 := (fun w => c45 y8 w)
    let z15 : ¬ v.x 7 10 := (fun w => c44 y8 w)
    let z23 : ¬ v.x 20 7 := (fun w => c47 y8 w)
    let z11 : ¬ v.x 1 7 := (fun w => c43 y8 w)
    let z17 : ¬ v.x 7 19 := (fun w => c46 y8 w)
    let z4 : ¬ v.x 5 7 := (fun w => c18 w y8)
    let z7 : ¬ v.x 9 7 := (fun w => c35 w y8)
    let z39 : ¬ v.t 9 := (fun w => c147 w z7)
    let z26 : ¬ v.x 24 7 := (fun w => c48 y8 w)
    let z54 : ¬ v.t 24 := (fun w => c185 w z26)
    let z27 : ¬ v.x 26 7 := (fun w => c49 y8 w)
    let y34 : v.t 4 := obtainBit (fun w => c1176 w (fun w => c1237 w z91) (fun w => c513 w z16) (fun w => c473 w z15) (fun w => c482 w z23) (obtainBit (fun w => c137 y8 w)) (fun w => c507 w z11) (fun w => c541 w z17) (fun w => c461 w z4) (fun w => c503 w z7) (fun w => c465 w z7) (fun w => c538 w z15) (fun w => c352 z39 z54 (fun w => c351 z39 z54 w) w) (fun w => c521 w z26) (fun w => c486 w z26) (fun w => c823 w z27) (fun w => c469 w z11) (fun w => c499 w z4) (fun w => c511 w z15) (fun w => c475 w z16) (fun w => c517 w z23) (fun w => c565 w z17) (obtainBit (fun w => c158 y8 w)) (fun w => c190 w z27))
    let y94 : v.g 4 := obtainBit (fun w => c271 y34 (fun w => c175 w z17) w (fun w => c283 (fun w => c130 w z4) (fun w => c177 w z23) w))
    c232 (fun w => c122 w (fun w => c1214 w z91)) (fun w => c171 w (fun w => c164 w (fun w => c1230 w (fun w => c1236 w z91) y94))) (obtainBit (fun w => c220 (obtainBit (fun w => c1065 w y94)) (fun w => c169 w z16) z91 w))
  have c1239 : ¬ v.x 7 19 → v.t 7 → ¬ v.g 13 → v.g 4 → ¬ v.x 17 13 → ¬ v.g 7 → False := fun z17 y37 z103 y94 z21 z97 =>
    let y34 : v.t 4 := obtainBit (fun w => c266 w (fun w => c175 w z17) y94)
    let z11 : ¬ v.x 1 7 := (fun w => c1095 w y94)
    let y91 : v.g 1 := obtainBit (fun w => c1238 w)
    let z44 : ¬ v.t 14 := (fun w => c165 w (fun w => c1035 w y94))
    let z59 : ¬ v.t 29 := (fun w => c196 w (fun w => c1092 w y94))
    let z90 : ¬ v.g 0 := (fun w => c437 z44 z59 (fun w => c436 z44 z59 w) w)
    let y40 : v.t 10 := obtainBit (fun w => c1030 w z90 y91)
    let z16 : ¬ v.x 7 16 := (fun w => c1194 w (fun w => c187 w (fun w => c860 w y94) (fun w => c850 w (obtainBit (fun w => c322 y37 (fun w => c181 w (fun w => c1028 w y91 z90)) z97 w)))) y40 (fun w => c866 y40 w))
    let z24 : ¬ v.x 21 1 := (fun w => c898 w y94)
    let z5 : ¬ v.x 6 1 := (fun w => c902 w y94)
    c1178 z103 (fun w => c491 w y34) (fun w => c591 w z17) z21 (fun w => c658 w z11) (fun w => c665 w z16) (fun w => c669 w z24) (fun w => c654 w z5) (fun w => c680 w z5) (fun w => c688 w z16) (fun w => c692 w z24) (fun w => c684 w z11) y94 (fun w => c581 w z17) (fun w => c223 (obtainBit (fun w => c1065 w y94)) w y91 (fun w => c232 (fun w => c122 w (fun w => c162 w (fun w => c1230 w z103 y94))) (fun w => c171 w z21) w)) y37 (fun w => c453 w y34) z97
  have c1240 : v.t 7 → v.g 4 → ¬ v.g 7 → ¬ v.g 13 → ¬ v.x 17 13 → False := fun y37 y94 z97 z103 z21 =>
    let y17 : v.x 7 19 := obtainBit (fun w => c1239 w y37 z103 y94 z21 z97)
    let z44 : ¬ v.t 14 := (fun w => c165 w (fun w => c1035 w y94))
    let z59 : ¬ v.t 29 := (fun w => c196 w (fun w => c1092 w y94))
    c1005 (fun w => c274 w (obtainBit (fun w => c176 y17 w)) y94 (fun w => c283 (fun w => c130 w (fun w => c22 w y17)) (fun w => c177 w (fun w => c94 y17 w)) w)) (obtainBit (fun w => c322 y37 (fun w => c181 w (fun w => c1028 w (obtainBit (fun w => c1238 w)) (fun w => c437 z44 z59 (fun w => c436 z44 z59 w) w))) z97 w))
  have c1241 : v.g 4 → ¬ v.x 17 13 → ¬ v.g 13 → False := fun y94 z21 z103 =>
    let z97 : ¬ v.g 7 := (fun w => c1113 y94 w)
    let z37 : ¬ v.t 7 := (fun w => c1240 w y94 z97 z103 z21)
    let z17 : ¬ v.x 7 19 := (fun w => c141 w z37)
    let y34 : v.t 4 := obtainBit (fun w => c266 w (fun w => c175 w z17) y94)
    let z10 : ¬ v.x 14 1 := (fun w => c1035 w y94)
    let z44 : ¬ v.t 14 := (fun w => c165 w z10)
    let z29 : ¬ v.x 29 1 := (fun w => c1092 w y94)
    let z59 : ¬ v.t 29 := (fun w => c196 w z29)
    let z90 : ¬ v.g 0 := (fun w => c437 z44 z59 (fun w => c436 z44 z59 w) w)
    let y91 : v.g 1 := obtainBit (fun w => c1238 w)
    let y40 : v.t 10 := obtainBit (fun w => c1030 w z90 y91)
    let z152 : ¬ (¬ v.t 10 ∧ v.l 10) := (fun w => c553 w y40)
    let y31 : v.t 1 := obtainBit (fun w => c1065 w y94)
    let z43 : ¬ v.t 13 := (fun w => c1230 w z103 y94)
    let z2 : ¬ v.x 2 13 := (fun w => c162 w z43)
    let z16 : ¬ v.x 7 16 := (fun w => c140 w z37)
    let z15 : ¬ v.x 7 10 := (fun w => c139 w z37)
    let z8 : ¬ v.x 11 7 := (fun w => c137 w z37)
    let z27 : ¬ v.x 26 7 := (fun w => c144 w z37)
    let z19 : ¬ v.x 10 22 := (fun w => c1028 w y91 z90)
    let z173 : ¬ (v.x 7 10 ∧ ¬ v.l 10) := (fun w => c602 w z15)
    let z174 : ¬ (v.x 10 22 ∧ ¬ v.l 10) := (fun w => c604 w z19)
    let z52 : ¬ v.t 22 := (fun w => c181 w z19)
    let z12 : ¬ v.x 1 25 := (fun w => c860 w y94)
    let z70 : ¬ v.l 10 := (fun w => c1112 z97 z43 z21 z2 z8 w z103 z12)
    let z39 : ¬ v.t 9 := (fun w => c147 w (fun w => c136 w z37))
    let z54 : ¬ v.t 24 := (fun w => c185 w (fun w => c143 w z37))
    let z99 : ¬ v.g 9 := (fun w => c351 z39 z54 w)
    let z100 : ¬ v.g 10 := (fun w => c352 z39 z54 z99 w)
    let y85 : v.l 25 := obtainBit (fun w => c378 z70 w z100)
    let z101 : ¬ v.g 11 := (fun w => c385 (fun w => c157 w z8) (fun w => c190 w z27) w)
    let z153 : ¬ (¬ v.t 25 ∧ v.l 25) := (fun w => c555 w (obtainBit (fun w => c373 y40 w z100 z101)))
    let z159 : ¬ (v.x 10 13 ∧ v.l 10) := (fun w => c567 w (fun w => c163 w z43))
    let z155 : ¬ (v.x 12 10 ∧ v.l 10) := (fun w => c560 w z70)
    let z161 : ¬ (v.x 27 10 ∧ v.l 10) := (fun w => c572 w z70)
    let z98 : ¬ v.g 8 := (fun w => c318 z37 z52 z97 w)
    let z5 : ¬ v.x 6 1 := (fun w => c902 w y94)
    let z64 : ¬ v.l 4 := (fun w => c1097 y91 y31 w z2 (fun w => c694 w z29) (fun w => c1015 (obtainBit (fun w => c1038 z21 z2 (fun w => c665 w z16) (fun w => c597 w z15) z8 z27 (fun w => c648 w y31) (fun w => c599 w z19) y91 w (fun w => c688 w z16) z173 (fun w => c674 w y31) z174 z90 z52 z12 z97)) (fun w => c534 w z12) z8 z10 z2 z29 z21 (fun w => c537 w y85) z27 z153 z152 z159 z155 z173 z174 z161 (fun w => c947 w z98 z52 (fun w => c132 w z5) y34) z70 w y91) z43 z103 z59 z21 z101 z12 z97)
    c606 (fun w => c491 w y34) z152 (fun w => c496 w (fun w => c278 z64 w y94)) z153 (fun w => c558 w z70) z5 (fun w => c463 w (fun w => c1128 w z98 z99)) z8 z155 (fun w => c1095 w y94) (fun w => c561 w z12) (fun w => c596 w z64 y85) z173 z16 (fun w => c591 w z17) z159 z174 (fun w => c570 w z70) (fun w => c898 w y94) (fun w => c484 w (fun w => c80 (obtainBit (fun w => c1140 z98 w z99 y34)) w)) z27 z161
  have c1242 : v.x 11 7 → ¬ v.g 4 → ¬ v.g 7 → False := fun y8 z94 z97 =>
    let z16 : ¬ v.x 7 16 := (fun w => c45 y8 w)
    let z15 : ¬ v.x 7 10 := (fun w => c44 y8 w)
    let z23 : ¬ v.x 20 7 := (fun w => c47 y8 w)
    let z11 : ¬ v.x 1 7 := (fun w => c43 y8 w)
    let z17 : ¬ v.x 7 19 := (fun w => c46 y8 w)
    let z4 : ¬ v.x 5 7 := (fun w => c18 w y8)
    let z7 : ¬ v.x 9 7 := (fun w => c35 w y8)
    let z39 : ¬ v.t 9 := (fun w => c147 w z7)
    let z26 : ¬ v.x 24 7 := (fun w => c48 y8 w)
    let z54 : ¬ v.t 24 := (fun w => c185 w z26)
    let z27 : ¬ v.x 26 7 := (fun w => c49 y8 w)
    c1176 (fun w => c886 y8 z94 w) z97 (fun w => c513 w z16) (fun w => c473 w z15) (fun w => c482 w z23) (obtainBit (fun w => c137 y8 w)) (fun w => c507 w z11) (fun w => c541 w z17) (fun w => c461 w z4) (fun w => c503 w z7) (fun w => c465 w z7) (fun w => c538 w z15) (fun w => c352 z39 z54 (fun w => c351 z39 z54 w) w) (fun w => c521 w z26) (fun w => c486 w z26) (fun w => c823 w z27) (fun w => c469 w z11) (fun w => c499 w z4) (fun w => c511 w z15) (fun w => c475 w z16) (fun w => c517 w z23) (fun w => c565 w z17) (obtainBit (fun w => c158 y8 w)) (fun w => c190 w z27)
  have c1243 : ¬ v.g 4 → ¬ v.g 7 → ¬ v.g 13 → False := fun z94 z97 z103 =>
    let y91 : v.g 1 := obtainBit (fun w => c1238 w)
    let z19 : ¬ v.x 10 22 := (fun w => c1078 w y91)
    let z52 : ¬ v.t 22 := (fun w => c181 w z19)
    let z8 : ¬ v.x 11 7 := (fun w => c1242 w z94 z97)
    let y12 : v.x 1 25 := obtainBit (fun w => c1138 z94 z97 (fun w => c157 w z8) w y91)
    let z3 : ¬ v.x 3 1 := (fun w => c12 w y12)
    let z194 : ¬ (v.x 3 1 ∧ ¬ v.l 1) := (fun w => c652 w z3)
    let z5 : ¬ v.x 6 1 := (fun w => c28 w y12)
    let z195 : ¬ (v.x 6 1 ∧ ¬ v.l 1) := (fun w => c654 w z5)
    let z22 : ¬ v.x 18 1 := (fun w => c74 y12 w)
    let z201 : ¬ (v.x 18 1 ∧ ¬ v.l 1) := (fun w => c667 w z22)
    let z24 : ¬ v.x 21 1 := (fun w => c75 y12 w)
    let z202 : ¬ (v.x 21 1 ∧ ¬ v.l 1) := (fun w => c669 w z24)
    let z11 : ¬ v.x 1 7 := (fun w => c61 w y12)
    let z197 : ¬ (v.x 1 7 ∧ ¬ v.l 1) := (fun w => c658 w z11)
    let z206 : ¬ (v.x 3 1 ∧ v.l 1) := (fun w => c678 w z3)
    let z207 : ¬ (v.x 6 1 ∧ v.l 1) := (fun w => c680 w z5)
    let z212 : ¬ (v.x 18 1 ∧ v.l 1) := (fun w => c690 w z22)
    let z213 : ¬ (v.x 21 1 ∧ v.l 1) := (fun w => c692 w z24)
    let z209 : ¬ (v.x 1 7 ∧ v.l 1) := (fun w => c684 w z11)
    let y31 : v.t 1 := obtainBit (fun w => c117 y12 w)
    let z10 : ¬ v.x 14 1 := (fun w => c56 w y12)
    let z29 : ¬ v.x 29 1 := (fun w => c76 y12 w)
    let z13 : ¬ v.x 1 28 := (fun w => c72 y12 w)
    let y55 : v.t 25 := obtainBit (fun w => c188 y12 w)
    let y34 : v.t 4 := obtainBit (fun w => c1026 w z94 z194 z195 z201 z202 (fun w => c776 w z11) z97 z8 z197 z206 z207 z212 z213 z209 y31 z10 z29 z13 y55 z103)
    let z14 : ¬ v.x 4 25 := (fun w => c73 y12 w)
    let z7 : ¬ v.x 9 7 := (fun w => c991 w y34 z94)
    let y40 : v.t 10 := obtainBit (fun w => c1077 w y91)
    let y26 : v.x 24 7 := obtainBit (fun w => c881 (fun w => c1027 w y91 (fun w => c1080 w y91)) (fun w => c1004 w z52 z97 z94) w (fun w => c453 w y34) z11 z24 (fun w => c471 w z14) z8 z5 z7 (fun w => c885 w z94 y34) z19 z94 (fun w => c509 w z14) (fun w => c491 w y34) (obtainBit (fun w => c318 w z52 z97 (obtainBit (fun w => c1020 z19 (fun w => c866 y40 w) z8 z10 z29 z13 (fun w => c563 w z14) z194 z195 z197 z201 z202 (fun w => c536 w z14) z206 z207 z209 z212 z213 y55 z103 y31 z97 w z94)))))
    c186 y26 (fun w => c868 w (fun w => c147 w z7) y55 y40)
  have c1244 : v.g 4 → ¬ v.g 13 → False := fun y94 z103 =>
    c164 (obtainBit (fun w => c1241 y94 w z103)) (fun w => c1230 w z103 y94)
  have c1245 : ¬ v.x 11 7 → ¬ v.x 4 25 → ¬ v.x 2 13 → ¬ v.x 17 13 → v.g 7 → False := fun z8 z14 z2 z21 y97 =>
    let z13 : ¬ v.x 1 28 := (fun w => c1136 w y97)
    let y31 : v.t 1 := obtainBit (fun w => c1121 w y97)
    let z12 : ¬ v.x 1 25 := (fun w => c1197 w y97)
    let z44 : ¬ v.t 14 := (fun w => c165 w (fun w => c1057 w y97))
    let z59 : ¬ v.t 29 := (fun w => c196 w (fun w => c1054 w y97))
    let y91 : v.g 1 := obtainBit (fun w => c1228 (fun w => c1113 w y97) z8 w)
    let z16 : ¬ v.x 7 16 := (fun w => c170 w (fun w => c223 y31 w y91 (fun w => c232 (fun w => c122 w z2) (fun w => c171 w z21) w)))
    c1135 (fun w => c663 w z13) (fun w => c686 w z13) z2 z21 (fun w => c648 w y31) (fun w => c467 w z8) z14 (fun w => c739 w z12) y97 (fun w => c1123 w (fun w => c187 w z12 z14) (fun w => c157 w z8) (obtainBit (fun w => c1030 w (fun w => c437 z44 z59 (fun w => c436 z44 z59 w) w) y91))) (fun w => c688 w z16) y91 (fun w => c733 w z12) (fun w => c779 w z16) (fun w => c505 w z8)
  have c1246 : ¬ v.x 6 1 → ¬ (v.x 21 1 ∧ v.l 1) → ¬ v.x 2 13 → ¬ v.x 4 25 → ¬ v.x 17 13 → ¬ v.g 6 → v.g 7 → ¬ v.x 7 19 → False := fun z5 z213 z2 z14 z21 z96 y97 z17 =>
    let y31 : v.t 1 := obtainBit (fun w => c1121 w y97)
    let y8 : v.x 11 7 := obtainBit (fun w => c1245 w z14 z2 z21 y97)
    let z36 : ¬ v.t 6 := (fun w => c132 w z5)
    let z13 : ¬ v.x 1 28 := (fun w => c1136 w y97)
    let z199 : ¬ (v.x 1 28 ∧ v.l 1) := (fun w => c663 w z13)
    let z12 : ¬ v.x 1 25 := (fun w => c977 w z96 y97)
    let z231 : ¬ (v.x 1 25 ∧ v.l 1) := (fun w => c739 w z12)
    let z4 : ¬ v.x 5 7 := (fun w => c18 w y8)
    let z210 : ¬ (v.x 1 28 ∧ ¬ v.l 1) := (fun w => c686 w z13)
    let z229 : ¬ (v.x 1 25 ∧ ¬ v.l 1) := (fun w => c733 w z12)
    let z34 : ¬ v.t 4 := (fun w => c886 y8 (fun w => c1113 w y97) w)
    let z7 : ¬ v.x 9 7 := (fun w => c35 w y8)
    let z26 : ¬ v.x 24 7 := (fun w => c48 y8 w)
    let z6 : ¬ v.x 8 4 := (fun w => c1128 w (fun w => c1005 z34 w) (fun w => c351 (fun w => c147 w z7) (fun w => c185 w z26) w))
    let z23 : ¬ v.x 20 7 := (fun w => c47 y8 w)
    let z67 : ¬ v.l 7 := (fun w => c1183 w z21 y97 z36 z14 z2 z199 z231 z4 z210 z229 z6 (fun w => c482 w z23))
    let y51 : v.t 21 := obtainBit (fun w => c301 z36 w z96 y97)
    let y24 : v.x 21 1 := obtainBit (fun w => c179 y51 w)
    let z3 : ¬ v.x 3 1 := (fun w => c15 w y24)
    let z10 : ¬ v.x 14 1 := (fun w => c1057 w y97)
    let z11 : ¬ v.x 1 7 := (fun w => c43 y8 w)
    let z16 : ¬ v.x 7 16 := (fun w => c45 y8 w)
    let y91 : v.g 1 := obtainBit (fun w => c1237 y97 w)
    let z44 : ¬ v.t 14 := (fun w => c165 w z10)
    let z29 : ¬ v.x 29 1 := (fun w => c1054 w y97)
    let z59 : ¬ v.t 29 := (fun w => c196 w z29)
    let z22 : ¬ v.x 18 1 := (fun w => c104 w y24)
    let z25 : ¬ v.x 23 4 := (fun w => c129 w z34)
    let y205 : (¬ v.t 16 ∧ v.l 16) := obtainBit (fun w => c783 (fun w => c674 w y31) (fun w => c493 w (obtainBit (fun w => c137 y8 w))) w (fun w => c498 w (fun w => c329 z67 w y97)) z2 (fun w => c678 w z3) (fun w => c499 w z4) (fun w => c680 w z5) z6 (fun w => c503 w z7) (fun w => c506 w z67) (fun w => c682 w z10) (fun w => c776 w z11) z229 z210 z14 (fun w => c511 w (fun w => c44 y8 w)) (fun w => c779 w z16) (fun w => c565 w z17) (fun w => c515 w (fun w => c1028 w y91 (fun w => c437 z44 z59 (fun w => c436 z44 z59 w) w))) z21 (fun w => c690 w z22) (fun w => c517 w z23) z213 z25 (fun w => c521 w z26) (fun w => c523 w (fun w => c49 y8 w)) (fun w => c694 w z29))
    let y66 : v.l 6 := obtainBit (fun w => c309 y97 w z36 z67)
    c677 y205 (fun w => c227 (fun w => c1126 w z25 (fun w => c688 w z16) z21 (fun w => c786 w y51) z14 z2 (fun w => c648 w y31) z6 z17 (fun w => c656 w z10) z199 (fun w => c667 w z22) (fun w => c671 w z29) (fun w => c684 w z11) z4 z23 z231 (fun w => c652 w z3) (fun w => c788 w z5) (fun w => c785 w y66) (fun w => c316 y66 w z96) y91) w y91)
  have c1247 : v.x 6 1 → ¬ v.x 4 25 → ¬ v.x 17 13 → ¬ v.x 5 7 → ¬ (v.x 1 7 ∧ ¬ v.l 1) → ¬ v.x 20 7 → ¬ v.x 7 19 → ¬ (v.x 24 7 ∧ ¬ v.l 7) → ¬ (v.x 26 7 ∧ ¬ v.l 7) → ¬ (v.x 1 7 ∧ (v.l 1 ↔ v.l 7)) → ¬ (v.x 9 7 ∧ ¬ v.l 7) → ¬ v.g 6 → v.g 7 → ¬ (v.x 1 7 ∧ v.l 1) → ¬ v.g 3 → ¬ v.t 16 → False := fun y5 z14 z21 z4 z197 z23 z17 z121 z122 z242 z111 z96 y97 z209 z93 z46 =>
    let y91 : v.g 1 := obtainBit (fun w => c1237 y97 w)
    let z16 : ¬ v.x 7 16 := (fun w => c170 w z46)
    let z3 : ¬ v.x 3 1 := (fun w => c9 w y5)
    let z22 : ¬ v.x 18 1 := (fun w => c30 y5 w)
    let z34 : ¬ v.t 4 := (fun w => c271 w (fun w => c175 w z17) (fun w => c250 (fun w => c124 w z3) (fun w => c173 w z22) z93 w) (fun w => c283 (fun w => c130 w z4) (fun w => c177 w z23) w))
    let z10 : ¬ v.x 14 1 := (fun w => c26 y5 w)
    let z13 : ¬ v.x 1 28 := (fun w => c29 y5 w)
    let z29 : ¬ v.x 29 1 := (fun w => c32 y5 w)
    let z12 : ¬ v.x 1 25 := (fun w => c28 y5 w)
    let z44 : ¬ v.t 14 := (fun w => c165 w z10)
    let z59 : ¬ v.t 29 := (fun w => c196 w z29)
    let z90 : ¬ v.g 0 := (fun w => c437 z44 z59 (fun w => c436 z44 z59 w) w)
    let z19 : ¬ v.x 10 22 := (fun w => c1028 w y91 z90)
    c1187 y91 (fun w => c791 w (fun w => c31 y5 w)) z21 z14 z4 z23 z197 (fun w => c665 w z16) (fun w => c1128 w (fun w => c1005 z34 w) (fun w => c864 z34 w)) (fun w => c678 w z3) (fun w => c682 w z10) (fun w => c686 w z13) (fun w => c690 w z22) (fun w => c694 w z29) (fun w => c129 w z34) z17 (fun w => c733 w z12) (fun w => c480 w z19) (fun w => c779 w z16) z121 (fun w => c473 w (fun w => c1027 w y91 z90)) (fun w => c455 w (obtainBit (fun w => c317 w (fun w => c181 w z19) y97))) z122 (fun w => c739 w z12) (fun w => c656 w z10) (fun w => c663 w z13) z242 z111 (fun w => c671 w z29) z96 (obtainBit (fun w => c133 y5 w)) y97 z209 (fun w => c688 w z16) z93 z46 (obtainBit (fun w => c114 y5 w))
  have c1248 : ¬ v.x 4 25 → ¬ v.x 17 13 → ¬ v.x 2 13 → v.g 7 → ¬ v.g 4 → False := fun z14 z21 z2 y97 z94 =>
    let y8 : v.x 11 7 := obtainBit (fun w => c1245 w z14 z2 z21 y97)
    let z4 : ¬ v.x 5 7 := (fun w => c18 w y8)
    let z11 : ¬ v.x 1 7 := (fun w => c43 y8 w)
    let z23 : ¬ v.x 20 7 := (fun w => c47 y8 w)
    let z17 : ¬ v.x 7 19 := (fun w => c46 y8 w)
    let z26 : ¬ v.x 24 7 := (fun w => c48 y8 w)
    let z7 : ¬ v.x 9 7 := (fun w => c35 w y8)
    let z35 : ¬ v.t 5 := (fun w => c130 w z4)
    let z50 : ¬ v.t 20 := (fun w => c177 w z23)
    let z96 : ¬ v.g 6 := (fun w => c284 z35 z50 (fun w => c283 z35 z50 w) w)
    let z209 : ¬ (v.x 1 7 ∧ v.l 1) := (fun w => c684 w z11)
    let z32 : ¬ v.t 2 := (fun w => c122 w z2)
    let z47 : ¬ v.t 17 := (fun w => c171 w z21)
    let z16 : ¬ v.x 7 16 := (fun w => c45 y8 w)
    let z5 : ¬ v.x 6 1 := (fun w => c1247 w z14 z21 z4 (fun w => c658 w z11) z23 z17 (fun w => c486 w z26) (fun w => c488 w (fun w => c49 y8 w)) (fun w => c776 w z11) (fun w => c465 w z7) z96 y97 z209 (fun w => c233 z32 z47 (fun w => c232 z32 z47 w) w) (fun w => c169 w z16))
    let z36 : ¬ v.t 6 := (fun w => c132 w z5)
    let z13 : ¬ v.x 1 28 := (fun w => c1136 w y97)
    let z199 : ¬ (v.x 1 28 ∧ v.l 1) := (fun w => c663 w z13)
    let z12 : ¬ v.x 1 25 := (fun w => c1197 w y97)
    let z231 : ¬ (v.x 1 25 ∧ v.l 1) := (fun w => c739 w z12)
    let z34 : ¬ v.t 4 := (fun w => c886 y8 z94 w)
    let z6 : ¬ v.x 8 4 := (fun w => c1128 w (fun w => c1005 z34 w) (fun w => c351 (fun w => c147 w z7) (fun w => c185 w z26) w))
    let y66 : v.l 6 := obtainBit (fun w => c309 y97 w z36 (fun w => c1183 w z21 y97 z36 z14 z2 z199 z231 z4 (fun w => c686 w z13) (fun w => c733 w z12) z6 (fun w => c482 w z23)))
    let y61 : v.l 1 := obtainBit (fun w => c693 (obtainBit (fun w => c1246 z5 w z2 z14 z21 z96 y97 z17)) w)
    let y51 : v.t 21 := obtainBit (fun w => c301 z36 w z96 y97)
    let y24 : v.x 21 1 := obtainBit (fun w => c179 y51 w)
    c794 (fun w => c648 w (obtainBit (fun w => c1121 w y97))) (fun w => c785 w y66) (fun w => c651 w (obtainBit (fun w => c229 y61 w (obtainBit (fun w => c1237 y97 w))))) (fun w => c786 w y51) z2 (fun w => c652 w (fun w => c15 w y24)) z4 (fun w => c788 w z5) z6 (fun w => c656 w (fun w => c1057 w y97)) z209 z231 z199 z14 (fun w => c688 w z16) z17 z21 (fun w => c667 w (fun w => c104 w y24)) z23 (fun w => c793 w (fun w => c316 y66 w z96) y61) (fun w => c129 w z34) (fun w => c671 w (fun w => c1054 w y97))
  have c1249 : ¬ v.g 13 → False := fun z103 =>
    let z94 : ¬ v.g 4 := (fun w => c1244 w z103)
    let y97 : v.g 7 := obtainBit (fun w => c1243 z94 w z103)
    let z43 : ¬ v.t 13 := (fun w => c1042 w y97 z103)
    let z21 : ¬ v.x 17 13 := (fun w => c164 w z43)
    let z2 : ¬ v.x 2 13 := (fun w => c162 w z43)
    let y14 : v.x 4 25 := obtainBit (fun w => c1248 w z21 z2 y97 z94)
    let y91 : v.g 1 := obtainBit (fun w => c1238 w)
    let z8 : ¬ v.x 11 7 := (fun w => c886 w z94 (obtainBit (fun w => c128 y14 w)))
    let z12 : ¬ v.x 1 25 := (fun w => c1197 w y97)
    let z144 : ¬ (v.x 1 25 ∧ ¬ v.l 25) := (fun w => c534 w z12)
    let z156 : ¬ (v.x 1 25 ∧ v.l 25) := (fun w => c561 w z12)
    let z198 : ¬ (v.x 1 25 ∧ (v.l 1 ↔ v.l 25)) := (fun w => c660 w z12)
    c1144 y14 y91 z2 z21 z8 z144 (fun w => c1133 y14 (fun w => c1136 w y97) z2 z21 z8 z156 w y91 y97 z144 z198 z103 (fun w => c1141 w y91)) y97 z198 z156
  have c1250 : False := 
    let y103 : v.g 13 := obtainBit (fun w => c1249 w)
    let y91 : v.g 1 := obtainBit (fun w => c1238 w)
    c199 (fun w => c110 w (fun w => c929 w y103)) (fun w => c167 w (fun w => c930 w y103)) (fun w => c1080 w y91) y91
  exact c1250

end OP3440.Spokes

open OP3440.Cord in
theorem not_op3440_blue_twin_matching :
    ∃ n : ℕ, 2 ≤ n ∧
      ∃ (s : Bool → Fin n → Fin n) (F : SimpleGraph (Bool × Fin n)),
        Orders s ∧ spans s F ∧ immobile s F := by
  refine ⟨15,by decide,OP3440.Spokes.rot,OP3440.Spokes.wireGraph,OP3440.Spokes.orders15,
    OP3440.Spokes.span15,?_⟩
  intro S hn hs hm H ht
  exact OP3440.Spokes.impossible _ (OP3440.Spokes.valid15 hn hs hm ht)
