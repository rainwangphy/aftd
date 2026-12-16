import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440EqualTourContacts
import AFTD.Kb.Tcs.Op3440PinnedTourLayout
import AFTD.Kb.Tcs.Op3440MixedPermutationCost
import AFTD.Kb.Tcs.Op3440LinkSignatureExchange
import AFTD.Kb.Tcs.Op3440PinnedTourParity
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.G

/-!
# op3440_disjoint_link_parity

Topic: graphs   Node: 710031dbf8da

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1. Parity argument for clean links between tracks of complementary maximum tours, for op3440_detour_cummerbund_common_vertices.

In a simple graph take an incidence system on at least two sites as in the pinned tour parity lemma, represented by disjoint site sets with connected contacts and by internally disjoint tracks between their contacts. All track interiors avoid the sites. Each track is charged its length, except that one may consist of two disjoint tails charged their lengths plus c minus p, where p bounds all simple paths and c at least two bounds all simple cycles. Suppose total charge is at least twice c. Take a finite family of vertex-disjoint links, each a path between private points of two different tracks, off all sites and otherwise off all tracks. Allow several links to meet the same track. Among pairs of complementary tours respecting a prescribed pin of each color at one root, the number giving the two tracks of every link opposite colors is even. A tour pair is encoded by the balanced Boolean coloring and the injective binary incidence map of op3440_pinned_tour_parity.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Net
open SimpleGraph SimpleGraph.Walk Finset Reprice Shade
variable {V E W : Type*} {G : SimpleGraph W} {x y z : W}
  {p c : ℕ} {D : Set W} {b : Prop} {m : ℤ}

def runSet (Q : G.Walk x y) : Set W := {z | z ∈ Q.support ∧ z ≠ x ∧ z ≠ y}

def tails {a b : W} (L : G.Walk x a) (R : G.Walk y b) : Set W :=
  {z | (z ∈ L.support ∧ z ≠ x) ∨ (z ∈ R.support ∧ z ≠ y)}

def Thread (G : SimpleGraph W) (p c : ℕ) (x y : W) (D : Set W) (b : Prop) (m : ℤ) : Prop :=
  (∃ Q : G.Walk x y, Q.IsPath ∧ runSet Q = D ∧ (Q.length : ℤ) = m) ∨
    b ∧ ∃ (a d : W) (L : G.Walk x a) (R : G.Walk y d), L.IsPath ∧ R.IsPath ∧
      L.support.Disjoint R.support ∧ tails L R = D ∧ (L.length : ℤ) + R.length + c - p = m

lemma Thread.rev (h : Thread G p c x y D b m) : Thread G p c y x D b m := by
  rcases h with ⟨Q,hQ,rfl,rfl⟩|⟨hb,_,_,L,R,hL,hR,hd,rfl,rfl⟩
  · exact .inl ⟨Q.reverse,hQ.reverse,by ext; simp [runSet,and_comm],by simp⟩
  exact .inr ⟨hb,_,_,R,L,hR,hL,hd.symm,by ext; simp [tails,or_comm],by ring⟩

lemma Thread.mix (h : Thread G p c x y D b m) : Mixed G p c x y D b m := by
  rcases h with ⟨Q,hQ,rfl,rfl⟩|⟨hb,_,_,L,R,hL,hR,hd,rfl,rfl⟩
  · refine .inl ⟨Q,hQ,rfl,fun z hz => ?_⟩
    by_cases h : z = x
    · exact .inl h
    by_cases he : z = y
    · exact .inr (.inl he)
    exact .inr (.inr ⟨hz,h,he⟩)
  refine .inr ⟨hb,_,_,L,R.reverse,hL,hR.reverse,by simpa using hd,?_,?_,by simp⟩
  · intro v hv
    exact or_iff_not_imp_left.mpr (fun h => .inl ⟨hv,h⟩)
  intro v hv
  exact or_iff_not_imp_left.mpr (fun h => .inr ⟨by simpa using hv,h⟩)

def Splits (G : SimpleGraph W) (p c : ℕ) (x y z : W) (D : Set W) (b : Prop) (m : ℤ) :=
  ∃ A B d e l n, Thread G p c x z A d l ∧ Thread G p c y z B e n ∧
    (∀ v, v ∈ A ∨ v ∈ B ↔ v ∈ D ∧ v ≠ z) ∧ Disjoint A B ∧ (d → b) ∧ (e → b) ∧
    (d → ¬e) ∧ l+n=m

lemma Splits.symm (h : Splits G p c x y z D b m) : Splits G p c y x z D b m := by
  obtain ⟨A,B,d,e,l,n,ha,hb,hc,hd,h1,h2,h3,h4⟩ := h
  exact ⟨B,A,e,d,n,l,hb,ha,fun v => or_comm.trans (hc v),hd.symm,h2,h1,
    fun he hd => h3 hd he,by omega⟩

lemma single_pt {a : W} {l : G.Walk x z} {q : G.Walk z a}
    (h : (l.append q).IsPath) (v) (hv : v ∈ l.support) (hw : v ∈ q.support) : v = z := by
  by_contra hn
  exact h.ne_of_mem_support_of_append hn hv hw rfl

lemma split_tail {a d : W} {L : G.Walk x a} {R : G.Walk y d}
    (hL : L.IsPath) (hR : R.IsPath) (hd : L.support.Disjoint R.support)
    (hz : z ∈ L.support) (hn : z ≠ x) (hb : b) :
    Splits G p c x y z (tails L R) b ((L.length : ℤ)+R.length+c-p) := by
  obtain ⟨l,q,hl,hq,rfl⟩ := hL.mem_support_iff_exists_append.mp hz
  have h1 (v : W) (hv : v ∈ q.support) : v ≠ x := by
    rintro rfl
    exact hn (single_pt hL _ l.start_mem_support hv).symm
  have h2 (v : W) (hv : v ∈ R.support) : v ≠ z := by
    rintro rfl; exact hd hz hv
  have dis : R.support.Disjoint q.support :=
    fun v hv hw => hd ((mem_support_append_iff _ _).mpr (.inr hw)) hv
  refine ⟨_,_,False,b,_,_,.inl ⟨l,hl,rfl,rfl⟩,.inr ⟨hb,_,_,R,q,hR,hq,dis,rfl,rfl⟩,
    ?_,?_,False.elim,id,False.elim,by simp; ring⟩
  · intro v
    simp only [runSet,tails,Set.mem_setOf_eq,mem_support_append_iff]
    have := h1 v
    have := h2 v
    tauto
  apply Set.disjoint_left.mpr
  rintro v ⟨hv,_,hne⟩ (⟨hw,_⟩|⟨hw,_⟩)
  · exact hd ((mem_support_append_iff _ _).mpr (.inl hv)) hw
  exact hne (single_pt hL _ hv hw)

lemma Thread.split (h : Thread G p c x y D b m) (hz : z ∈ D) :
    Splits G p c x y z D b m := by
  rcases h with ⟨Q,hQ,rfl,rfl⟩|⟨hb,_,_,L,R,hL,hR,hd,rfl,rfl⟩
  · obtain ⟨hz,hx,hy⟩ := hz
    obtain ⟨l,q,hl,hq,rfl⟩ := hQ.mem_support_iff_exists_append.mp hz
    refine ⟨_,_,False,False,_,_,.inl ⟨l,hl,rfl,rfl⟩,.inl ⟨q.reverse,hq.reverse,rfl,rfl⟩,
      ?_,?_,False.elim,False.elim,False.elim,by simp⟩
    · intro v
      have n1 (h : v ∈ l.support) : v ≠ y := by
        rintro rfl
        exact hy (single_pt hQ _ h q.end_mem_support).symm
      have n2 (h : v ∈ q.support) : v ≠ x := by
        rintro rfl
        exact hx (single_pt hQ _ l.start_mem_support h).symm
      simp only [runSet,Set.mem_setOf_eq,mem_support_append_iff,support_reverse,List.mem_reverse]
      tauto
    apply Set.disjoint_left.mpr
    rintro v ⟨hv,_,hn⟩ ⟨hw,_,_⟩
    exact hn (single_pt hQ _ hv (by simpa using hw))
  rcases hz with ⟨hv,hn⟩|⟨hv,hn⟩
  · exact split_tail hL hR hd hv hn hb
  rw [show tails L R = tails R L by ext; simp [tails,or_comm],add_comm (L.length : ℤ)]
  exact (split_tail hR hL hd.symm hv hn hb).symm

end OP3440.Net

namespace OP3440.Net
open Finset Shade
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {I : V → Finset E} {a b : E} {s : E → Bool → V} {r : V} {p : Bool → E}

structure Ends (I : V → Finset E) (s : E → Bool → V) : Prop where
  diff : ∀ e, s e false ≠ s e true
  mem : ∀ e v, e ∈ I v ↔ v = s e false ∨ v = s e true

lemma ends_of (hI : ∀ e, (univ.filter fun v => e ∈ I v).card = 2) : ∃ s, Ends I s := by
  choose x y hn he using fun e => card_eq_two.mp (hI e)
  refine ⟨fun e c => if c then y e else x e,⟨hn,?_⟩⟩
  intro e v
  have ht : v ∈ (univ.filter fun v => e ∈ I v) ↔ e ∈ I v := by simp
  rw [he] at ht
  simpa using ht.symm

abbrev New (a b : E) := E ⊕ ↥({a,b} : Finset E)

def back : New a b → E
  | .inl e => e
  | .inr u => u.1

def side : New a b → Bool
  | .inl _ => false
  | .inr _ => true

lemma right_mem (e : New a b) (h : side e = true) : back e = a ∨ back e = b := by
  rcases e with x|x
  · contradiction
  simpa only [back,mem_insert,mem_singleton] using x.property

lemma same (e f : New a b) (h : back e = back f) (k : side e = side f) : e = f := by
  rcases e with x|x <;> rcases f with y|y
  · exact congrArg Sum.inl h
  · contradiction
  · contradiction
  exact congrArg Sum.inr (Subtype.ext h)

def incidence (I : V → Finset E) (s : E → Bool → V) (a b : E) : V ⊕ Unit → Finset (New a b)
  | .inl v => univ.filter fun e => back e ∈ I v ∧
      ((back e = a ∨ back e = b) → s (back e) (side e) = v)
  | .inr _ => univ.filter fun e => back e = a ∨ back e = b

lemma old (e : New a b) (v : V) : e ∈ incidence I s a b (.inl v) ↔
    back e ∈ I v ∧ ((back e = a ∨ back e = b) → s (back e) (side e) = v) := by simp [incidence]

lemma fresh (e : New a b) (i : Unit) : e ∈ incidence I s a b (.inr i) ↔
    back e = a ∨ back e = b := by simp [incidence]

lemma lift_old (hs : Ends I s) (a b : E) (v : V) {e : E} (he : e ∈ I v) :
    ∃ f ∈ incidence I s a b (.inl v), back f = e := by
  by_cases h : (e = a ∨ e = b) ∧ s e false ≠ v
  · have ht : s e true = v := ((hs.mem e v).mp he).resolve_left (Ne.symm h.2) |>.symm
    exact ⟨.inr ⟨e,by simpa using h.1⟩,(old _ _).mpr ⟨he,fun _ => ht⟩,rfl⟩
  exact ⟨.inl e,(old _ _).mpr ⟨he,fun hh => by
    change s e false = v
    exact of_not_not (fun hn => h ⟨hh,hn⟩)⟩,rfl⟩

lemma new_ends (hs : Ends I s) (f : New a b) :
    (univ.filter fun v => f ∈ incidence I s a b v).card = 2 := by
  by_cases h : back f = a ∨ back f = b
  · have hx : back f ∈ I (s (back f) (side f)) := by
      rw [hs.mem]; cases side f <;> simp
    have he : (univ.filter fun v => f ∈ incidence I s a b v) =
        {Sum.inl (s (back f) (side f)), Sum.inr ()} := by
      ext v
      rcases v with v|⟨⟩
      · simp only [mem_filter,mem_univ,true_and,old,h,true_implies,mem_insert,mem_singleton,
          Sum.inl.injEq,reduceCtorEq,or_false]
        exact ⟨fun hh => hh.2.symm,by rintro rfl; exact ⟨hx,rfl⟩⟩
      simp [fresh,h]
    rw [he,card_pair (by simp)]
  have he : (univ.filter fun v => f ∈ incidence I s a b v) =
      {Sum.inl (s (back f) false),Sum.inl (s (back f) true)} := by
    ext v
    rcases v with v|⟨⟩ <;> simp [old,fresh,h,hs.mem]
  rw [he,card_pair (Sum.inl_injective.ne (hs.diff _))]

lemma single_divide (hs : Ends I s) (hn : a ≠ b) {q : Bool → New a b} (hq : ∀ d, back (q d) = p d) :
    Divide I (incidence I s a b) p q (fun _ => a) (fun _ => b) back := by
  have two (l : Unit) (e : E) (he : e = a ∨ e = b) :
      ((incidence I s a b (.inr l)).filter fun z => back z = e).card = 2 := by
    let k : New a b := .inr ⟨e,by simpa using he⟩
    have hset : ((incidence I s a b (.inr l)).filter fun z => back z = e) =
        {.inl e,k} := by
      ext z
      rw [mem_filter,fresh,mem_insert,mem_singleton]
      refine ⟨fun h => ?_,?_⟩
      · cases h' : side z
        · exact .inl (same _ _ h.2 h')
        exact .inr (same _ _ h.2 h')
      rintro (rfl|rfl) <;> exact ⟨he,rfl⟩
    rw [hset,card_pair (by simp [k])]
  refine ⟨hq,fun e => ⟨.inl e,rfl⟩,?_,?_,fun _ => hn,?_,two,fun l e he =>
    (fresh e l).mp he,?_⟩
  · intro v
    ext e
    rw [mem_image]
    exact ⟨by rintro ⟨f,hf,rfl⟩; exact ((old f _).mp hf).1,lift_old hs _ _ _⟩
  · intro v e he f hf heq
    apply same _ _ heq
    by_cases h : back e = a ∨ back e = b
    · have h1 := ((old e v).mp he).2 h
      have h2 := ((old f v).mp hf).2 (heq ▸ h)
      rw [← heq] at h2
      have hi : Function.Injective (s (back e)) := by
        intro x y hh
        cases x <;> cases y
        · rfl
        · exact (hs.diff _ hh).elim
        · exact (hs.diff _ hh.symm).elim
        · rfl
      exact hi (h1.trans h2.symm)
    cases hh : side e <;> cases hk : side f
    · rfl
    · exact (h (heq.symm ▸ right_mem f hk)).elim
    · exact (h (right_mem e hh)).elim
    · rfl
  · intro l
    let S := incidence I s a b (.inr l)
    have eq : S.filter (fun z => ¬back z = a) = S.filter (fun z => back z = b) := by
      apply filter_congr
      intro z hz
      rcases (fresh z l).mp hz with e|e <;> simp [e,hn,hn.symm]
    have h := card_filter_add_card_filter_not (s := S) (fun z => back z = a)
    rw [eq,two l a (.inl rfl),two l b (.inr rfl)] at h
    exact h.symm
  intro B h
  refine ⟨fun e => B (.inl e),?_⟩
  funext z
  rcases z with e|e
  · rfl
  have he : e.1 = a ∨ e.1 = b := by simpa only [mem_insert,mem_singleton] using e.property
  exact h () (.inr e) ((fresh _ _).mpr he) (.inl e.val) ((fresh _ _).mpr he) rfl

end OP3440.Net

namespace OP3440.Net
open SimpleGraph SimpleGraph.Walk Finset Reprice Shade

structure Scene {W : Type*} (G : SimpleGraph W) (p c : ℕ) (V E : Type*) [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] where
  I : V → Finset E
  root : V
  pin : Bool → E
  count : 2 ≤ Fintype.card V
  size : Fintype.card E = 2 * Fintype.card V
  ends : ∀ e, (univ.filter (fun v => e ∈ I v)).card = 2
  pins : ∀ d, pin d ∈ I root
  tip : V → E → W
  room : V → Set W
  body : E → Set W
  cost : E → ℤ
  cut : E → Prop
  rooms : ∀ x y, x ≠ y → Disjoint (room x) (room y)
  bodies : ∀ x y, x ≠ y → Disjoint (body x) (body y)
  sep : ∀ x y, Disjoint (room x) (body y)
  gate : ∀ x e, e ∈ I x → tip x e ∈ room x
  conn : ∀ x e f, e ∈ I x → f ∈ I x →
    ∃ q : G.Walk (tip x e) (tip x f), q.IsPath ∧ ∀ z ∈ q.support, z ∈ room x
  once : ∀ x y, cut x → cut y → x = y
  track : ∀ x y e, x ≠ y → e ∈ I x → e ∈ I y →
    Thread G p c (tip x e) (tip y e) (body e) (cut e) (cost e)
  total : 2 * (c : ℤ) ≤ ∑ e, cost e

variable {W V E L : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : SimpleGraph W} {p c : ℕ} {s : E → Bool → V}

def Scene.pieces (N : Scene G p c V E) : Pieces G p c N.I N.tip N.room N.body N.cut N.cost :=
  ⟨N.rooms,N.bodies,N.sep,N.gate,N.conn,N.once,fun x y e h hx hy => (N.track x y e h hx hy).mix⟩

structure Link (N : Scene G p c V E) (a b : E) (U : Set W) (x y : W) : Prop where
  diff : a ≠ b
  left : x ∈ N.body a
  right : y ∈ N.body b
  inx : x ∈ U
  iny : y ∈ U
  path : ∃ q : G.Walk x y, q.IsPath ∧ ∀ z ∈ q.support, z ∈ U
  rooms : ∀ v, Disjoint U (N.room v)
  rest : ∀ e, ∀ z ∈ N.body e, z ∈ U → z = x ∨ z = y

structure Links (N : Scene G p c V E) (S : Finset L) (a b : L → E)
    (U : L → Set W) (x y : L → W) : Prop where
  link : ∀ i ∈ S, Link N (a i) (b i) (U i) (x i) (y i)
  avoid : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (U i) (U j)

structure Halves (N : Scene G p c V E) (s : E → Bool → V) (a b : E) (U : Set W)
    (anchor : E → W) (D : E → Bool → Set W) (cut : E → Bool → Prop) (cost : E → Bool → ℤ) : Prop where
  sub : ∀ e i, D e i ⊆ N.body e
  skip : ∀ e i, Disjoint U (D e i)
  cover : ∀ e, ∀ z ∈ N.body e, z ∉ U → ∃ i, z ∈ D e i ∧ (i = true → e = a ∨ e = b)
  halves : ∀ e i j, i ≠ j → Disjoint (D e i) (D e j)
  one : ∀ e i, cut e i → N.cut e
  uniq : ∀ e i j, cut e i → cut e j → i = j
  off : ∀ e, ¬(e = a ∨ e = b) → D e false = N.body e ∧ cut e false = N.cut e ∧
    cost e false = N.cost e
  split : ∀ e, e = a ∨ e = b → ∀ i,
    Thread G p c (N.tip (s e i) e) (anchor e) (D e i) (cut e i) (cost e i)
  price : ∀ e, e = a ∨ e = b → cost e false + cost e true = N.cost e

variable {N : Scene G p c V E} {a b : E} {x y : W} {U : Set W}

def peg (a : E) (x y : W) (e : E) := if e = a then x else y

lemma halves (hs : Ends N.I s) (h : Link N a b U x y) :
    ∃ D cut cost, Halves N s a b U (peg a x y) D cut cost := by
  classical
  have get (e : E) :
      ∃ A B d f m n,
        (¬(e = a ∨ e = b) → A = N.body e ∧ d = N.cut e ∧ m = N.cost e ∧ B = ∅ ∧ ¬f) ∧
        ((e = a ∨ e = b) → Thread G p c (N.tip (s e false) e) (peg a x y e) A d m ∧
          Thread G p c (N.tip (s e true) e) (peg a x y e) B f n ∧
          (∀ z, z ∈ A ∨ z ∈ B ↔ z ∈ N.body e ∧ z ≠ peg a x y e) ∧
          Disjoint A B ∧ (d → N.cut e) ∧ (f → N.cut e) ∧ (d → ¬f) ∧ m+n=N.cost e) := by
    by_cases hx : e = a ∨ e = b
    swap
    · exact ⟨_,∅,_,False,_,0,fun _ => ⟨rfl,rfl,rfl,rfl,id⟩,fun he => (hx he).elim⟩
    have hh : peg a x y e ∈ N.body e := by
      rcases hx with rfl|rfl
      · simpa [peg] using h.left
      simpa [peg,h.diff.symm] using h.right
    have he := N.track _ _ e (hs.diff e) ((hs.mem _ _).mpr (.inl rfl)) ((hs.mem _ _).mpr (.inr rfl))
    obtain ⟨A,B,d,f,m,n,h1,h2,h3⟩ := he.split hh
    exact ⟨A,B,d,f,m,n,fun hn => (hn hx).elim,fun _ => ⟨h1,h2,h3⟩⟩
  choose A B d f m n facts using get
  let D (e : E) (i : Bool) := if i then B e else A e
  let K (e : E) (i : Bool) := if i then f e else d e
  let M (e : E) (i : Bool) := if i then n e else m e
  have inside (e i z) (hz : z ∈ D e i) : z ∈ N.body e ∧ ((e = a ∨ e = b) → z ≠ peg a x y e) := by
    by_cases he : e = a ∨ e = b
    · have hi := ((facts e).2 he).2.2.1 z
      have h1 : z ∈ A e ∨ z ∈ B e := by cases i; exact .inl hz; exact .inr hz
      exact ⟨(hi.mp h1).1,fun _ => (hi.mp h1).2⟩
    obtain ⟨ha,_,_,hb,_⟩ := (facts e).1 he
    cases i
    · exact ⟨ha ▸ (show z ∈ A e from hz),fun h => (he h).elim⟩
    exact (show z ∉ B e by simp [hb]) hz |>.elim
  refine ⟨D,K,M,fun e i z hz => (inside e i z hz).1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e i
    apply Set.disjoint_left.mpr
    intro z hz hi
    obtain ⟨h1,h2⟩ := inside e i z hi
    rcases h.rest e z h1 hz with rfl|rfl
    · have he : e = a := by
        by_contra hn
        exact Set.disjoint_left.mp (N.bodies _ _ hn) h1 h.left
      exact h2 (.inl he) (by simp [peg,he])
    have he : e = b := by
      by_contra hn
      exact Set.disjoint_left.mp (N.bodies _ _ hn) h1 h.right
    exact h2 (.inr he) (by simp [peg,he,h.diff.symm])
  · intro e z hz hu
    by_cases he : e = a ∨ e = b
    · have ha : peg a x y e ∈ U := by unfold peg; split; exact h.inx; exact h.iny
      rcases (((facts e).2 he).2.2.1 z).mpr ⟨hz,fun eq => hu (eq.symm ▸ ha)⟩ with ha|hb
      · exact ⟨false,ha,fun _ => he⟩
      exact ⟨true,hb,fun _ => he⟩
    exact ⟨false,by simpa [D,((facts e).1 he).1] using hz,by simp⟩
  · intro e i j hn
    have hab : Disjoint (A e) (B e) := by
      by_cases he : e = a ∨ e = b
      · exact ((facts e).2 he).2.2.2.1
      simp [((facts e).1 he).2.2.2.1]
    cases i <;> cases j
    · contradiction
    · exact hab
    · exact hab.symm
    contradiction
  · intro e i
    by_cases he : e = a ∨ e = b
    · obtain ⟨_,_,_,_,h1,h2,_⟩ := (facts e).2 he
      cases i; exact h1; exact h2
    obtain ⟨_,hd,_,_,hf⟩ := (facts e).1 he
    cases i <;> simp [K,hd,hf]
  · intro e i j
    have hn : d e → ¬ f e := by
      by_cases he : e = a ∨ e = b
      · exact ((facts e).2 he).2.2.2.2.2.2.1
      exact fun _ => ((facts e).1 he).2.2.2.2
    cases i <;> cases j <;> simp [K] <;> tauto
  · intro e he
    obtain ⟨h1,h2,h3,_⟩ := (facts e).1 he
    exact ⟨h1,h2,h3⟩
  · intro e he i
    cases i
    · exact ((facts e).2 he).1
    exact ((facts e).2 he).2.1
  intro e he
  exact ((facts e).2 he).2.2.2.2.2.2.2

end OP3440.Net

namespace OP3440.Net
open SimpleGraph SimpleGraph.Walk Finset Reprice Shade
variable {W V E L : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : SimpleGraph W} {p c : ℕ} {s : E → Bool → V}
    {N : Scene G p c V E} {a b : E} {x y : W} {U : Set W}

lemma price_sum {D : E → Bool → Set W} {K : E → Bool → Prop} {m : E → Bool → ℤ}
    (H : Halves N s a b U (peg a x y) D K m) :
    (∑ e : New a b, m (back e) (side e)) = ∑ e, N.cost e := by
  rw [Fintype.sum_sum_type]
  change (∑ e, m e false) + (∑ e : ↥({a,b} : Finset E), m e.1 true) = _
  have eq : (∑ e : ↥({a,b} : Finset E), m e.1 true) = ∑ e ∈ ({a,b} : Finset E), m e true :=
    sum_coe_sort _ (fun e => m e true)
  have hs : ({a,b} : Finset E) = univ.filter (fun e => e = a ∨ e = b) := by ext; simp
  rw [eq,hs,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  split
  · exact H.price _ ‹_›
  rw [add_zero]
  exact (H.off e ‹_›).2.2

lemma peg_conn (h : Link N a b U x y) (e f : E) :
    ∃ Q : G.Walk (peg a x y e) (peg a x y f), Q.IsPath ∧ ∀ z ∈ Q.support, z ∈ U := by
  obtain ⟨Q,hQ,hU⟩ := h.path
  have which (i : E) : peg a x y i = x ∨ peg a x y i = y := by unfold peg; split <;> simp
  rcases which e with he|he <;> rcases which f with hf|hf <;> rw [he,hf]
  · exact ⟨.nil,by simp,by simpa using h.inx⟩
  · exact ⟨Q,hQ,hU⟩
  · exact ⟨Q.reverse,hQ.reverse,by simpa using hU⟩
  exact ⟨.nil,by simp,by simpa using h.iny⟩

lemma step (h : Link N a b U x y) :
    ∃ M : Scene G p c (V ⊕ Unit) (New a b),
      Divide N.I M.I N.pin M.pin (fun _ => a) (fun _ => b) back ∧
      M.root = .inl N.root ∧
      (∀ e, M.tip (.inr ()) e = peg a x y (back e)) ∧
      (∀ e, M.body e ⊆ N.body (back e)) ∧
      (∀ e, ∀ z ∈ N.body e, z ∉ U → ∃ f, back f = e ∧ z ∈ M.body f) ∧
      ∀ v, M.room v = U ∨ ∃ w, M.room v = N.room w := by
  classical
  obtain ⟨s,hs⟩ := ends_of N.ends
  choose q hq hp using fun d => lift_old hs a b N.root (N.pins d)
  obtain ⟨D,K,m,H⟩ := halves hs h
  have hd := single_divide hs h.diff hp
  let R : V ⊕ Unit → Set W := Sum.elim N.room (fun _ => U)
  let T : V ⊕ Unit → New a b → W :=
    Sum.elim (fun v e => N.tip v (back e)) (fun _ e => peg a x y (back e))
  have half (v : V) (e : New a b) (hv : e ∈ incidence N.I s a b (.inl v))
      (hw : e ∈ incidence N.I s a b (.inr ())) :
      Thread G p c (N.tip v (back e)) (peg a x y (back e)) (D (back e) (side e))
        (K (back e) (side e)) (m (back e) (side e)) := by
    have he := (fresh _ _).mp hw
    rw [← ((old _ _).mp hv).2 he]
    exact H.split _ he _
  have hV := N.count
  have hE := N.size
  have hc : Fintype.card (New a b) = 2 * Fintype.card (V ⊕ Unit) := by
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_coe,card_pair h.diff,Fintype.card_unit]
    omega
  refine ⟨⟨incidence N.I s a b,.inl N.root,q,by rw [Fintype.card_sum]; omega,hc,new_ends hs,
    hq,T,R,fun e => D (back e) (side e),fun e => m (back e) (side e),
    fun e => K (back e) (side e),?_,?_,?_,?_,?_,?_,?_,?_⟩,hd,rfl,fun _ => rfl,
    fun _ => H.sub _ _,?_,?_⟩
  · rintro (v|⟨⟩) (w|⟨⟩) hn
    · exact N.rooms _ _ (fun e => hn (congrArg Sum.inl e))
    · exact (h.rooms _).symm
    · exact h.rooms _
    exact (hn rfl).elim
  · intro e f hn
    by_cases he : back e = back f
    · change Disjoint (D (back e) (side e)) (D (back f) (side f))
      rw [← he]
      exact H.halves _ _ _ (fun k => hn (same _ _ he k))
    exact Disjoint.mono (H.sub _ _) (H.sub _ _) (N.bodies _ _ he)
  · rintro (v|⟨⟩) e
    · exact Disjoint.mono_right (H.sub _ _) (N.sep _ _)
    exact H.skip _ _
  · rintro (v|⟨⟩) e he
    · exact N.gate _ _ ((old _ _).mp he).1
    change peg a x y (back e) ∈ U
    unfold peg
    split <;> first | exact h.inx | exact h.iny
  · rintro (v|⟨⟩) e f he hf
    · exact N.conn _ _ _ ((old _ _).mp he).1 ((old _ _).mp hf).1
    exact peg_conn h _ _
  · intro e f he hf
    have hx := N.once _ _ (H.one _ _ he) (H.one _ _ hf)
    apply same _ _ hx
    change K (back f) (side f) at hf
    rw [← hx] at hf
    exact H.uniq _ _ _ he hf
  · rintro (v|⟨⟩) (w|⟨⟩) e hn hv hw
    · have ha := (old _ _).mp hv
      have hb := (old _ _).mp hw
      have hvw : v ≠ w := fun e => hn (congrArg Sum.inl e)
      have he : ¬(back e = a ∨ back e = b) := fun t =>
        hvw ((ha.2 t).symm.trans (hb.2 t))
      have hi : side e = false := Bool.eq_false_iff.mpr (fun ht => he (right_mem _ ht))
      obtain ⟨h1,h2,h3⟩ := H.off _ he
      change Thread G p c (N.tip v (back e)) (N.tip w (back e)) (D (back e) (side e))
        (K (back e) (side e)) (m (back e) (side e))
      rw [hi,h1,h2,h3]
      exact N.track _ _ _ hvw ha.1 hb.1
    · exact half _ e hv hw
    · exact (half _ e hw hv).rev
    exact (hn rfl).elim
  · rw [price_sum H]
    exact N.total
  · intro e z hz hu
    obtain ⟨i,hi,he⟩ := H.cover e z hz hu
    cases i
    · exact ⟨.inl e,rfl,hi⟩
    exact ⟨.inr ⟨e,by simpa using he rfl⟩,rfl,hi⟩
  rintro (v|⟨⟩)
  · exact .inr ⟨v,rfl⟩
  exact .inl rfl

end OP3440.Net

namespace OP3440.Net
open SimpleGraph SimpleGraph.Walk Finset Reprice Shade
variable {W V E L : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : SimpleGraph W} {p c : ℕ} {s : E → Bool → V}
    {N : Scene G p c V E} {a b : E} {x y : W} {U : Set W}

lemma same_color (h : Link N a b U x y) {M : Scene G p c (V ⊕ Unit) (New a b)}
    (hd : Divide N.I M.I N.pin M.pin (fun _ => a) (fun _ => b) back)
    (ht : ∀ e, M.tip (.inr ()) e = peg a x y (back e))
    (B : New a b → Bool)
    (hb : ∀ v, ∀ e ∈ M.I v, ∀ f ∈ M.I v, B e = B f → M.tip v e = M.tip v f) :
    ∃ A : E → Bool, A ∘ back = B := by
  let g (d : Bool) : ZMod 2 := if d then 1 else 0
  have hxy : x ≠ y := fun he => Set.disjoint_left.mp (N.bodies _ _ h.diff)
    h.left (he.symm ▸ h.right)
  have hk (e f : New a b) (he : e ∈ M.I (.inr ())) (hf : f ∈ M.I (.inr ()))
      (heq : back e = back f) : B e = B f := by
    have help (u : E) (hu : u = a ∨ u = b) (hneq : peg a x y (back e) ≠ peg a x y u) : B e = B f := by
      have hn : 0 < ((M.I (.inr ())).filter fun z => back z = u).card := by
        rw [hd.double _ _ hu]; decide
      obtain ⟨z,hz⟩ := card_pos.mp hn
      obtain ⟨hz,hez⟩ := mem_filter.mp hz
      have h1 : B e ≠ B z := by
        intro h0
        exact hneq (by simpa only [ht,hez] using hb _ _ he _ hz h0)
      have h2 : B f ≠ B z := by
        intro h0
        exact hneq (by simpa only [ht,hez,← heq] using hb _ _ hf _ hz h0)
      exact (by decide : ∀ i j k : Bool, i ≠ k → j ≠ k → i = j) _ _ _ h1 h2
    rcases hd.labels _ e he with h1|h1
    · exact help b (.inr rfl) (by simp [peg,h1,h.diff.symm,hxy])
    exact help a (.inl rfl) (by simp [peg,h1,h.diff.symm,hxy.symm])
  obtain ⟨C,hC⟩ := hd.chain (g ∘ B) (fun _ e he f hf hr => congrArg g (hk e f he hf hr))
  refine ⟨fun e => decide (C e = 1),?_⟩
  funext f
  have he : g (B f) = C (back f) := congrFun hC f
  change decide (C (back f) = 1) = B f
  rw [← he]
  cases B f <;> decide

variable [DecidableEq L] {S : Finset L} {i : L}
    {a₁ b₁ : L → E} {U₁ : L → Set W} {x₁ y₁ : L → W}

lemma rest_lift (H : Links N (insert i S) a₁ b₁ U₁ x₁ y₁) (hi : i ∉ S)
    {M : Scene G p c (V ⊕ Unit) (New (a₁ i) (b₁ i))}
    (sub : ∀ e, M.body e ⊆ N.body (back e))
    (cov : ∀ e, ∀ z ∈ N.body e, z ∉ U₁ i → ∃ f, back f = e ∧ z ∈ M.body f)
    (rooms : ∀ v, M.room v = U₁ i ∨ ∃ w, M.room v = N.room w) :
    ∃ a' b', Links M S a' b' U₁ x₁ y₁ ∧
      (∀ j ∈ S, back (a' j) = a₁ j) ∧ (∀ j ∈ S, back (b' j) = b₁ j) := by
  classical
  have rest (j : L) (hj : j ∈ S) := H.link j (mem_insert_of_mem hj)
  have sep (j : L) (hj : j ∈ S) : Disjoint (U₁ j) (U₁ i) :=
    H.avoid _ (mem_insert_of_mem hj) _ (mem_insert_self _ _) (by rintro rfl; contradiction)
  have choose2 (j : L) : ∃ e f, j ∈ S → back e = a₁ j ∧ back f = b₁ j ∧
      x₁ j ∈ M.body e ∧ y₁ j ∈ M.body f := by
    by_cases hj : j ∈ S
    · have h := rest j hj
      obtain ⟨e,he,he'⟩ := cov _ _ h.left (Set.disjoint_left.mp (sep j hj) h.inx)
      obtain ⟨f,hf,hf'⟩ := cov _ _ h.right (Set.disjoint_left.mp (sep j hj) h.iny)
      exact ⟨e,f,fun _ => ⟨he,hf,he',hf'⟩⟩
    exact ⟨.inl (a₁ j),.inl (b₁ j),fun h => (hj h).elim⟩
  choose a' b' ha using choose2
  refine ⟨a',b',⟨?_,fun j hj l hl hn => H.avoid j (mem_insert_of_mem hj) l
    (mem_insert_of_mem hl) hn⟩,fun j hj => (ha j hj).1,fun j hj => (ha j hj).2.1⟩
  intro j hj
  have h := rest j hj
  obtain ⟨he,hf,hx,hy⟩ := ha j hj
  refine ⟨fun h0 => h.diff (he.symm.trans ((congrArg back h0).trans hf)),hx,hy,
    h.inx,h.iny,h.path,?_,fun e z hz => h.rest _ z (sub e hz)⟩
  intro v
  rcases rooms v with e|⟨w,e⟩
  · rw [e]; exact sep j hj
  rw [e]; exact h.rooms _

end OP3440.Net

open Finset SimpleGraph OP3440.Shade OP3440.Net in
theorem op3440_disjoint_link_parity {V E L W : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq L]
    {G : SimpleGraph W} {p c : ℕ}
    (hc : 2 ≤ c) (hP : ∀ a b, ∀ Q : G.Walk a b, Q.IsPath → Q.length ≤ p)
    (hC : ∀ a, ∀ Q : G.Walk a a, Q.IsCycle → Q.length ≤ c)
    (N : Scene G p c V E) (S : Finset L) (a b : L → E)
    (U : L → Set W) (x y : L → W) (H : Links N S a b U x y) :
    mass N.I N.root N.pin a b S = 0 := by
  classical
  induction S using Finset.induction_on generalizing V E with
  | empty =>
    simp only [mass,divides,notMem_empty,false_implies,implies_true,and_true]
    exact op3440_pinned_tour_parity N.count N.size N.I N.ends N.root N.pin N.pins
  | @insert i S hi ih =>
    have h := H.link i (mem_insert_self _ _)
    obtain ⟨M,hd,hr,ht,sub,cov,rooms⟩ := step h
    obtain ⟨a',b',H',ha,hb⟩ := rest_lift H hi sub cov rooms
    have zero : mass M.I M.root M.pin a' b' S = 0 := ih M a' b' H'
    let T (A : E → Bool) := A ∘ (back : New (a i) (b i) → E)
    have hinj : Function.Injective T := fun A B hAB => by
      funext e
      obtain ⟨f,rfl⟩ := hd.onto e
      exact congrFun hAB f
    have straight (B : New (a i) (b i) → Bool) (hB : OP3440.Shade.pair M.I M.root M.pin B) :
        B ∈ univ.image T := by
      have hh := op3440_equal_tour_contacts M.I M.ends M.root M.pin M.pins B hB G p c
        hc hP hC M.tip M.room M.body M.cut M.cost M.pieces M.total
      obtain ⟨A,hA⟩ := same_color h hd ht B hh
      exact mem_image.mpr ⟨A,mem_univ _,hA⟩
    have hl (A : E → Bool) :
        OP3440.Shade.pair M.I M.root M.pin (T A) ∧ divides a' b' S (T A) ↔
        OP3440.Shade.pair N.I N.root N.pin A ∧ divides a b (insert i S) A := by
      have ht' : divides a' b' S (T A) ↔ divides a b S A := by
        unfold divides
        apply forall_congr'
        intro j
        apply forall_congr'
        intro hj
        simp [T,ha j hj,hb j hj]
      rw [ht',hr,show T A = A ∘ back from rfl,project hd]
      simp [divides,and_assoc]
    let m (B : New (a i) (b i) → Bool) : ZMod 2 :=
      if OP3440.Shade.pair M.I M.root M.pin B ∧ divides a' b' S B then 1 else 0
    refine Eq.trans ?_ zero
    change _ = ∑ B, m B
    symm
    calc
      _ = ∑ B ∈ univ.image T, m B := by
        symm
        exact sum_subset (subset_univ _) (fun B _ hn => if_neg (fun hb => hn (straight B hb.1)))
      _ = _ := by
        rw [sum_image hinj.injOn]
        unfold mass
        apply sum_congr rfl
        intro A _
        simp only [m,hl]
