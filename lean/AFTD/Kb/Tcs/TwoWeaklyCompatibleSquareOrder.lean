import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSquareBound
import AFTD.Kb.Tcs.SplitFourLabelTraceCard
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound

/-!
# two_weakly_compatible_square_order

Topic: combinatorics   Node: b44ad737eaf4

Provenance: helper lemma. OP-3554. The forbidden configuration is from arXiv:2612.01710 §2. Uses the puncture method of Appendix A and the AFTD technique note 2026-12-13-op-2807-3 on sharp cardinalities. Experiment 79575 suggested that three singleton traces limit the whole second derivative to four nonempty cuts. This does not require equality in the n−2 bound.

Let S be a 2-weakly compatible family on Fin n, all members omitting r, and let x,y,r be distinct. Suppose there are at least five nonempty bases with all four lifts in directions x and y. Then there is a natural-valued rank function on the labels such that every full square base is an initial or final segment on the labels other than x,y, with strict rank inequality across each cut.
-/

namespace SplitAxis
open Finset

variable {α : Type} [DecidableEq α] {R : Finset α} {D : Finset (Finset α)}
  {A B X : Finset α} {i j k r z : α}

def iso (A : Finset α) (a b c : α) : Prop :=
  ¬(a ∈ A ↔ b ∈ A) ∧ ¬(a ∈ A ↔ c ∈ A)

def Flat (R : Finset α) (D : Finset (Finset α)) : Prop :=
  ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ∀ A ∈ D, ∀ B ∈ D, ∀ C ∈ D,
    iso A a b c → iso B b c a → iso C c a b → False

/-- If the first two labels can each be isolated, no cut can isolate the third. -/
lemma agree (h : Flat R D) (hi : i ∈ R) (hj : j ∈ R) (hk : k ∈ R)
    (ha : A ∈ D) (hb : B ∈ D) (hx : X ∈ D) (a : iso A i j k) (b : iso B j k i)
    (e : i ∈ X ↔ j ∈ X) : k ∈ X ↔ i ∈ X := by
  by_contra d
  exact h i hi j hj k hk A ha B hb X hx a b ⟨d,fun f => d (f.trans e.symm)⟩

/-- Two cuts which display all four joint membership patterns already
determine every cut containing j but missing i and r. -/
lemma fixed (h : Flat R D) (hr : r ∈ R) (hz : z ∈ R) (hi : i ∈ R) (hj : j ∈ R)
    (ha : A ∈ D) (hb : B ∈ D) (hx : X ∈ D) (sa : A ⊆ R) (sx : X ⊆ R)
    (ra : r ∉ A) (za : z ∈ A) (ia : i ∉ A) (ja : j ∈ A)
    (rb : r ∉ B) (zb : z ∈ B) (ib : i ∈ B) (jb : j ∉ B)
    (rx : r ∉ X) (ix : i ∉ X) (jx : j ∈ X) : X = A := by
  have zx : z ∈ X := by
    by_contra nz
    have e := agree h hz hr hj hb ha hx (by simp [iso,zb,rb,jb])
      (by simp [iso,ra,ja,za]) (iff_of_false nz rx)
    exact nz (e.mp jx)
  ext k
  constructor
  · intro kx
    by_contra ka
    by_cases kb : k ∈ B
    · have e := agree h (sx kx) hj hr hb ha hx (by simp [iso,kb,jb,rb])
        (by simp [iso,ja,ra,ka]) (iff_of_true kx jx)
      exact rx (e.mpr kx)
    · have e := agree h (sx kx) hz hi hb ha hx (by simp [iso,kb,zb,ib])
        (by simp [iso,za,ia,ka]) (iff_of_true kx zx)
      exact ix (e.mpr kx)
  · intro ka
    by_contra kx
    by_cases kb : k ∈ B
    · have e := agree h (sa ka) hr hj hb ha hx (by simp [iso,kb,rb,jb])
        (by simp [iso,ra,ja,ka]) (iff_of_false kx rx)
      exact kx (e.mp jx)
    · have e := agree h (sa ka) hi hz hb ha hx (by simp [iso,kb,ib,zb])
        (by simp [iso,ia,za,ka]) (iff_of_false kx ix)
      exact kx (e.mp zx)

/-- In a flat family with a common omitted label, two crossing cuts
leave room only for the empty cut. -/
lemma crossing (h : Flat R D) (hr : r ∈ R) (hz : z ∈ R) (hi : i ∈ R) (hj : j ∈ R)
    (sub : ∀ A ∈ D, A ⊆ R) (away : ∀ A ∈ D, r ∉ A)
    (ha : A ∈ D) (hb : B ∈ D) (za : z ∈ A) (ia : i ∉ A) (ja : j ∈ A)
    (zb : z ∈ B) (ib : i ∈ B) (jb : j ∉ B) : D.card ≤ 3 := by
  have ra := away A ha
  have rb := away B hb
  have cover : D ⊆ ({∅,A,B} : Finset (Finset α)) := by
    intro X hx
    have rx := away X hx
    simp only [mem_insert,mem_singleton]
    by_cases ix : i ∈ X
    · by_cases jx : j ∈ X
      · have e := agree h hi hj hr hb ha hx (by simp [iso,ib,jb,rb])
          (by simp [iso,ja,ra,ia]) (iff_of_true ix jx)
        exact (rx (e.mpr ix)).elim
      · exact Or.inr (Or.inr (fixed h hr hz hj hi hb ha hx (sub _ hb) (sub _ hx)
          rb zb jb ib ra za ja ia rx jx ix))
    by_cases jx : j ∈ X
    · exact Or.inr (Or.inl (fixed h hr hz hi hj ha hb hx (sub _ ha) (sub _ hx)
        ra za ia ja rb zb ib jb rx ix jx))
    have zx : z ∉ X := by
      have e := agree h hi hj hz ha hb hx (by simp [iso,ia,ja,za])
        (by simp [iso,jb,zb,ib]) (iff_of_false ix jx)
      exact fun m => ix (e.mp m)
    left
    ext k
    simp
    intro kx
    have hk := sub _ hx kx
    by_cases ka : k ∈ A
    · by_cases kb : k ∈ B
      · have e := agree h hi hj hk ha hb hx (by simp [iso,ia,ja,ka])
          (by simp [iso,jb,kb,ib]) (iff_of_false ix jx)
        exact ix (e.mp kx)
      · have e := agree h hz hr hk hb ha hx (by simp [iso,zb,rb,kb])
          (by simp [iso,ra,ka,za]) (iff_of_false zx rx)
        exact zx (e.mp kx)
    · by_cases kb : k ∈ B
      · have e := agree h hz hr hk ha hb hx (by simp [iso,za,ra,ka])
          (by simp [iso,rb,kb,zb]) (iff_of_false zx rx)
        exact zx (e.mp kx)
      · have e := agree h hi hj hk hb ha hx (by simp [iso,ib,jb,kb])
          (by simp [iso,ja,ka,ia]) (iff_of_false ix jx)
        exact ix (e.mp kx)
  have e := card_le_card cover
  have f := card_insert_le (∅ : Finset α) ({A,B} : Finset (Finset α))
  have g := card_insert_le A ({B} : Finset (Finset α))
  have u := card_singleton B
  omega

def incidence (D : Finset (Finset α)) (i : α) := D.filter (fun X => i ∈ X)

def column (D : Finset (Finset α)) (z i : α) :=
  D.filter (fun X => ¬(i ∈ X ↔ z ∈ X))

lemma witness (hm : (incidence D i).card ≤ (incidence D z).card)
    (u : X ∈ column D z i) : ∃ A ∈ D, z ∈ A ∧ i ∉ A := by
  by_contra! no
  have sub : incidence D z ⊆ incidence D i := by
    intro A ha
    obtain ⟨p,q⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨p,no A p q⟩
  have ne : ¬incidence D i ⊆ incidence D z := by
    intro back
    obtain ⟨p,q⟩ := mem_filter.mp u
    have go : i ∈ X → z ∈ X := by
      intro m
      have mem : X ∈ incidence D i := mem_filter.mpr ⟨p,m⟩
      exact (mem_filter.mp (back mem)).2
    exact q ⟨go,no X p⟩
  exact (not_lt_of_ge hm) (card_lt_card ⟨sub,ne⟩)

lemma nested (hr : r ∈ R) (hz : z ∈ R) (sub : ∀ A ∈ D, A ⊆ R)
    (away : ∀ A ∈ D, r ∉ A) (h : Flat R D) (size : 4 ≤ D.card)
    (hm : ∀ i ∈ R, (incidence D i).card ≤ (incidence D z).card)
    (hi : i ∈ R) (hj : j ∈ R) :
    column D z i ⊆ column D z j ∨ column D z j ⊆ column D z i := by
  by_contra! q
  obtain ⟨U,hu,nu⟩ := not_subset.mp q.1
  obtain ⟨V,hv,nv⟩ := not_subset.mp q.2
  obtain ⟨A,ha,za,ia⟩ := witness (hm i hi) hu
  obtain ⟨B,hb,zb,jb⟩ := witness (hm j hj) hv
  obtain ⟨u,iu⟩ := mem_filter.mp hu
  obtain ⟨v,jv⟩ := mem_filter.mp hv
  have ju : j ∈ U ↔ z ∈ U := by
    by_contra d
    exact nu (mem_filter.mpr ⟨u,d⟩)
  have iv : i ∈ V ↔ z ∈ V := by
    by_contra d
    exact nv (mem_filter.mpr ⟨v,d⟩)
  have first : iso U i j z := ⟨fun e => iu (e.trans ju),iu⟩
  have second : iso V j z i := ⟨jv,fun e => jv (e.trans iv)⟩
  have ja : j ∈ A := by
    by_contra d
    exact h z hz i hi j hj A ha U u V v (by simp [iso,za,ia,d]) first second
  have ib : i ∈ B := by
    by_contra d
    exact h z hz i hi j hj B hb U u V v (by simp [iso,zb,d,jb]) first second
  have le := crossing h hr hz hi hj sub away ha hb za ia ja zb ib jb
  omega

theorem order (hr : r ∈ R) (sub : ∀ A ∈ D, A ⊆ R) (away : ∀ A ∈ D, r ∉ A)
    (h : Flat R D) (size : 4 ≤ D.card) :
    ∃ f : α → ℕ, ∀ A ∈ D,
      (∀ i ∈ A, ∀ j ∈ R, j ∉ A → f i < f j) ∨
      (∀ i ∈ A, ∀ j ∈ R, j ∉ A → f j < f i) := by
  obtain ⟨z,hz,hm⟩ := exists_max_image R (fun i => (incidence D i).card) ⟨r,hr⟩
  refine ⟨fun i => (column D z i).card,?_⟩
  intro A ha
  by_cases za : z ∈ A
  · left
    intro i hi j hj nj
    have ai : A ∉ column D z i := fun m => (mem_filter.mp m).2 (iff_of_true hi za)
    have aj : A ∈ column D z j := mem_filter.mpr ⟨ha,fun e => nj (e.mpr za)⟩
    have bad : ¬column D z j ⊆ column D z i := fun g => ai (g aj)
    have cmp := nested hr hz sub away h size hm (sub _ ha hi) hj
    exact card_lt_card ⟨cmp.resolve_right bad,bad⟩
  · right
    intro i hi j hj nj
    have ai : A ∈ column D z i := mem_filter.mpr ⟨ha,fun e => za (e.mp hi)⟩
    have aj : A ∉ column D z j := fun m => (mem_filter.mp m).2 (iff_of_false nj za)
    have bad : ¬column D z i ⊆ column D z j := fun g => aj (g ai)
    have cmp := nested hr hz sub away h size hm hj (sub _ ha hi)
    exact card_lt_card ⟨cmp.resolve_right bad,bad⟩

end SplitAxis

namespace SplitFork
open Finset SplitAxis SplitPuncture OP2807.Bridge SplitFour
variable {n : ℕ} {S D : Finset (Finset (Fin n))} {R A B C E F : Finset (Fin n)}
  {x y a b c d r z w : Fin n}

def solo (A : Finset (Fin n)) (a b c d : Fin n) : Prop :=
  iso A a b c ∧ ¬(a ∈ A ↔ d ∈ A)

def duo (A : Finset (Fin n)) (a b c d : Fin n) : Prop :=
  iso A a c d ∧ (a ∈ A ↔ b ∈ A)

structure Rule (R : Finset (Fin n)) (D : Finset (Finset (Fin n))) (r : Fin n) : Prop where
  inside : r ∈ R
  sub : ∀ A ∈ D, A ⊆ R
  away : ∀ A ∈ D, r ∉ A
  good : clean R D
  fan : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ∀ d ∈ R,
    ∀ A ∈ D, ∀ B ∈ D, ∀ C ∈ D, ∀ E ∈ D,
      solo A a b c d → duo B a b c d → duo C a c b d → duo E a d b c → False

lemma witness (xy : x ≠ y) (h : A ∈ face (face S x) y) (a : Fin n) (P : Prop) :
    ∃ Z, Side S Z ∧ x ∈ Z ∧ (y ∈ Z ↔ P) ∧
      ∀ i ∈ rest x y, (i ∈ Z ↔ (i ∈ A ↔ a ∈ A)) := by
  obtain ⟨U,hU,xU,yU,g⟩ := extend h xy (a ∈ A) (P ↔ a ∈ A)
  by_cases ha : a ∈ A
  · exact ⟨U,Or.inl hU,xU.mpr ha,by simpa [ha] using yU,fun i hi => by simp [g i hi,ha]⟩
  · exact ⟨Uᶜ,Side.flip (Or.inl hU),mem_compl.mpr (fun u => ha (xU.mp u)),
      by simp [yU,ha],fun i hi => by simp [g i hi,ha]⟩

set_option maxHeartbeats 800000 in
lemma allowed (hs : split_sides_two_weakly_compatible S) (xy : x ≠ y)
    (hr : r ∈ rest x y) (away : ∀ U ∈ S, r ∉ U) :
    Rule (rest x y) (face (face S x) y) r := by
  refine ⟨hr,fun _ h => outside h,fun _ h => away _ (mem_face.mp (mem_face.mp h).1).1,
    necessary hs xy,?_⟩
  intro a ha b hb c hc d hd A hA B hB C hC E hE sa sb sc se
  obtain ⟨U,u,xu,yu,gu⟩ := witness xy hA a True
  obtain ⟨V,v,xv,yv,gv⟩ := witness xy hB a False
  obtain ⟨W,w,xw,yw,gw⟩ := witness xy hC a False
  obtain ⟨Z,l,xz,yz,gz⟩ := witness xy hE a False
  simp only [solo,duo,iso] at sa sb sc se
  refine four hs (a := y) (b := b) (c := c) (d := d) (rest_mem.mp ha).1
    u v w l ?_ ?_ ?_ ?_ xu xv xw xz (yu.mpr trivial) yv.mp yw.mp yz.mp
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [gu _ ha,gv _ ha,gw _ ha,gz _ ha,gu _ hb,gv _ hb,gw _ hb,gz _ hb,
    gu _ hc,gv _ hc,gw _ hc,gz _ hc,gu _ hd,gv _ hd,gw _ hd,gz _ hd] <;> grind

lemma sing (hA : A ∈ D) (s : solo A a b c d) : flag D a b c d false := by
  refine ⟨A,hA,?_⟩
  simp only [solo,iso] at s
  simp only [Bool.false_eq_true,iff_false]
  grind

set_option maxHeartbeats 700000 in
lemma Rule.pair (h : Rule R D r) (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hd : d ∈ R)
    (cd : c ≠ d) (hA : A ∈ D) (hB : B ∈ D) (hC : C ∈ D)
    (sa : solo A a b c d) (sb : solo B b a c d) (sc : duo C a b c d) : False := by
  have u := sing hA sa
  have v := sing hB sb
  simp only [solo,duo,iso] at sa sb sc
  refine (h.good a ha b hb c hc d hd (by grind) (by grind) (by grind)
    (by grind) (by grind) cd u v).1 ⟨C,hC,?_⟩
  simp only [iff_true]
  grind

lemma Rule.four (h : Rule R D r) (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hd : d ∈ R)
    (hA : A ∈ D) (hB : B ∈ D) (hC : C ∈ D) (hE : E ∈ D)
    (sa : solo A a b c d) (sb : solo B b a c d)
    (sc : solo C c d a b) (se : solo E d c a b) : False := by
  have u := sing hA sa
  have v := sing hB sb
  have u' := sing hC sc
  have v' := sing hE se
  simp only [solo,iso] at sa sb sc se
  exact (h.good a ha b hb c hc d hd (by grind) (by grind) (by grind)
    (by grind) (by grind) (by grind) u v).2 ⟨u',v'⟩

end SplitFork

namespace SplitFork
open Finset SplitAxis
variable {n : ℕ} {D : Finset (Finset (Fin n))} {R A B C E F : Finset (Fin n)}
  {a b c d r z w : Fin n}

structure Tri (R : Finset (Fin n)) (D : Finset (Finset (Fin n))) (r a b c : Fin n)
    (A B C : Finset (Fin n)) : Prop where
  law : Rule R D r
  ha : a ∈ R
  hb : b ∈ R
  hc : c ∈ R
  ma : A ∈ D
  mb : B ∈ D
  mc : C ∈ D
  sa : iso A a b c
  sb : iso B b c a
  sc : iso C c a b

lemma Tri.rot (t : Tri R D r a b c A B C) : Tri R D r b c a B C A :=
  ⟨t.law,t.hb,t.hc,t.ha,t.mb,t.mc,t.ma,t.sb,t.sc,t.sa⟩

set_option maxHeartbeats 900000

lemma Tri.uniqueBit (t : Tri R D r a b c A B C) (hE : E ∈ D)
    (s : iso E a b c) (hd : d ∈ R) (ea : a ∈ A ↔ d ∈ A) (ne : ¬(a ∈ E ↔ d ∈ E)) : False := by
  have sa := t.sa
  have sb := t.sb
  have sc := t.sc
  unfold iso at sa sb sc s
  have ad : a ≠ d := by grind
  have bd : b ≠ d := by grind
  have cd : c ≠ d := by grind
  by_cases p : b ∈ B ↔ d ∈ B
  · by_cases q : c ∈ C ↔ d ∈ C
    · apply t.law.fan a t.ha b t.hb c t.hc d hd E hE C t.mc B t.mb A t.ma
      all_goals simp only [solo,duo,iso]; grind
    · apply t.law.pair t.ha t.hc t.hb hd bd hE t.mc t.mb
      all_goals simp only [solo,duo,iso]; grind
  · by_cases q : c ∈ C ↔ d ∈ C
    · apply t.law.pair t.ha t.hb t.hc hd cd hE t.mb t.mc
      all_goals simp only [solo,duo,iso]; grind
    · apply t.law.pair t.hb t.hc t.ha hd ad t.mb t.mc t.ma
      all_goals simp only [solo,duo,iso]; grind

lemma Tri.unique (t : Tri R D r a b c A B C) (hE : E ∈ D) (s : iso E a b c) :
    A = E := by
  have u : Tri R D r a b c E B C := ⟨t.law,t.ha,t.hb,t.hc,hE,t.mb,t.mc,s,t.sb,t.sc⟩
  have g (d : Fin n) (hd : d ∈ R) : (a ∈ A ↔ d ∈ A) ↔ (a ∈ E ↔ d ∈ E) :=
    ⟨fun ha => by_contradiction (t.uniqueBit hE s hd ha),
     fun ha => by_contradiction (u.uniqueBit t.ma t.sa hd ha)⟩
  have w := g r t.law.inside
  simp only [t.law.away _ t.ma,t.law.away _ hE,iff_false,not_iff_not] at w
  ext i
  by_cases h : i ∈ R
  · have := g i h
    grind
  exact iff_of_false (fun m => h (t.law.sub _ t.ma m)) (fun m => h (t.law.sub _ hE m))

def quiet (E : Finset (Fin n)) (a b c : Fin n) : Prop :=
  (a ∈ E ↔ b ∈ E) ∧ (a ∈ E ↔ c ∈ E)

lemma quiet.rot (s : quiet E a b c) : quiet E b c a := by unfold quiet at *; grind

lemma mark (h : Rule R D r) (ha : a ∈ R) (hE : E ∈ D) (ne : E ≠ ∅) :
    ∃ z ∈ R, ¬(a ∈ E ↔ z ∈ E) := by
  by_cases q : a ∈ E
  · exact ⟨r,h.inside,fun u => h.away _ hE (u.mp q)⟩
  obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr ne
  exact ⟨z,h.sub _ hE hz,fun u => q (u.mpr hz)⟩

lemma Tri.two (t : Tri R D r a b c A B C) (hE : E ∈ D)
    (s : quiet E a b c) (hz : z ∈ R) (ze : ¬(a ∈ E ↔ z ∈ E)) :
    (b ∈ B ↔ z ∈ B) ∨ (c ∈ C ↔ z ∈ C) := by
  have sa := t.sa
  have sb := t.sb
  have sc := t.sc
  unfold iso at sa sb sc
  unfold quiet at s
  by_contra! bad
  by_cases ea : a ∈ A ↔ z ∈ A
  · apply t.law.pair t.hb t.hc t.ha hz (by grind) t.mb t.mc t.ma
    all_goals simp only [solo,duo,iso]; grind
  · apply t.law.four t.ha t.hb t.hc hz t.ma t.mb t.mc hE
    all_goals simp only [solo,iso]; grind

lemma Tri.cases (t : Tri R D r a b c A B C) (hE : E ∈ D)
    (s : quiet E a b c) (hz : z ∈ R) (ze : ¬(a ∈ E ↔ z ∈ E)) :
    ((b ∈ B ↔ z ∈ B) ∧ (c ∈ C ↔ z ∈ C)) ∨
    ((c ∈ C ↔ z ∈ C) ∧ (a ∈ A ↔ z ∈ A)) ∨
    ((a ∈ A ↔ z ∈ A) ∧ (b ∈ B ↔ z ∈ B)) := by
  have e := t.two hE s hz ze
  have f := t.rot.two hE s.rot hz (by unfold quiet at s; grind)
  have g := t.rot.rot.two hE s.rot.rot hz (by unfold quiet at s; grind)
  grind

lemma Tri.interior (t : Tri R D r a b c A B C) (hE : E ∈ D)
    (s : quiet E a b c) (hz : z ∈ R) (ze : ¬(a ∈ E ↔ z ∈ E))
    (bz : b ∈ B ↔ z ∈ B) (cz : c ∈ C ↔ z ∈ C) :
    Tri R D r z b c E C B := by
  have sb := t.sb
  have sc := t.sc
  refine ⟨t.law,hz,t.hb,t.hc,hE,t.mc,t.mb,?_,?_,?_⟩
  all_goals unfold quiet at s; unfold iso at *; grind

lemma Tri.shared (t : Tri R D r a b c A B C) (hE : E ∈ D) (s : quiet E a b c)
    (hF : F ∈ D) (v : quiet F a b c) (hz : z ∈ R)
    (ze : ¬(a ∈ E ↔ z ∈ E)) (zf : ¬(a ∈ F ↔ z ∈ F)) : E = F := by
  rcases t.cases hE s hz ze with ⟨u,w⟩|⟨u,w⟩|⟨u,w⟩
  · apply (t.interior hE s hz ze u w).unique hF
    unfold quiet at v; unfold iso; grind
  · apply (t.rot.interior hE s.rot hz (by unfold quiet at s; grind) u w).unique hF
    unfold quiet at v; unfold iso; grind
  · apply (t.rot.rot.interior hE s.rot.rot hz (by unfold quiet at s; grind) u w).unique hF
    unfold quiet at v; unfold iso; grind
end SplitFork

namespace SplitFork
open Finset SplitAxis
variable {n : ℕ} {D : Finset (Finset (Fin n))} {R A B C E F : Finset (Fin n)}
  {a b c r z w : Fin n}

set_option maxHeartbeats 1200000

lemma Tri.exclusion (t : Tri R D r a b c A B C) (hE : E ∈ D) (s : quiet E a b c)
    (hF : F ∈ D) (v : quiet F a b c) (hz : z ∈ R) (hw : w ∈ R)
    (ze : ¬(a ∈ E ↔ z ∈ E)) (wf : ¬(a ∈ F ↔ w ∈ F))
    (bz : b ∈ B ↔ z ∈ B) (cz : c ∈ C ↔ z ∈ C) : E = F := by
  by_contra ne
  have zf : a ∈ F ↔ z ∈ F := by_contradiction (fun q => ne (t.shared hE s hF v hz ze q))
  have we : a ∈ E ↔ w ∈ E := by_contradiction (fun q => ne (t.shared hE s hF v hw q wf))
  have key := t.two hF v hw wf
  have sb := t.sb
  have sc := t.sc
  unfold iso at sb sc
  unfold quiet at s v
  have ez : solo E z w b c := by unfold solo iso; grind
  have fw : solo F w z b c := by unfold solo iso; grind
  by_cases bw : b ∈ B ↔ w ∈ B
  · by_cases cw : c ∈ C ↔ w ∈ C
    · apply t.law.four hz hw t.hb t.hc hE hF t.mc t.mb ez fw
      all_goals simp only [solo,iso]; grind
    · apply t.law.pair hz t.hc t.hb hw (by grind) hE t.mb t.mc
      all_goals simp only [solo,duo,iso]; grind
  · apply t.law.pair hz t.hb t.hc hw (by grind) hE t.mc t.mb
    all_goals simp only [solo,duo,iso]; grind

lemma Tri.external (t : Tri R D r a b c A B C)
    (hE : E ∈ D) (ne : E ≠ ∅) (s : quiet E a b c)
    (hF : F ∈ D) (nf : F ≠ ∅) (v : quiet F a b c) : E = F := by
  obtain ⟨z,hz,ze⟩ := mark t.law t.ha hE ne
  obtain ⟨w,hw,wf⟩ := mark t.law t.ha hF nf
  rcases t.cases hE s hz ze with ⟨u,m⟩|⟨u,m⟩|⟨u,m⟩
  · exact t.exclusion hE s hF v hz hw ze wf u m
  · exact t.rot.exclusion hE s.rot hF v.rot hz hw
      (by unfold quiet at s; grind) (by unfold quiet at v; grind) u m
  · exact t.rot.rot.exclusion hE s.rot.rot hF v.rot.rot hz hw
      (by unfold quiet at s; grind) (by unfold quiet at v; grind) u m

lemma Tri.residual (t : Tri R D r a b c A B C)
    (hE : E ∈ D) (na : E ≠ A) (nb : E ≠ B) (nc : E ≠ C) : quiet E a b c := by
  have f : ¬iso E a b c := fun e => na (t.unique hE e).symm
  have g : ¬iso E b c a := fun e => nb (t.rot.unique hE e).symm
  have j : ¬iso E c a b := fun e => nc (t.rot.rot.unique hE e).symm
  unfold iso at f g j
  unfold quiet
  grind

lemma Rule.flat (h : Rule R D r) (sz : 5 ≤ (D.erase ∅).card) : Flat R D := by
  intro a ha b hb c hc A hA B hB C hC u v m
  have t : Tri R D r a b c A B C := ⟨h,ha,hb,hc,hA,hB,hC,u,v,m⟩
  let G := (((D.erase ∅).erase A).erase B).erase C
  have sm : G.card ≤ 1 := by
    apply card_le_one.mpr
    intro E he F hf
    simp only [G,mem_erase] at he hf
    obtain ⟨ec,eb,ea,ne,de⟩ := he
    obtain ⟨fc,fb,fa,nf,df⟩ := hf
    exact t.external de ne (t.residual de ea eb ec) df nf (t.residual df fa fb fc)
  have e₁ := pred_card_le_card_erase (s := D.erase ∅) (a := A)
  have e₂ := pred_card_le_card_erase (s := (D.erase ∅).erase A) (a := B)
  have e₃ := pred_card_le_card_erase (s := ((D.erase ∅).erase A).erase B) (a := C)
  unfold G at sm
  omega
end SplitFork

theorem two_weakly_compatible_square_order {n : ℕ}
    (S : Finset (Finset (Fin n))) (hs : split_sides_two_weakly_compatible S)
    (x y r : Fin n) (xy : x ≠ y) (rx : r ≠ x) (ry : r ≠ y) (hr : ∀ B ∈ S, r ∉ B)
    (sz : 5 ≤ ((SplitPuncture.face (SplitPuncture.face S x) y).erase ∅).card) :
    ∃ f : Fin n → ℕ, ∀ A ∈ SplitPuncture.face (SplitPuncture.face S x) y,
      (∀ i ∈ A, ∀ j ∈ SplitFour.rest x y, j ∉ A → f i < f j) ∨
      (∀ i ∈ A, ∀ j ∈ SplitFour.rest x y, j ∉ A → f j < f i) := by
  have h := SplitFork.allowed hs xy (SplitFour.rest_mem.mpr ⟨rx,ry⟩) hr
  exact SplitAxis.order h.inside h.sub h.away (h.flat sz)
    ((show 4 ≤ 5 by decide).trans (sz.trans (Finset.card_le_card (Finset.erase_subset _ _))))
