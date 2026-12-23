import AFTD.Prelude

/-!
# cake_four_rational_bonus_obstruction

Topic: fair_division   Node: f73bb0a83fdd

Provenance: original. Related work: OP-4191, IN-2625. Test of the connected bonus step after one trim over the ordered fields of cake_two_intervals_ordered_field_criterion. Uses the finite avoidance idea of cake_finite_avoidance_criterion. Experiment 75593.

There exists an order automorphism E of the rational numbers fixing 0 and 4 with 100/101 < (E(v)−E(u))/(v−u) < 101/100 for all rationals u<v. Take any rationals 0<x<y<z<4. Let a be the four successive lengths from 0 through x, y, z to 4, and b the four successive lengths from 0 through E(x), E(y), E(z) to 4. For every permutation p of indices 0 through 3, the following cannot all hold. The first two assigned a-values are equal. The last two assigned b-values are equal and at least as large as each of the first two assigned b-values. The smaller of the last two assigned a-values is at most the first assigned a-value.
-/

open Finset
namespace CakeHoles
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2400
abbrev Pt := ℝ × ℝ
abbrev Graph := Finset Pt

def Edge (p q : Pt) : Prop :=
  100*(q.1-p.1) < 101*(q.2-p.2) ∧ 100*(q.2-p.2) < 101*(q.1-p.1)
def Near (p q : Pt) : Prop := p=q ∨ Edge p q ∨ Edge q p
def Tight (P : Graph) := ∀ p ∈ P, ∀ q ∈ P, Near p q

def clash (x y z : ℝ) :=
  x+y=z ∨ x+z=y ∨ y+z=x ∨ x+y=z+4 ∨ x+z=y+4 ∨ y+z=x+4

def clean (P : Graph) :=
  ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
  ¬ Irrational p.1 → ¬ Irrational q.1 → ¬ Irrational r.1 →
  clash p.1 q.1 r.1 → clash p.2 q.2 r.2 → False

def Good (P : Graph) := Tight P ∧ (∀ p ∈ P, Irrational p.1 ↔ Irrational p.2) ∧ clean P

lemma sym {p q : Pt} (h : Near p q) : Near q p := by
  rcases h with h|h|h
  · exact .inl h.symm
  · exact .inr (.inr h)
  exact .inr (.inl h)

lemma pin {p q : Pt} (h : Near p q) (e : p.1 = q.1) : p=q := by
  unfold Near Edge at h
  rcases h with h|h|h
  · exact h
  all_goals exfalso; linarith

lemma tilt {p q : Pt} (h : Near p q) :
    |(p.2-p.1)-(q.2-q.1)| ≤ |p.1-q.1|/100 := by
  have u := le_abs_self (p.1-q.1)
  have v := neg_le_abs (p.1-q.1)
  unfold Near Edge at h
  rcases h with h|h|h
  · simp [h]
  all_goals apply abs_le.mpr; constructor <;> linarith

lemma rev {P : Graph} (g : Good P) : Good (P.image Prod.swap) := by
  classical
  constructor
  · intro p hp q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    rcases g.1 x hx y hy with e|e|e
    · exact .inl (congrArg Prod.swap e)
    · exact .inr (.inl e.symm)
    exact .inr (.inr e.symm)
  constructor
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (g.2.1 p hp).symm
  intro p hp q hq r hr u v w i j k s t
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
  exact g.2.2 x hx y hy z hz
    (fun a => u (congrArg Prod.swap a)) (fun a => v (congrArg Prod.swap a))
    (fun a => w (congrArg Prod.swap a))
    (mt (g.2.1 x hx).mp i) (mt (g.2.1 y hy).mp j) (mt (g.2.1 z hz).mp k) t s

def botY (p : Pt) (x : ℝ) :=
  p.2 + min (100*(x-p.1)/101) (101*(x-p.1)/100)
def topY (p : Pt) (x : ℝ) :=
  p.2 + max (100*(x-p.1)/101) (101*(x-p.1)/100)

lemma room {p q : Pt} {x : ℝ} (n : Near p q) (m : p.1 ≠ x) :
    botY p x < topY q x := by
  have a := min_le_left (100*(x-p.1)/101) (101*(x-p.1)/100)
  have b := min_le_right (100*(x-p.1)/101) (101*(x-p.1)/100)
  have c := le_max_left (100*(x-q.1)/101) (101*(x-q.1)/100)
  have d := le_max_right (100*(x-q.1)/101) (101*(x-q.1)/100)
  unfold botY topY
  rcases n with rfl|e|e
  · rcases lt_or_gt_of_ne m with l|l <;> linarith
  all_goals unfold Edge at e; linarith

lemma between {p : Pt} {x y : ℝ} (a : botY p x < y) (b : y < topY p x) :
    Near p (x,y) := by
  unfold botY at a
  unfold topY at b
  right
  by_cases h : p.1 < x
  · left
    have u : 100*(x-p.1)/101 < 101*(x-p.1)/100 := by linarith
    rw [min_eq_left u.le] at a
    rw [max_eq_right u.le] at b
    unfold Edge
    dsimp
    constructor <;> linarith
  right
  have u : 101*(x-p.1)/100 ≤ 100*(x-p.1)/101 := by linarith
  rw [min_eq_right u] at a
  rw [max_eq_left u] at b
  unfold Edge
  dsimp
  constructor <;> linarith

lemma avoid (T : Finset ℝ) (a b : ℝ) (lt : a < b) :
    ∃ r : ℚ, a < r ∧ (r:ℝ) < b ∧ (r:ℝ) ∉ T := by
  classical
  induction T using Finset.induction_on generalizing a b with
  | empty =>
    obtain ⟨r,l,u⟩ := exists_rat_btwn lt
    exact ⟨r,l,u,by simp⟩
  | @insert t T _ ih =>
    by_cases e : a < t
    · obtain ⟨r,l,h,n⟩ := ih a (min b t) (lt_min lt e)
      have c := lt_min_iff.mp h
      exact ⟨r,l,c.1,by simp [n,c.2.ne]⟩
    obtain ⟨r,l,u,n⟩ := ih a b lt
    exact ⟨r,l,u,by simp [n,((le_of_not_gt e).trans_lt l).ne']⟩

lemma freshY {P : Graph} (ne : P.Nonempty) (g : Tight P)
    {x : ℝ} (free : ∀ p ∈ P, p.1 ≠ x) :
    ∃ r : ℚ, (∀ p ∈ P, Near p (x,(r:ℝ))) ∧
      (∀ p ∈ P, ∀ q ∈ P, ¬ clash p.2 q.2 (r:ℝ)) := by
  classical
  obtain ⟨p,hp,lp⟩ := P.exists_max_image (fun p => botY p x) ne
  obtain ⟨q,hq,uq⟩ := P.exists_min_image (fun q => topY q x) ne
  let D (u : Pt × Pt) : Finset ℝ :=
    {u.1.2+u.2.2,u.2.2-u.1.2,u.1.2-u.2.2,u.1.2+u.2.2-4,u.2.2-u.1.2+4,u.1.2-u.2.2+4}
  obtain ⟨r,l,h,t⟩ := avoid ((P ×ˢ P).biUnion D) _ _ (room (g p hp q hq) (free p hp))
  refine ⟨r,fun v hv => between ((lp v hv).trans_lt l) (h.trans_le (uq v hv)),?_⟩
  intro s hs v hv bad
  apply t
  refine mem_biUnion.mpr ⟨(s,v),mem_product.mpr ⟨hs,hv⟩,?_⟩
  simp only [D,mem_insert,mem_singleton]
  rcases bad with a|a|a|a|a|a
  · exact .inl (by linarith)
  · exact .inr (.inl (by linarith))
  · exact .inr (.inr (.inl (by linarith)))
  · exact .inr (.inr (.inr (.inl (by linarith))))
  · exact .inr (.inr (.inr (.inr (.inl (by linarith)))))
  exact .inr (.inr (.inr (.inr (.inr (by linarith)))))


lemma dom {P : Graph} (ne : P.Nonempty) (g : Good P) (x : ℚ) :
    ∃ Q : Graph, P ⊆ Q ∧ Good Q ∧ ∃ y : ℚ, ((x:ℝ),(y:ℝ)) ∈ Q := by
  classical
  have rat (u : ℚ) : ¬ Irrational (u:ℝ) := fun h => h ⟨u,rfl⟩
  by_cases ex : ∃ p ∈ P, p.1 = (x:ℝ)
  · obtain ⟨⟨z,w⟩,hp,e⟩ := ex
    change z = _ at e
    subst z
    have nw : ¬ Irrational w := mt (g.2.1 _ hp).mpr (rat x)
    obtain ⟨y,e⟩ := exists_rat_of_not_irrational nw
    subst w
    exact ⟨P,Subset.rfl,g,y,hp⟩
  push Not at ex
  obtain ⟨y,ny,cy⟩ := freshY ne g.1 ex
  let a : Pt := ((x:ℝ),(y:ℝ))
  refine ⟨insert a P,subset_insert _ _,?_,y,mem_insert_self _ _⟩
  have aux (p q : Pt) (hp : p ∈ P) (hq : q ∈ P) :
      ¬clash a.2 p.2 q.2 ∧ ¬clash p.2 a.2 q.2 ∧ ¬clash p.2 q.2 a.2 := by
    have w : ¬clash p.2 q.2 a.2 := cy p hp q hq
    simp only [clash,add_comm] at w ⊢
    tauto
  constructor
  · intro p hp q hq
    rcases mem_insert.mp hp with rfl|hp <;> rcases mem_insert.mp hq with rfl|hq
    · exact .inl rfl
    · exact sym (ny q hq)
    · exact ny p hp
    exact g.1 p hp q hq
  constructor
  · intro p hp
    rcases mem_insert.mp hp with he|hp
    · rw [he]
      exact iff_of_false (rat x) (rat y)
    exact g.2.1 _ hp
  intro p hp q hq r hr u v w i j k s t
  rcases mem_insert.mp hp with hp|hp <;>
    rcases mem_insert.mp hq with hq|hq <;>
      rcases mem_insert.mp hr with hr|hr
  · exact u (hp.trans hq.symm)
  · exact u (hp.trans hq.symm)
  · exact v (hp.trans hr.symm)
  · rw [hp] at t; exact (aux q r hq hr).1 t
  · exact w (hq.trans hr.symm)
  · rw [hq] at t; exact (aux p r hp hr).2.1 t
  · rw [hr] at t; exact (aux p q hp hq).2.2 t
  exact g.2.2 p hp q hq r hr u v w i j k s t

lemma both {P : Graph} (ne : P.Nonempty) (g : Good P) (x : ℚ) :
    ∃ Q : Graph, P ⊆ Q ∧ Good Q ∧ (∃ y : ℚ, ((x:ℝ),(y:ℝ)) ∈ Q) ∧
      (∃ y : ℚ, ((y:ℝ),(x:ℝ)) ∈ Q) := by
  classical
  obtain ⟨D,d,gd,u,hu⟩ := dom ne g x
  obtain ⟨C,c,gc,v,hv⟩ := dom ((ne.mono d).image _) (rev gd) x
  have emb (p : Pt) (hp : p ∈ D) : p ∈ C.image Prod.swap :=
    mem_image.mpr ⟨p.swap,c (mem_image_of_mem _ hp),rfl⟩
  exact ⟨_,fun p hp => emb p (d hp),rev gc,⟨u,emb _ hu⟩,
    ⟨v,mem_image.mpr ⟨_,hv,rfl⟩⟩⟩

lemma complete (H : Graph) (ne : H.Nonempty) (g : Good H) :
    ∃ E : ℚ ≃o ℚ, (∀ a b : ℚ, a < b → 100*(b-a) < 101*(E b-E a) ∧ 100*(E b-E a) < 101*(b-a)) ∧
      (∀ x : ℚ, ∀ p ∈ H, Near ((x:ℝ),(E x:ℝ)) p) ∧
      ∀ x y z : ℚ, x ≠ y → x ≠ z → y ≠ z → x+y=z → E y+E z ≠ E x+4 := by
  classical
  let D := {Q : Graph // Q.Nonempty ∧ Good Q}
  obtain ⟨r,onto⟩ := exists_surjective_nat ℚ
  let step (j : ℕ) (s : D) := both s.2.1 s.2.2 (r j)
  let extendAt (j : ℕ) (s : D) : D :=
    ⟨(step j s).choose,s.2.1.mono (step j s).choose_spec.1,(step j s).choose_spec.2.1⟩
  let L (j : ℕ) := Nat.rec (motive:=fun _ => D) ⟨H,ne,g⟩ extendAt j
  let P (j : ℕ) := (L j).val
  have inc : Monotone P := monotone_nat_of_le_succ (fun j => (step j (L j)).choose_spec.1)
  have domAll (x : ℚ) : ∃ y : ℚ, ∃ j, ((x:ℝ),(y:ℝ)) ∈ P j := by
    obtain ⟨j,rfl⟩ := onto x
    obtain ⟨y,hy⟩ := (step j (L j)).choose_spec.2.2.1
    exact ⟨y,j+1,hy⟩
  choose f idx entry using domAll
  let pt (x : ℚ) : Pt := ((x:ℝ),(f x:ℝ))
  have m (x : ℚ) (j : ℕ) (hj : idx x ≤ j) : pt x ∈ P j := inc hj (entry x)
  have strict : StrictMono f := by
    intro x y lt
    let j := max (idx x) (idx y)
    have xlt : (x:ℝ) < y := by exact_mod_cast lt
    have h : Near (pt x) (pt y) := (L j).2.2.1 _ (m x j (le_max_left _ _)) _ (m y j (le_max_right _ _))
    have t : (f x:ℝ) < f y := by
      rcases h with e|e|e
      · exact (xlt.ne (congrArg Prod.fst e)).elim
      all_goals dsimp [Edge,pt] at e; linarith
    exact_mod_cast t
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨i,rfl⟩ := onto y
    obtain ⟨x,hx⟩ := (step i (L i)).choose_spec.2.2.2
    let j := max (idx x) (i+1)
    have u : ((x:ℝ),(r i:ℝ)) ∈ P j := inc (show i+1 ≤ j from le_max_right _ _) hx
    have t := pin ((L j).2.2.1 _ (m x j (le_max_left _ _)) _ u) rfl
    have v : (f x:ℝ) = (r i:ℝ) := congrArg Prod.snd t
    exact ⟨x,by exact_mod_cast v⟩
  refine ⟨strict.orderIsoOfSurjective f sur,?_,?_,?_⟩
  · intro x y lt
    let j := max (idx x) (idx y)
    have xlt : (x:ℝ) < y := by exact_mod_cast lt
    have v : Near (pt x) (pt y) := (L j).2.2.1 _ (m x j (le_max_left _ _)) _ (m y j (le_max_right _ _))
    rcases v with e|e|e
    · exact (xlt.ne (congrArg Prod.fst e)).elim
    · change 100*(y-x) < 101*(f y-f x) ∧ 100*(f y-f x) < 101*(y-x)
      dsimp [Edge,pt] at e
      exact_mod_cast e
    dsimp [Edge,pt] at e
    exfalso
    linarith
  · intro x p hp
    exact (L (idx x)).2.2.1 _ (entry x) _ (inc (Nat.zero_le (idx x)) (show p ∈ P 0 from hp))
  intro x y z n₁ n₂ n₃ h bad
  let j := idx x + idx y + idx z
  have neq (a b : ℚ) (ab : a ≠ b) : pt a ≠ pt b := fun q => ab
    (Rat.cast_injective (α:=ℝ) (congrArg Prod.fst q))
  have rational (a : ℚ) : ¬Irrational (pt a).1 := fun h => h ⟨a,rfl⟩
  apply (L j).2.2.2.2 _ (m x j (by unfold j; omega)) _ (m y j (by unfold j; omega))
    _ (m z j (by unfold j; omega)) (neq _ _ n₁) (neq _ _ n₂) (neq _ _ n₃)
    (rational x) (rational y) (rational z)
  · left
    change (x:ℝ)+y=z
    exact_mod_cast h
  change f y + f z = f x+4 at bad
  have v : (f y:ℝ)+f z=f x+4 := by exact_mod_cast bad
  exact .inr (.inr (.inr (.inr (.inr v))))


def pins (h : ℝ) : Graph :=
  {(0,0),(1-h,1-3*h),(1+3*h,1+h),(2-2*h,2-2*h),(2+2*h,2+2*h),(3+h,3-h),(4,4)}

lemma pinned {h : ℝ} (p : 0 < h) (s : h < 1/10000) (irr : Irrational h) :
    Good (pins h) := by
  have i0 : Irrational (1-h) := by
    rintro ⟨r,e⟩
    apply irr
    refine ⟨(1-r)/1,?_⟩
    push_cast
    linarith
  have i1 : Irrational (1-3*h) := by
    rintro ⟨r,e⟩
    apply irr
    refine ⟨(1-r)/3,?_⟩
    push_cast
    linarith
  have i2 : Irrational (1+3*h) := by
    rintro ⟨r,e⟩
    apply irr
    refine ⟨(r-1)/3,?_⟩
    push_cast
    linarith
  have i3 : Irrational (1+h) := by
    rintro ⟨r,e⟩
    apply irr
    refine ⟨(r-1)/1,?_⟩
    push_cast
    linarith
  have i4 : Irrational (2-2*h) := by
    rintro ⟨r,e⟩
    apply irr
    refine ⟨(2-r)/2,?_⟩
    push_cast
    linarith
  have i5 : Irrational (2+2*h) := by
    rintro ⟨r,e⟩
    apply irr
    refine ⟨(r-2)/2,?_⟩
    push_cast
    linarith
  have i6 : Irrational (3+h) := by
    rintro ⟨r,e⟩
    apply irr
    refine ⟨(r-3)/1,?_⟩
    push_cast
    linarith
  have i7 : Irrational (3-h) := by
    rintro ⟨r,e⟩
    apply irr
    refine ⟨(3-r)/1,?_⟩
    push_cast
    linarith
  have irr0 : ¬ Irrational (0:ℝ) := fun e => e ⟨0,by simp⟩
  have irr4 : ¬ Irrational (4:ℝ) := fun e => e ⟨4,by norm_num⟩
  have kind (u : Pt) (hu : u ∈ pins h) :
      Irrational u.1 ↔ Irrational u.2 := by
    simp only [pins,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> simp only [i0,i1,i2,i3,i4,i5,i6,i7,iff_self]
  have ends (u : Pt) (hu : u ∈ pins h) (nu : ¬ Irrational u.1) :
      u = (0,0) ∨ u = (4,4) := by
    simp only [pins,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact .inl rfl | exact .inr rfl |
      exfalso; apply nu; assumption
  refine ⟨?_,kind,?_⟩
  · intro u hu v hv
    simp only [pins,mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact .inl rfl |
      right; first | (left; unfold Edge; dsimp; constructor <;> linarith only [p,s]) |
        (right; unfold Edge; dsimp; constructor <;> linarith only [p,s])
  intro x hx y hy z hz xy xz yz a b c _ _
  have i := ends x hx a
  have j := ends y hy b
  have k := ends z hz c
  grind

def rad (x y z : ℝ) := max |x| (max |y| |z|)

lemma parts {x y z : ℝ} (r : ℝ) (e : r = rad x y z) :
    0 ≤ r ∧ |x| ≤ r ∧ |y| ≤ r ∧ |z| ≤ r := by
  subst r
  unfold rad
  refine ⟨(abs_nonneg x).trans (le_max_left _ _),le_max_left _ _,
    le_trans (le_max_left _ _) (le_max_right _ _),le_trans (le_max_right _ _) (le_max_right _ _)⟩

lemma shrinkRad {x y z r : ℝ} (e : r = rad x y z)
    (a : |x| ≤ r/2) (b : |y| ≤ r/2) (c : |z| ≤ r/2) : x=0 ∧ y=0 ∧ z=0 := by
  have u : r ≤ r/2 := e.trans_le (max_le a (max_le b c))
  exact ⟨abs_nonpos_iff.mp (by linarith),abs_nonpos_iff.mp (by linarith),
    abs_nonpos_iff.mp (by linarith)⟩


abbrev I := Fin 4
def pair (a b : I → ℝ) (i j k l : I) :=
  a i = a j ∧ b k = b l ∧ b i ≤ b k ∧ b j ≤ b k ∧ min (a k) (a l) ≤ a i

lemma classify (p : I ≃ I) (a b : I → ℝ) (ok : pair a b (p 0) (p 1) (p 2) (p 3)) :
    pair a b 0 1 2 3 ∨
    pair a b 0 2 1 3 ∨
    pair a b 0 3 1 2 ∨
    pair a b 1 2 0 3 ∨
    pair a b 1 3 0 2 ∨
    pair a b 2 3 0 1 := by
  have h : ∀ p : I → I, p 0 ≠ p 1 → p 0 ≠ p 2 → p 0 ≠ p 3 →
      p 1 ≠ p 2 → p 1 ≠ p 3 → p 2 ≠ p 3 →
      (((p 0=0 ∧ p 1=1) ∨ (p 0=1 ∧ p 1=0)) ∧ ((p 2=2 ∧ p 3=3) ∨ (p 2=3 ∧ p 3=2))) ∨
      (((p 0=0 ∧ p 1=2) ∨ (p 0=2 ∧ p 1=0)) ∧ ((p 2=1 ∧ p 3=3) ∨ (p 2=3 ∧ p 3=1))) ∨
      (((p 0=0 ∧ p 1=3) ∨ (p 0=3 ∧ p 1=0)) ∧ ((p 2=1 ∧ p 3=2) ∨ (p 2=2 ∧ p 3=1))) ∨
      (((p 0=1 ∧ p 1=2) ∨ (p 0=2 ∧ p 1=1)) ∧ ((p 2=0 ∧ p 3=3) ∨ (p 2=3 ∧ p 3=0))) ∨
      (((p 0=1 ∧ p 1=3) ∨ (p 0=3 ∧ p 1=1)) ∧ ((p 2=0 ∧ p 3=2) ∨ (p 2=2 ∧ p 3=0))) ∨
      (((p 0=2 ∧ p 1=3) ∨ (p 0=3 ∧ p 1=2)) ∧ ((p 2=0 ∧ p 3=1) ∨ (p 2=1 ∧ p 3=0))) := by decide +kernel
  have conv (i j k l : I) (s :
      ((p 0 = i ∧ p 1 = j) ∨ (p 0 = j ∧ p 1 = i)) ∧
      ((p 2 = k ∧ p 3 = l) ∨ (p 2 = l ∧ p 3 = k))) :
      pair a b i j k l := by
    unfold pair at ok ⊢
    rcases s with ⟨⟨u,v⟩|⟨u,v⟩,⟨w,x⟩|⟨w,x⟩⟩ <;>
      rw [u,v,w,x] at ok
    all_goals
      obtain ⟨e,f,s,t,g⟩ := ok
      try simp only [min_comm] at g ⊢
      refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith
  have ne : ∀ i j : I, i ≠ j → p i ≠ p j := fun _ _ => p.injective.ne
  have v := h p (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
    (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
  exact v.imp (conv _ _ _ _) (Or.imp (conv _ _ _ _) (Or.imp (conv _ _ _ _)
    (Or.imp (conv _ _ _ _) (Or.imp (conv _ _ _ _) (conv _ _ _ _)))))

def pieces (x y z : ℝ) : I → ℝ := ![x,y-x,z-y,4-z]

lemma at_pin {E : ℚ ≃o ℚ} {h : ℝ}
    (near : ∀ x : ℚ, ∀ p ∈ pins h, Near ((x:ℝ),(E x:ℝ)) p)
    (x : ℚ) (u v r : ℝ) (pin : (u,v) ∈ pins h) (d : |(x:ℝ)-u| ≤ r) :
    -r/100 ≤ ((E x:ℝ)-x)-(v-u) ∧ ((E x:ℝ)-x)-(v-u) ≤ r/100 := by
  have w := tilt (near x (u,v) pin)
  change |((E x:ℝ)-x)-(v-u)| ≤ |(x:ℝ)-u|/100 at w
  have t := abs_le.mp w
  constructor <;> linarith


lemma mixed01 {E : ℚ ≃o ℚ} {h : ℝ} (p : 0 < h) (irr : Irrational h)
    (near : ∀ x : ℚ, ∀ t ∈ pins h, Near ((x:ℝ),(E x:ℝ)) t)
    (x y z : ℚ)
    (ok : pair (pieces x y z) (pieces (E x) (E y) (E z)) 0 1 2 3) : False := by
  let r := rad ((x:ℝ)-(1-h)) ((y:ℝ)-(2-2*h)) ((z:ℝ)-(3+h))
  obtain ⟨nr,r₁,r₂,r₃⟩ := parts r (show r=rad ((x:ℝ)-(1-h)) ((y:ℝ)-(2-2*h)) ((z:ℝ)-(3+h)) from rfl)
  have hx := at_pin near x (1-h) (1-3*h) r (by simp [pins]) r₁
  have hy := at_pin near y (2-2*h) (2-2*h) r (by simp [pins]) r₂
  have hz := at_pin near z (3+h) (3-h) r (by simp [pins]) r₃
  change (x:ℝ) = ((y:ℝ)-x) ∧ ((E z:ℝ)-E y) = (4-(E z:ℝ)) ∧
    (E x:ℝ) ≤ ((E z:ℝ)-E y) ∧ ((E y:ℝ)-E x) ≤ ((E z:ℝ)-E y) ∧
    min ((z:ℝ)-y) (4-(z:ℝ)) ≤ (x:ℝ) at ok
  obtain ⟨e,f,a,b,m⟩ := ok
  have zero : r ≤ r/2 := by
    have dx : |(x:ℝ)-(1-h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    have dy : |(y:ℝ)-(2-2*h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    have dz : |(z:ℝ)-(3+h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    exact max_le dx (max_le dy dz)
  have vz := abs_le.mp r₃
  apply irr
  refine ⟨z-3,?_⟩
  push_cast
  linarith

lemma mixed03 {E : ℚ ≃o ℚ} {h : ℝ} (p : 0 < h) (irr : Irrational h)
    (near : ∀ x : ℚ, ∀ t ∈ pins h, Near ((x:ℝ),(E x:ℝ)) t)
    (x y z : ℚ)
    (ok : pair (pieces x y z) (pieces (E x) (E y) (E z)) 0 3 1 2) : False := by
  let r := rad ((x:ℝ)-(1-h)) ((y:ℝ)-(2-2*h)) ((z:ℝ)-(3+h))
  obtain ⟨nr,r₁,r₂,r₃⟩ := parts r (show r=rad ((x:ℝ)-(1-h)) ((y:ℝ)-(2-2*h)) ((z:ℝ)-(3+h)) from rfl)
  have hx := at_pin near x (1-h) (1-3*h) r (by simp [pins]) r₁
  have hy := at_pin near y (2-2*h) (2-2*h) r (by simp [pins]) r₂
  have hz := at_pin near z (3+h) (3-h) r (by simp [pins]) r₃
  change (x:ℝ) = (4-(z:ℝ)) ∧ ((E y:ℝ)-E x) = ((E z:ℝ)-E y) ∧
    (E x:ℝ) ≤ ((E y:ℝ)-E x) ∧ (4-(E z:ℝ)) ≤ ((E y:ℝ)-E x) ∧
    min ((y:ℝ)-x) ((z:ℝ)-y) ≤ (x:ℝ) at ok
  obtain ⟨e,f,a,b,m⟩ := ok
  have zero : r ≤ r/2 := by
    have dx : |(x:ℝ)-(1-h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    have dy : |(y:ℝ)-(2-2*h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    have dz : |(z:ℝ)-(3+h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    exact max_le dx (max_le dy dz)
  have vz := abs_le.mp r₃
  apply irr
  refine ⟨z-3,?_⟩
  push_cast
  linarith

lemma mixed12 {E : ℚ ≃o ℚ} {h : ℝ} (p : 0 < h) (irr : Irrational h)
    (near : ∀ x : ℚ, ∀ t ∈ pins h, Near ((x:ℝ),(E x:ℝ)) t)
    (x y z : ℚ)
    (ok : pair (pieces x y z) (pieces (E x) (E y) (E z)) 1 2 0 3) : False := by
  let r := rad ((x:ℝ)-(1+3*h)) ((y:ℝ)-(2+2*h)) ((z:ℝ)-(3+h))
  obtain ⟨nr,r₁,r₂,r₃⟩ := parts r (show r=rad ((x:ℝ)-(1+3*h)) ((y:ℝ)-(2+2*h)) ((z:ℝ)-(3+h)) from rfl)
  have hx := at_pin near x (1+3*h) (1+h) r (by simp [pins]) r₁
  have hy := at_pin near y (2+2*h) (2+2*h) r (by simp [pins]) r₂
  have hz := at_pin near z (3+h) (3-h) r (by simp [pins]) r₃
  change ((y:ℝ)-x) = ((z:ℝ)-y) ∧ (E x:ℝ) = (4-(E z:ℝ)) ∧
    ((E y:ℝ)-E x) ≤ (E x:ℝ) ∧ ((E z:ℝ)-E y) ≤ (E x:ℝ) ∧
    min (x:ℝ) (4-(z:ℝ)) ≤ ((y:ℝ)-x) at ok
  obtain ⟨e,f,a,b,m⟩ := ok
  have zero : r ≤ r/2 := by
    have dx : |(x:ℝ)-(1+3*h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    have dy : |(y:ℝ)-(2+2*h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    have dz : |(z:ℝ)-(3+h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    exact max_le dx (max_le dy dz)
  have vz := abs_le.mp r₃
  apply irr
  refine ⟨z-3,?_⟩
  push_cast
  linarith

lemma mixed13 {E : ℚ ≃o ℚ} {h : ℝ} (p : 0 < h) (irr : Irrational h)
    (near : ∀ x : ℚ, ∀ t ∈ pins h, Near ((x:ℝ),(E x:ℝ)) t)
    (x y z : ℚ)
    (ok : pair (pieces x y z) (pieces (E x) (E y) (E z)) 1 3 0 2) : False := by
  let r := rad ((x:ℝ)-(1+3*h)) ((y:ℝ)-(2+2*h)) ((z:ℝ)-(3+h))
  obtain ⟨nr,r₁,r₂,r₃⟩ := parts r (show r=rad ((x:ℝ)-(1+3*h)) ((y:ℝ)-(2+2*h)) ((z:ℝ)-(3+h)) from rfl)
  have hx := at_pin near x (1+3*h) (1+h) r (by simp [pins]) r₁
  have hy := at_pin near y (2+2*h) (2+2*h) r (by simp [pins]) r₂
  have hz := at_pin near z (3+h) (3-h) r (by simp [pins]) r₃
  change ((y:ℝ)-x) = (4-(z:ℝ)) ∧ (E x:ℝ) = ((E z:ℝ)-E y) ∧
    ((E y:ℝ)-E x) ≤ (E x:ℝ) ∧ (4-(E z:ℝ)) ≤ (E x:ℝ) ∧
    min (x:ℝ) ((z:ℝ)-y) ≤ ((y:ℝ)-x) at ok
  obtain ⟨e,f,a,b,m⟩ := ok
  have zero : r ≤ r/2 := by
    have dx : |(x:ℝ)-(1+3*h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    have dy : |(y:ℝ)-(2+2*h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    have dz : |(z:ℝ)-(3+h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    exact max_le dx (max_le dy dz)
  have vz := abs_le.mp r₃
  apply irr
  refine ⟨z-3,?_⟩
  push_cast
  linarith

lemma mixed23 {E : ℚ ≃o ℚ} {h : ℝ} (p : 0 < h) (irr : Irrational h)
    (near : ∀ x : ℚ, ∀ t ∈ pins h, Near ((x:ℝ),(E x:ℝ)) t)
    (x y z : ℚ)
    (ok : pair (pieces x y z) (pieces (E x) (E y) (E z)) 2 3 0 1) : False := by
  let r := rad ((x:ℝ)-(1+3*h)) ((y:ℝ)-(2+2*h)) ((z:ℝ)-(3+h))
  obtain ⟨nr,r₁,r₂,r₃⟩ := parts r (show r=rad ((x:ℝ)-(1+3*h)) ((y:ℝ)-(2+2*h)) ((z:ℝ)-(3+h)) from rfl)
  have hx := at_pin near x (1+3*h) (1+h) r (by simp [pins]) r₁
  have hy := at_pin near y (2+2*h) (2+2*h) r (by simp [pins]) r₂
  have hz := at_pin near z (3+h) (3-h) r (by simp [pins]) r₃
  change ((z:ℝ)-y) = (4-(z:ℝ)) ∧ (E x:ℝ) = ((E y:ℝ)-E x) ∧
    ((E z:ℝ)-E y) ≤ (E x:ℝ) ∧ (4-(E z:ℝ)) ≤ (E x:ℝ) ∧
    min (x:ℝ) ((y:ℝ)-x) ≤ ((z:ℝ)-y) at ok
  obtain ⟨e,f,a,b,m⟩ := ok
  have zero : r ≤ r/2 := by
    have dx : |(x:ℝ)-(1+3*h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    have dy : |(y:ℝ)-(2+2*h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    have dz : |(z:ℝ)-(3+h)| ≤ r/2 := by
      apply abs_le.mpr
      rcases min_le_iff.mp m with t|t <;> constructor <;> linarith only [p,nr,hx,hy,hz,e,f,a,b,t]
    exact max_le dx (max_le dy dz)
  have vz := abs_le.mp r₃
  apply irr
  refine ⟨z-3,?_⟩
  push_cast
  linarith


end
end CakeHoles

open CakeHoles
set_option maxHeartbeats 800000

theorem cake_four_rational_bonus_obstruction :
    ∃ E : ℚ ≃o ℚ, E 0 = 0 ∧ E 4 = 4 ∧
      (∀ u v : ℚ, u < v → 100*(v-u) < 101*(E v-E u) ∧ 100*(E v-E u) < 101*(v-u)) ∧
      ∀ x y z : ℚ, 0 < x → x < y → y < z → z < 4 →
      ∀ p : Fin 4 ≃ Fin 4,
        let a : Fin 4 → ℚ := ![x,y-x,z-y,4-z]
        let b : Fin 4 → ℚ := ![E x,E y-E x,E z-E y,4-E z]
        ¬ (a (p 0) = a (p 1) ∧ b (p 2) = b (p 3) ∧
            b (p 0) ≤ b (p 2) ∧ b (p 1) ≤ b (p 2) ∧
            min (a (p 2)) (a (p 3)) ≤ a (p 0)) := by
  obtain ⟨h,irr,p,s⟩ := exists_irrational_btwn (show (0:ℝ)<1/10000 by norm_num)
  obtain ⟨E,slope,near,no⟩ := CakeHoles.complete _ (show (pins h).Nonempty from ⟨(0,0),by simp [pins]⟩)
    (pinned p s irr)
  have z0 : E 0 = 0 := by
    have g := pin (near 0 (0,0) (by simp [pins])) (by norm_num)
    have v : (E 0:ℝ) = 0 := congrArg Prod.snd g
    exact_mod_cast v
  have z4 : E 4 = 4 := by
    have g := pin (near 4 (4,4) (by simp [pins])) (by norm_num)
    have v : (E 4:ℝ) = 4 := congrArg Prod.snd g
    exact_mod_cast v
  refine ⟨E,z0,z4,slope,?_⟩
  intro x y z _ xy yz _ e a b ok
  have A (i : Fin 4) : pieces x y z i = (a i:ℝ) := by
    fin_cases i <;> simp [pieces,a]
  have B (i : Fin 4) : pieces (E x) (E y) (E z) i = (b i:ℝ) := by
    fin_cases i <;> simp [pieces,b]
  have hh : pair (pieces x y z) (pieces (E x) (E y) (E z)) (e 0) (e 1) (e 2) (e 3) := by
    unfold pair
    simp only [A,B]
    exact_mod_cast ok
  rcases classify e _ _ hh with t|t|t|t|t|t
  · exact mixed01 p irr near x y z t
  · have m : (x:ℝ) = (z:ℝ)-y := t.1
    have n : (E y:ℝ)-E x = 4-(E z:ℝ) := t.2.1
    exact no x y z xy.ne (xy.trans yz).ne yz.ne
      (by exact_mod_cast (show (x:ℝ)+y=z by linarith))
      (by exact_mod_cast (show (E y:ℝ)+E z=E x+4 by linarith))
  · exact mixed03 p irr near x y z t
  · exact mixed12 p irr near x y z t
  · exact mixed13 p irr near x y z t
  exact mixed23 p irr near x y z t
