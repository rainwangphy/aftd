import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourLowerCrossingParity

/-!
# ef1_four_flag_crossing

Topic: fair_division   Node: 83d774e3282c

Provenance: helper lemma. OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf . AFTD campaign on four agents, parity method for three common rankings and a two-level observer. Track the winner through one order, identifying the unique pivot and the two sides of its score.

Start from four distinct scores. Each of three changes affects only its own designated slot, and changed singleton scores at different slots are distinct. If all intermediate score vectors have strict winners, the parity of rainbow orders equals the indicator that the three singleton changes cross the remaining score at distinct slots.
-/

namespace EfFlag
open EfBox EfLower Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def quad (x y z p : Col) := x ≠ y ∧ x ≠ z ∧ x ≠ p ∧ y ≠ z ∧ y ≠ p ∧ z ≠ p
def best (f : Col → ℝ) (w : Col) := ∀ s, s ≠ w → f s < f w
def changeAt (f g : Col → ℝ) (x : Col) := ∀ s, s ≠ x → g s = f s

lemma four : ∀ x y z p s : Col, quad x y z p → s = x ∨ s = y ∨ s = z ∨ s = p := by
  unfold quad
  decide +kernel

lemma rotate : ∀ x y z p : Col, quad x y z p → quad y z p x ∧ quad z p x y ∧ quad p x y z := by
  unfold quad
  decide +kernel

lemma unique_pivot {x y z p q : Col} (hp : quad x y z p) (hq : quad x y z q) : q = p := by
  have h := four _ _ _ _ q hp
  unfold quad at hq
  grind

lemma quad_full : ∀ x y z p : Col, full x y z p = 1 ↔ quad x y z p := by
  unfold quad
  decide +kernel

lemma last {f : Col → ℝ} {s x y z p : Col} (h : best f s) (q : quad x y z p) :
    s = p ↔ f x < f p ∧ f y < f p ∧ f z < f p := by
  constructor
  · rintro rfl
    exact ⟨h _ q.2.2.1,h _ q.2.2.2.2.1,h _ q.2.2.2.2.2⟩
  rintro ⟨hx,hy,hz⟩
  by_contra ne
  have t := h p (Ne.symm ne)
  rcases four _ _ _ _ s q with e|e|e|e
  · rw [e] at t
    exact hx.not_ge t.le
  · rw [e] at t
    exact hy.not_ge t.le
  · rw [e] at t
    exact hz.not_ge t.le
  exact ne e

lemma switch {f g : Col → ℝ} {a b x : Col} (hf : best f a) (hg : best g b)
    (h : changeAt f g x) (ne : a ≠ b) : x = a ∨ x = b := by
  by_contra! no
  have t := hg a ne
  rw [h a no.1.symm,h b no.2.symm] at t
  exact (hf b ne.symm).not_ge t.le

def pattern (x y z p a b c d : Col) : Prop :=
  (a = p ∧ b = x ∧ c = y ∧ d = z) ∨
  (a = x ∧ b = p ∧ c = y ∧ d = z) ∨
  (a = x ∧ b = y ∧ c = p ∧ d = z) ∨
  (a = x ∧ b = y ∧ c = z ∧ d = p)

/-- A rise immediately followed by a fall changes the same slot twice,
so the first and third winners cannot be distinct. -/
lemma layout {A B C D : Col → ℝ} {a b c d x y z : Col}
    (ha : best A a) (hb : best B b) (hc : best C c) (hd : best D d)
    (u : changeAt A B x) (v : changeAt B C y) (w : changeAt C D z)
    (good : full a b c d = 1) : ∃ p, quad x y z p ∧ pattern x y z p a b c d := by
  have q := (quad_full _ _ _ _).mp good
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := q
  have nxy : x = b → y ≠ b := by
    intro ex ey
    rw [ex] at u
    rw [ey] at v
    have t : changeAt A C b := fun s h => (v s h).trans (u s h)
    exact (switch ha hc t ac).elim (Ne.symm ab) bc
  have nyz : y = c → z ≠ c := by
    intro ex ey
    rw [ex] at v
    rw [ey] at w
    have t : changeAt B D c := fun s h => (w s h).trans (v s h)
    exact (switch hb hd t bd).elim (Ne.symm bc) cd
  have sx := switch ha hb u ab
  have sy := switch hb hc v bc
  have sz := switch hc hd w cd
  rcases sx with ex|ex
  · rcases sy with ey|ey
    · rcases sz with ez|ez
      · exact ⟨d,by unfold quad; grind,by unfold pattern; grind⟩
      exact ⟨c,by unfold quad; grind,by unfold pattern; grind⟩
    exact ⟨b,by unfold quad; grind,by unfold pattern; grind⟩
  exact ⟨a,by unfold quad; grind,by unfold pattern; grind⟩

/-- Falling slots have negative keys in decreasing initial score order.
Rising slots have positive keys in increasing final score order. -/
noncomputable def key (p x X : ℝ) : ℝ := if p < x then p - x else X - p
def straddle (p x X : ℝ) := (x < p ∧ p < X) ∨ (X < p ∧ p < x)

lemma numerical (p x y z X Y Z : ℝ) :
    ((x < p ∧ y < p ∧ z < p) ∧ (y < X ∧ z < X ∧ p < X) ∧
      (z < Y ∧ p < Y ∧ X < Y) ∧ (p < Z ∧ X < Z ∧ Y < Z)) ∨
    ((y < x ∧ z < x ∧ p < x) ∧ (X < p ∧ y < p ∧ z < p) ∧
      (z < Y ∧ p < Y ∧ X < Y) ∧ (p < Z ∧ X < Z ∧ Y < Z)) ∨
    ((y < x ∧ z < x ∧ p < x) ∧ (z < y ∧ p < y ∧ X < y) ∧
      (X < p ∧ Y < p ∧ z < p) ∧ (p < Z ∧ X < Z ∧ Y < Z)) ∨
    ((y < x ∧ z < x ∧ p < x) ∧ (z < y ∧ p < y ∧ X < y) ∧
      (p < z ∧ X < z ∧ Y < z) ∧ (X < p ∧ Y < p ∧ Z < p)) ↔
    straddle p x X ∧ straddle p y Y ∧ straddle p z Z ∧
      key p x X < key p y Y ∧ key p y Y < key p z Z := by
  unfold straddle key
  split_ifs <;> grind

lemma path {A B C D : Col → ℝ} {a b c d x y z p : Col}
    (ha : best A a) (hb : best B b) (hc : best C c) (hd : best D d)
    (u : changeAt A B x) (v : changeAt B C y) (w : changeAt C D z)
    (q : quad x y z p) :
    full a b c d = 1 ↔
    straddle (A p) (A x) (D x) ∧ straddle (A p) (A y) (D y) ∧
    straddle (A p) (A z) (D z) ∧
    key (A p) (A x) (D x) < key (A p) (A y) (D y) ∧
    key (A p) (A y) (D y) < key (A p) (A z) (D z) := by
  obtain ⟨qx,qy,qz⟩ := rotate _ _ _ _ q
  have eq : full a b c d = 1 ↔ pattern x y z p a b c d := by
    constructor
    · intro good
      obtain ⟨t,qt,h⟩ := layout ha hb hc hd u v w good
      rwa [unique_pivot q qt] at h
    rw [quad_full]
    unfold pattern
    unfold quad at q ⊢
    grind
  have q0 := q
  obtain ⟨xy,xz,xp,yz,yp,zp⟩ := q
  have bx : B x = D x := ((w x xz).trans (v x xy)).symm
  have cx : C x = D x := (w x xz).symm
  have cy : C y = D y := (w y yz).symm
  rw [eq,pattern,last ha qx,last ha q0,
      last hb qx,last hb qy,last hb q0,
      last hc qy,last hc qz,last hc q0,
      last hd qz,last hd q0]
  simp only [w p zp.symm,v p yp.symm,u p xp.symm,v z yz.symm,
    u y xy.symm,u z xz.symm,bx,cx,cy]
  exact numerical _ _ _ _ _ _ _

abbrev Scores := Finset Item → Col → ℝ
abbrev Winners := Finset Item → Col
def hitOrder (W : Winners) (i j k : Item) : Bit :=
  full (W ∅) (W {i}) (W {j,i}) (W {k,j,i})

def config (d : Item → Col) (b : Col → ℝ) (u : Item → Col → ℝ)
    (p : Col) (i j k : Item) :=
  d i ≠ d j ∧ d i ≠ d k ∧ d j ≠ d k ∧
  across b u i (d i) p ∧ across b u j (d j) p ∧ across b u k (d k) p

noncomputable def rank (d : Item → Col) (b : Col → ℝ) (u : Item → Col → ℝ)
    (p : Col) (i : Item) := key (b p) (b (d i)) (u i (d i))

lemma pivot {d : Item → Col} {b : Col → ℝ} {u : Item → Col → ℝ}
    {p : Col} {i j k : Item} (h : config d b u p i j k) : quad (d i) (d j) (d k) p := by
  obtain ⟨xy,xz,yz,x,y,z⟩ := h
  exact ⟨xy,xz,missing x,yz,missing y,missing z⟩

lemma permute (d : Item → Col) (b : Col → ℝ) (u : Item → Col → ℝ)
    (p : Col) (i j k : Item) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    config d b u p i j k ↔ crossing b u (d 0) (d 1) (d 2) p := by
  have triples : ∀ i j k : Item, i ≠ j → i ≠ k → j ≠ k →
      (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
      (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
      (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by decide +kernel
  rcases triples i j k ij ik jk with h|h|h|h|h|h
  all_goals
    obtain ⟨rfl,rfl,rfl⟩ := h
    unfold config crossing
    grind

lemma order_iff (d : Item → Col) (b : Col → ℝ) (u : Item → Col → ℝ)
    (S : Scores) (W : Winners)
    (base : S ∅ = b) (one : ∀ i, S {i} (d i) = u i (d i))
    (fixed : ∀ T i, changeAt (S T) (S (insert i T)) (d i))
    (wins : ∀ T, best (S T) (W T)) (i j k : Item)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    hitOrder W i j k = 1 ↔
      ∃ p, crossing b u (d 0) (d 1) (d 2) p ∧
        rank d b u p i < rank d b u p j ∧ rank d b u p j < rank d b u p k := by
  have f := fixed ∅ i
  have g := fixed {i} j
  have h := fixed {j,i} k
  have claim (p : Col) (q : quad (d i) (d j) (d k) p) :
      hitOrder W i j k = 1 ↔ crossing b u (d 0) (d 1) (d 2) p ∧
        rank d b u p i < rank d b u p j ∧ rank d b u p j < rank d b u p k := by
    have e := path (wins ∅) (wins {i}) (wins {j,i}) (wins {k,j,i}) f g h q
    have eqi : S {k,j,i} (d i) = u i (d i) :=
      (h _ q.2.1).trans ((g _ q.1).trans (one i))
    have eqj : S {k,j,i} (d j) = u j (d j) := by
      rw [h _ q.2.2.2.1,Finset.pair_comm j i]
      exact (fixed {j} i _ q.1.symm).trans (one j)
    have eqk : S {k,j,i} (d k) = u k (d k) := by
      rw [Finset.insert_comm k j,Finset.pair_comm k i]
      exact (fixed {i,k} j _ q.2.2.2.1.symm).trans
        ((fixed {k} i _ q.2.1.symm).trans (one k))
    rw [base,eqi,eqj,eqk] at e
    rw [← permute d b u p i j k ij ik jk]
    constructor
    · intro good
      obtain ⟨x,y,z,l,r⟩ := e.mp good
      exact ⟨⟨q.1,q.2.1,q.2.2.2.1,x,y,z⟩,l,r⟩
    · rintro ⟨⟨_,_,_,x,y,z⟩,l,r⟩
      exact e.mpr ⟨x,y,z,l,r⟩
  constructor
  · intro good
    obtain ⟨p,q,_⟩ := layout (wins ∅) (wins {i}) (wins {j,i}) (wins {k,j,i}) f g h good
    exact ⟨p,(claim p q).mp good⟩
  rintro ⟨p,t⟩
  exact (claim p (pivot ((permute d b u p i j k ij ik jk).mpr t.1))).mpr t

lemma diffKey {p x y X Y : ℝ} (a : straddle p x X) (b : straddle p y Y)
    (xy : x ≠ y) (xy' : X ≠ Y) : key p x X ≠ key p y Y := by
  unfold straddle at a b
  unfold key
  split_ifs <;> grind

noncomputable def ordered (a b c : ℝ) : Bit := if a < b ∧ b < c then 1 else 0

lemma count (a b c : ℝ) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ordered a b c + ordered a c b + ordered b a c +
    ordered b c a + ordered c a b + ordered c b a = 1 := by
  have cases : (a < b ∧ b < c) ∨ (a < c ∧ c < b) ∨ (b < a ∧ a < c) ∨
      (b < c ∧ c < a) ∨ (c < a ∧ a < b) ∨ (c < b ∧ b < a) := by grind
  rcases cases with h|h|h|h|h|h
  all_goals
    obtain ⟨h1,h2⟩ := h
    have h3 := h1.trans h2
    simp [ordered,h1,h2,h3,h1.le.not_gt,h2.le.not_gt,h3.le.not_gt]

def six (W : Winners) : Bit :=
  hitOrder W 0 1 2 + hitOrder W 0 2 1 + hitOrder W 1 0 2 +
  hitOrder W 1 2 0 + hitOrder W 2 0 1 + hitOrder W 2 1 0

lemma bits (a : Bit) (h : a ≠ 1) : a = 0 := by
  have two : ∀ a : Bit, a = 1 ∨ a = 0 := by decide +kernel
  exact (two a).resolve_left h

end EfFlag

open EfFlag EfBox EfLower

theorem ef1_four_flag_crossing (d : Fin 3 → Col) (b : Col → ℝ) (u : Fin 3 → Col → ℝ)
    (S : Scores) (W : Winners)
    (base : S ∅ = b) (one : ∀ i, S {i} (d i) = u i (d i))
    (fixed : ∀ T i, changeAt (S T) (S (insert i T)) (d i))
    (wins : ∀ T, best (S T) (W T))
    (hb : Function.Injective b)
    (hu : ∀ i j, d i ≠ d j → u i (d i) ≠ u j (d j)) :
    six W = indicator b u (d 0) (d 1) (d 2) := by
  classical
  have e := order_iff d b u S W base one fixed wins
  unfold indicator
  split
  · rename_i yes
    obtain ⟨p,hp⟩ := yes
    let r := EfFlag.rank d b u p
    have eq (i j k : Fin 3) (a : i ≠ j) (b' : i ≠ k) (c : j ≠ k) :
        hitOrder W i j k = ordered (r i) (r j) (r k) := by
      unfold ordered
      split
      · rename_i h
        exact (e i j k a b' c).mpr ⟨p,hp,h⟩
      rename_i h
      apply bits
      intro h1
      obtain ⟨p',t,k1,k2⟩ := (e i j k a b' c).mp h1
      have pe := unique_pivot (pivot ((permute d b u p i j k a b' c).mpr hp))
        (pivot ((permute d b u p' i j k a b' c).mpr t))
      subst p'
      exact h ⟨k1,k2⟩
    have neq (i j : Fin 3) (a : d i ≠ d j)
        (x : across b u i (d i) p) (y : across b u j (d j) p) : r i ≠ r j :=
      diffKey (p := b p) (x := b (d i)) (y := b (d j)) (X := u i (d i)) (Y := u j (d j))
        x y (hb.ne a) (hu i j a)
    obtain ⟨ab,ac,bc,x,y,z⟩ := hp
    rw [six,eq 0 1 2 (by decide) (by decide) (by decide),
      eq 0 2 1 (by decide) (by decide) (by decide),
      eq 1 0 2 (by decide) (by decide) (by decide),
      eq 1 2 0 (by decide) (by decide) (by decide),
      eq 2 0 1 (by decide) (by decide) (by decide),
      eq 2 1 0 (by decide) (by decide) (by decide)]
    exact EfFlag.count _ _ _ (neq 0 1 ab x y) (neq 0 2 ac x z) (neq 1 2 bc y z)
  rename_i no
  have eq (i j k : Fin 3) (a : i ≠ j) (b' : i ≠ k) (c : j ≠ k) :
      hitOrder W i j k = 0 := by
    apply bits
    intro h1
    obtain ⟨p,hp,_⟩ := (e i j k a b' c).mp h1
    exact no ⟨p,hp⟩
  rw [six,eq 0 1 2 (by decide) (by decide) (by decide),
    eq 0 2 1 (by decide) (by decide) (by decide),
    eq 1 0 2 (by decide) (by decide) (by decide),
    eq 1 2 0 (by decide) (by decide) (by decide),
    eq 2 0 1 (by decide) (by decide) (by decide),
    eq 2 1 0 (by decide) (by decide) (by decide)]
  simp
