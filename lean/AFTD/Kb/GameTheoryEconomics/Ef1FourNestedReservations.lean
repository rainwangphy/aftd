import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity

/-!
# ef1_four_nested_reservations

Topic: fair_division   Node: b2a7e9cbb80e

Provenance: original. Related work: Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. A common partial assignment with nested completions. The reservation may affect the completion, in contrast with ef1_common_cut_secretive.

For three arbitrary real valuations on subsets of m items there is a partial assignment R to four labeled slots with at most three pending items. For every reserved slot r one can successively extend R to Q, then P, then F, leaving at most two, at most one, and no items pending respectively. There are distinct slots a,b,c different from r such that a is favorite for observer zero on F, b is favorite for observer one on P, and c is favorite for observer two on Q. Each favorite is compared against all four slots on its board.
-/

namespace EfBox

set_option maxHeartbeats 1800000

/-- One coordinate of a chain of cells. Start at an endpoint and at
each step either stay put or pass to the interval containing it. -/
def Turn (i : ℕ) (a b c : Tick) : Prop :=
  (a = pt i ∨ a = pt (i+1)) ∧ (b = a ∨ b = bar i) ∧ (c = b ∨ c = bar i)

lemma turn_low (i : ℕ) : Turn i (pt i) (pt i) (pt i) :=
  ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩

lemma turn_high (i : ℕ) : Turn i (pt (i+1)) (pt (i+1)) (pt (i+1)) :=
  ⟨Or.inr rfl, Or.inl rfl, Or.inl rfl⟩

lemma turn_low_edge (i : ℕ) : Turn i (pt i) (bar i) (bar i) :=
  ⟨Or.inl rfl, Or.inr rfl, Or.inl rfl⟩

lemma turn_high_edge (i : ℕ) : Turn i (pt (i+1)) (bar i) (bar i) :=
  ⟨Or.inr rfl, Or.inr rfl, Or.inl rfl⟩

lemma turn_low_face (i : ℕ) : Turn i (pt i) (pt i) (bar i) :=
  ⟨Or.inl rfl, Or.inl rfl, Or.inr rfl⟩

lemma turn_high_face (i : ℕ) : Turn i (pt (i+1)) (pt (i+1)) (bar i) :=
  ⟨Or.inr rfl, Or.inl rfl, Or.inr rfl⟩

variable {α : Type}

lemma square_zero (T : Triple α) (f : Tick → Tick → α) (i j : ℕ)
    (h : ∀ {a b c x y z : Tick}, Turn i a b c → Turn j x y z →
      T (f a x) (f b y) (f c z) = 0) : square T f i j = 0 := by
  simp only [square, panel, edge,
    h (turn_low_face i) (turn_low_edge j), h (turn_low_face i) (turn_high_edge j),
    h (turn_high_face i) (turn_low_edge j), h (turn_high_face i) (turn_high_edge j),
    h (turn_low_edge i) (turn_low_face j), h (turn_high_edge i) (turn_low_face j),
    h (turn_low_edge i) (turn_high_face j), h (turn_high_edge i) (turn_high_face j),
    add_zero]

lemma shell_zero (T : Triple α) (f : Field α) (i j k : ℕ)
    (h : ∀ {a b c x y z r s t : Tick},
      Turn i a b c → Turn j x y z → Turn k r s t →
      T (f a x r) (f b y s) (f c z t) = 0) :
    shell T f i j k = 0 := by
  have u0 : wallU T f i j k = 0 :=
    square_zero T (f (pt i)) j k (fun e d => h (turn_low i) e d)
  have u1 : wallU T f (i+1) j k = 0 :=
    square_zero T (f (pt (i+1))) j k (fun e d => h (turn_high i) e d)
  have v0 : wallV T f i j k = 0 :=
    square_zero T (fun x z => f x (pt j) z) i k (fun e d => h e (turn_low j) d)
  have v1 : wallV T f i (j+1) k = 0 :=
    square_zero T (fun x z => f x (pt (j+1)) z) i k (fun e d => h e (turn_high j) d)
  have w0 : wallW T f i j k = 0 :=
    square_zero T (fun x y => f x y (pt k)) i j (fun e d => h e d (turn_low k))
  have w1 : wallW T f i j (k+1) = 0 :=
    square_zero T (fun x y => f x y (pt (k+1))) i j (fun e d => h e d (turn_high k))
  simp only [shell, du, dv, dw, u0, u1, v0, v1, w0, w1, add_zero]

lemma cone_faces (p a b c : Col) : full a b c p =
    cobound (fun x y => hit x y p) a b c + hit a b c := by
  rw [full_faces]
  unfold cobound
  abel

/-- A common cone color suffices when no chain together with that color
contains all four colors. The chain may stay put at either step. -/
lemma degree_zero_of_cone (f : Paint) (i j k : ℕ) (p : Col)
    (h : ∀ {a b c x y z r s t : Tick},
      Turn i a b c → Turn j x y z → Turn k r s t →
      full (f a x r) (f b y s) (f c z t) p = 0) :
    degree f i j k = 0 := by
  let T : Triple Col := fun a b c => full a b c p
  have z := shell_zero T f i j k h
  have e : T = (fun a b c => cobound (fun x y => hit x y p) a b c + hit a b c) := by
    funext a b c
    exact cone_faces p a b c
  rw [e, shell_add, shell_cobound, zero_add] at z
  exact z

end EfBox

namespace EfWalk
open EfBox Finset

set_option maxHeartbeats 1500000

abbrev Board (m : ℕ) := Fin m → Option (Fin 4)
variable {m : ℕ}

def Active (p : Board m) : Prop :=
  ∃ (g h : Fin m) (a b : Fin 4), p g = some a ∧ p h = some b ∧ a.val < 2 ∧ 2 ≤ b.val

/-- Before the outer cut, the odd indices go left. At or after it the
even indices go left. Only the index at the cut changes rows. -/
abbrev LeftRow (i n : ℕ) : Prop :=
  (n < i ∧ n % 2 = 1) ∨ (¬ n < i ∧ n % 2 = 0)

abbrev Hole (x : Tick) (n : ℕ) : Prop := x.2 = true ∧ x.1 = n

def place (x : Tick) (n : ℕ) (a b : Col) : Option Col :=
  if Hole x n then none else some (if n < x.1 then a else b)

def board (m : ℕ) (u v w : Tick) : Board m := fun g =>
  if Hole u g.val then none
  else if LeftRow u.1 g.val then place v g.val 0 1 else place w g.val 2 3

def paint (L : Board m → Col) : Paint := fun u v w => L (board m u v w)

def rename (σ : Col → Col) (p : Board m) : Board m := fun g => (p g).map σ

/-- Already among the first seven items, each row has two indices
different from the outer cut. At most one can be at its own inner cut. -/
lemma reserves (hm : 7 ≤ m) (i : ℕ) :
    (∃ a b : ℕ, a < m ∧ b < m ∧ a ≠ i ∧ b ≠ i ∧ a ≠ b ∧ LeftRow i a ∧ LeftRow i b) ∧
    (∃ a b : ℕ, a < m ∧ b < m ∧ a ≠ i ∧ b ≠ i ∧ a ≠ b ∧ ¬ LeftRow i a ∧ ¬ LeftRow i b) := by
  by_cases h : i ≤ 2
  · exact ⟨⟨4, 6, by unfold LeftRow; omega⟩, ⟨3, 5, by unfold LeftRow; omega⟩⟩
  by_cases k : i = 3
  · exact ⟨⟨1, 4, by unfold LeftRow; omega⟩, ⟨0, 5, by unfold LeftRow; omega⟩⟩
  exact ⟨⟨1, 3, by unfold LeftRow; omega⟩, ⟨0, 2, by unfold LeftRow; omega⟩⟩

lemma avoid {i : ℕ} {P : ℕ → Prop} (x : ℕ)
    (h : ∃ a b : ℕ, a < m ∧ b < m ∧ a ≠ i ∧ b ≠ i ∧ a ≠ b ∧ P a ∧ P b) :
    ∃ g : Fin m, g.val ≠ i ∧ g.val ≠ x ∧ P g.val := by
  obtain ⟨a,b,ha,hb,ai,bi,ab,pa,pb⟩ := h
  by_cases e : a = x
  · exact ⟨⟨b,hb⟩,bi,fun f => ab (e.trans f.symm),pb⟩
  exact ⟨⟨a,ha⟩,ai,e,pa⟩

lemma board_active (hm : 7 ≤ m) (u v w : Tick) : Active (board m u v w) := by
  obtain ⟨l,r⟩ := reserves hm u.1
  obtain ⟨g,gu,gv,gl⟩ := avoid (P := LeftRow u.1) v.1 l
  obtain ⟨h,hu,hw,hr⟩ := avoid (P := fun n => ¬LeftRow u.1 n) w.1 r
  have ng : ¬Hole u g.val := fun e => gu e.2.symm
  have nv : ¬Hole v g.val := fun e => gv e.2.symm
  have nh : ¬Hole u h.val := fun e => hu e.2.symm
  have nw : ¬Hole w h.val := fun e => hw e.2.symm
  refine ⟨g,h,(if g.val < v.1 then 0 else 1),(if h.val < w.1 then 2 else 3),?_,?_,?_,?_⟩
  · simp only [board, if_neg ng, if_pos gl, place, if_neg nv]
  · simp only [board, if_neg nh, if_neg hr, place, if_neg nw]
  · split <;> decide
  · split <;> decide

lemma pt_clear (i n : ℕ) : ¬ Hole (pt i) n := by simp [Hole, pt]

lemma place_point (i n : ℕ) (a b : Col) :
    place (pt i) n a b = some (if n < i then a else b) := by
  rw [place, if_neg (pt_clear i n)] <;> rfl

lemma place_map (σ : Col → Col) (x : Tick) (n : ℕ) (a b : Col) :
    (place x n a b).map σ = place x n (σ a) (σ b) := by
  unfold place
  split_ifs <;> rfl

lemma board_outer (m : ℕ) (v w : Tick) :
    board m (pt m) v w = rename outer (board m (pt 0) w v) := by
  funext g
  have bound := g.isLt
  have rev : LeftRow m g.val ↔ ¬ LeftRow 0 g.val := by unfold LeftRow; omega
  simp only [board, rename, pt_clear, if_false]
  change (if LeftRow m g.val then place v g.val 0 1 else place w g.val 2 3) =
    (if LeftRow 0 g.val then place w g.val 0 1 else place v g.val 2 3).map outer
  by_cases e : LeftRow 0 g.val
  · have no := mt rev.mp (not_not.mpr e)
    rw [if_neg no, if_pos e, place_map] <;> rfl
  rw [if_pos (rev.mpr e), if_neg e, place_map] <;> rfl

lemma board_first (m : ℕ) (u w : Tick) :
    board m u (pt m) w = rename first (board m u (pt 0) w) := by
  funext g
  unfold rename board
  by_cases h : Hole u g.val
  · simp only [if_pos h] <;> rfl
  simp only [if_neg h]
  by_cases e : LeftRow u.1 g.val
  · simp only [if_pos e, place_map, place_point, if_pos g.isLt,
      if_neg (Nat.not_lt_zero g.val)] <;> rfl
  simp only [if_neg e, place_map] <;> rfl

lemma board_second (m : ℕ) (u v : Tick) :
    board m u v (pt m) = rename second (board m u v (pt 0)) := by
  funext g
  unfold rename board
  by_cases h : Hole u g.val
  · simp only [if_pos h] <;> rfl
  simp only [if_neg h]
  by_cases e : LeftRow u.1 g.val
  · simp only [if_pos e, place_map] <;> rfl
  simp only [if_neg e, place_map, place_point, if_pos g.isLt,
    if_neg (Nat.not_lt_zero g.val)] <;> rfl

lemma paint_boundary (hm : 7 ≤ m) (L : Board m → Col)
    (ho : ∀ p, Active p → L (rename outer p) = outer (L p))
    (hf : ∀ p, Active p → L (rename first p) = first (L p))
    (hs : ∀ p, Active p → L (rename second p) = second (L p)) :
    Boundary m (paint L) := by
  constructor
  · intro v w
    unfold paint
    rw [board_outer]
    exact ho _ (board_active hm _ _ _)
  · intro u w
    unfold paint
    rw [board_first]
    exact hf _ (board_active hm _ _ _)
  · intro u v
    unfold paint
    rw [board_second]
    exact hs _ (board_active hm _ _ _)

/-- p extends q when it retains each assignment already present in q. -/
def Extends (p q : Board m) : Prop :=
  ∀ (g : Fin m) (s : Col), q g = some s → p g = some s

lemma Extends.trans {p q r : Board m} (hp : Extends p q) (hq : Extends q r) :
    Extends p r := fun g s e => hp g s (hq g s e)

def Complete (p : Board m) : Prop := ∀ g, ∃ s, p g = some s

def pending (p : Board m) : Finset (Fin m) := univ.filter fun g => p g = none

lemma mem_pending {p : Board m} {g : Fin m} : g ∈ pending p ↔ p g = none := by
  simp [pending]

/-- x is a face of y, possibly y itself. -/
def Face (x y : Tick) : Prop :=
  x = y ∨ ∃ i, y = bar i ∧ (x = pt i ∨ x = pt (i+1))

lemma turn_faces {i : ℕ} {a b c : Tick} (h : Turn i a b c) :
    Face a b ∧ Face b c ∧ Face c (bar i) := by
  have ha : Face a (bar i) := Or.inr ⟨i,rfl,h.1⟩
  have hb : Face b (bar i) := by
    rcases h.2.1 with e|e
    · rw [e]
      exact ha
    exact Or.inl e
  refine ⟨?_,?_,?_⟩
  · rcases h.2.1 with e|e
    · exact Or.inl e.symm
    rw [e]
    exact ha
  · rcases h.2.2 with e|e
    · exact Or.inl e.symm
    rw [e]
    exact hb
  rcases h.2.2 with e|e
  · rw [e]
    exact hb
  exact Or.inl e

lemma Face.keep {x y : Tick} {n : ℕ} (h : Face x y) (e : ¬ Hole y n) :
    ¬ Hole x n ∧ (n < x.1 ↔ n < y.1) := by
  rcases h with h|⟨i,rfl,h⟩
  · rw [h]
    exact ⟨e,Iff.rfl⟩
  have ne : i ≠ n := fun eq => e ⟨rfl,eq⟩
  rcases h with rfl|rfl
  · exact ⟨pt_clear i n,Iff.rfl⟩
  refine ⟨pt_clear _ _,?_⟩
  change n < i+1 ↔ n < i
  omega

lemma Face.place {x y : Tick} {n : ℕ} {a b s : Col}
    (h : Face x y) (e : EfWalk.place y n a b = some s) :
    EfWalk.place x n a b = some s := by
  have ny : ¬ Hole y n := by
    intro d
    rw [EfWalk.place, if_pos d] at e
    cases e
  obtain ⟨nx,cmp⟩ := h.keep ny
  simpa only [EfWalk.place, if_neg nx, if_neg ny, cmp] using e

lemma board_extends {u v w u' v' w' : Tick}
    (hu : Face u u') (hv : Face v v') (hw : Face w w') :
    Extends (board m u v w) (board m u' v' w') := by
  intro g s e
  have nu : ¬ Hole u' g.val := by
    intro d
    rw [board, if_pos d] at e
    cases e
  obtain ⟨nx,cmp⟩ := hu.keep nu
  have eq : LeftRow u.1 g.val ↔ LeftRow u'.1 g.val := by simp only [LeftRow, cmp]
  rw [board, if_neg nx]
  rw [board, if_neg nu] at e
  by_cases y : LeftRow u'.1 g.val
  · rw [if_pos (eq.mpr y)]
    rw [if_pos y] at e
    exact hv.place e
  rw [if_neg (mt eq.mp y)]
  rw [if_neg y] at e
  exact hw.place e

lemma complete_pt (m i j k : ℕ) : Complete (board m (pt i) (pt j) (pt k)) := by
  intro g
  rw [board, if_neg (pt_clear i _)]
  split
  · exact ⟨_, place_point _ _ _ _⟩
  exact ⟨_, place_point _ _ _ _⟩

lemma pending_index {u v w : Tick} {g : Fin m} (h : board m u v w g = none) :
    g.val = u.1 ∨ g.val = v.1 ∨ g.val = w.1 := by
  by_contra! ne
  have nu : ¬Hole u g.val := fun e => ne.1 e.2.symm
  have nv : ¬Hole v g.val := fun e => ne.2.1 e.2.symm
  have nw : ¬Hole w g.val := fun e => ne.2.2 e.2.symm
  simp only [board, if_neg nu, place, if_neg nv, if_neg nw] at h
  split at h <;> cases h

lemma pending_bound (m : ℕ) (u v w : Tick) : (pending (board m u v w)).card ≤ 3 := by
  have sub : (pending (board m u v w)).image Fin.val ⊆ ({u.1,v.1,w.1} : Finset ℕ) := by
    intro n hn
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hn
    simpa only [mem_insert, mem_singleton] using pending_index (mem_pending.mp hg)
  have e := card_le_card sub
  rw [card_image_of_injective _ Fin.val_injective] at e
  exact e.trans card_le_three

lemma chain (m : ℕ) {i j k : ℕ} {a b c x y z r s t : Tick}
    (ha : Turn i a b c) (hx : Turn j x y z) (hr : Turn k r s t) :
    Complete (board m a x r) ∧
    Extends (board m a x r) (board m b y s) ∧
    Extends (board m b y s) (board m c z t) ∧
    Extends (board m c z t) (board m (bar i) (bar j) (bar k)) ∧
    (pending (board m (bar i) (bar j) (bar k))).card ≤ 3 ∧
    (∀ g : Fin m, board m (bar i) (bar j) (bar k) g = none →
      g.val = i ∨ g.val = j ∨ g.val = k) := by
  obtain ⟨a₁,a₂,a₃⟩ := turn_faces ha
  obtain ⟨x₁,x₂,x₃⟩ := turn_faces hx
  obtain ⟨r₁,r₂,r₃⟩ := turn_faces hr
  refine ⟨?_,board_extends a₁ x₁ r₁,board_extends a₂ x₂ r₂,board_extends a₃ x₃ r₃,
    pending_bound _ _ _ _,fun _ e => pending_index e⟩
  rcases ha.1 with e|e <;> rcases hx.1 with d|d <;> rcases hr.1 with f|f <;>
    rw [e,d,f] <;> exact complete_pt _ _ _ _

lemma Extends.subset {p q : Board m} (h : Extends p q) : pending p ⊆ pending q := by
  intro g hg
  rw [mem_pending] at hg ⊢
  cases e : q g with
  | none => rfl
  | some s =>
    have bad := hg.symm.trans (h g s e)
    cases bad

lemma Extends.fewer {p q : Board m} (h : Extends p q) (ne : p ≠ q) :
    (pending p).card < (pending q).card := by
  apply card_lt_card
  refine ⟨h.subset,fun e => ne ?_⟩
  funext g
  cases z : q g with
  | none => exact mem_pending.mp (e (mem_pending.mpr z))
  | some s => exact h g s z

/-- A nonzero cube has an actual chain of strict extensions with
exactly one new assignment at each step and all four colors present. -/
lemma degree_witness (L : Board m → Col) (i j k : ℕ)
    (hd : degree (paint L) i j k ≠ 0) :
    let R := board m (bar i) (bar j) (bar k)
    ∃ F P Q : Board m, Complete F ∧ Extends F P ∧ Extends P Q ∧ Extends Q R ∧
      (pending P).card = 1 ∧ (pending Q).card = 2 ∧ (pending R).card = 3 ∧
      full (L F) (L P) (L Q) (L R) ≠ 0 := by
  let R := board m (bar i) (bar j) (bar k)
  by_contra no
  apply hd
  apply degree_zero_of_cone (paint L) i j k (L R)
  intro a b c x y z r s t ha hx hr
  obtain ⟨hc,fp,pq,qr,cap,_⟩ := chain m ha hx hr
  let F := board m a x r
  let P := board m b y s
  let Q := board m c z t
  change full (L F) (L P) (L Q) (L R) = 0
  by_contra col
  have one := fp.fewer (show F ≠ P from fun e => col (by simp [full, e]))
  have two := pq.fewer (show P ≠ Q from fun e => col (by simp [full, e]))
  have three := qr.fewer (show Q ≠ R from fun e => col (by simp [full, e]))
  change (pending F).card < (pending P).card at one
  change (pending P).card < (pending Q).card at two
  change (pending Q).card < (pending R).card at three
  change (pending R).card ≤ 3 at cap
  apply no
  have en : (pending R).card = 3 := by omega
  exact ⟨F,P,Q,hc,fp,pq,qr,by omega,by omega,en,col⟩

end EfWalk

namespace EfWalk
open EfBox Finset

variable {m : ℕ}
set_option maxHeartbeats 1200000

/-- Ordered pairs of opposite slots give unambiguous names even when
some slots are empty. Every row of an active board contains an item. -/
def mate : Col → Col := ![1,0,3,2]

def bag (p : Board m) (a : Col) : Finset (Fin m) :=
  univ.filter (fun g => p g = some a)

lemma mem_bag {p : Board m} {a : Col} {g : Fin m} :
    g ∈ bag p a ↔ p g = some a := by simp [bag]

noncomputable def key (p : Board m) (a : Col) :=
  Fintype.equivFin (Finset (Fin m) × Finset (Fin m)) (bag p a,bag p (mate a))

lemma same_slot {p : Board m} {a b : Col} (h : bag p a = bag p b)
    (g : Fin m) (e : p g = some a) : a = b := by
  have eq := mem_bag.mp (h ▸ mem_bag.mpr e : g ∈ bag p b)
  exact Option.some.inj (e.symm.trans eq)

lemma pair_full (p : Board m) (hp : Active p) (a : Col) :
    ∃ g, p g = some a ∨ p g = some (mate a) := by
  obtain ⟨g,h,x,y,ex,ey,lx,ry⟩ := hp
  have cover : ∀ i j k : Col, i.val < 2 → 2 ≤ j.val →
      (i = k ∨ i = mate k) ∨ (j = k ∨ j = mate k) := by decide +kernel
  rcases cover x y a lx ry with (e|e)|(e|e)
  · exact ⟨g,.inl (e ▸ ex)⟩
  · exact ⟨g,.inr (e ▸ ex)⟩
  · exact ⟨h,.inl (e ▸ ey)⟩
  exact ⟨h,.inr (e ▸ ey)⟩

lemma key_inj {p : Board m} (hp : Active p) : Function.Injective (key p) := by
  intro a b h
  have eq := (Fintype.equivFin (Finset (Fin m) × Finset (Fin m))).injective h
  obtain ⟨g,hg⟩ := pair_full p hp a
  rcases hg with e|e
  · exact same_slot (congrArg Prod.fst eq) g e
  have hm : Function.Injective mate :=
    (show ∀ x y, mate x = mate y → x = y by decide +kernel)
  exact hm (same_slot (congrArg Prod.snd eq) g e)

abbrev Values (m : ℕ) := Fin 3 → Finset (Fin m) → ℝ

/-- Observer zero labels the complete boards, one labels boards missing
one item, and two labels the two-item gaps. -/
def stage (p : Board m) : Fin 3 :=
  if (pending p).card = 0 then 0 else if (pending p).card = 1 then 1 else 2

def Top (v : Values m) (p : Board m) (a : Col) : Prop :=
  (∀ b, v (stage p) (bag p b) ≤ v (stage p) (bag p a)) ∧
  (∀ b, v (stage p) (bag p a) ≤ v (stage p) (bag p b) → key p b ≤ key p a)

lemma top_exists (v : Values m) (p : Board m) : ∃ a, Top v p a := by
  classical
  let score (a : Col) := v (stage p) (bag p a)
  obtain ⟨x,_,hx⟩ := exists_max_image univ score univ_nonempty
  let T := univ.filter (fun b => score x ≤ score b)
  have hn : T.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  obtain ⟨a,ha,best⟩ := exists_max_image T (key p) hn
  have e : score x ≤ score a := (mem_filter.mp ha).2
  exact ⟨a,fun b => (hx b (mem_univ _)).trans e,
    fun b h => best b (mem_filter.mpr ⟨mem_univ _,e.trans h⟩)⟩

lemma top_symmetry (v : Values m) (L : Board m → Col) (ok : ∀ p, Top v p (L p))
    (σ : Col → Col) (inj : Function.Injective σ) (perm : ∀ x, σ (mate x) = mate (σ x))
    (p : Board m) (hp : Active p) : L (rename σ p) = σ (L p) := by
  have push (x : Col) : bag (rename σ p) (σ x) = bag p x := by
    ext g
    rw [mem_bag,mem_bag]
    unfold rename
    cases e : p g <;> simp [inj.eq_iff]
  have key_push (x : Col) : key (rename σ p) (σ x) = key p x := by
    unfold key
    rw [push,← perm,push]
  have step : stage (rename σ p) = stage p := by
    have e : pending (rename σ p) = pending p := by
      ext g
      rw [mem_pending,mem_pending]
      unfold rename
      cases p g <;> simp
    simp only [stage,e]
  obtain ⟨b,hb⟩ := (Finite.surjective_of_injective inj) (L (rename σ p))
  have hb' := ok (rename σ p)
  rw [← hb] at hb'
  have h1 := hb'.1 (σ (L p))
  rw [step,push,push] at h1
  have h2 := hb'.2 (σ (L p))
  rw [step,push,push,key_push,key_push] at h2
  have eq : b = L p := key_inj hp (le_antisymm ((ok p).2 b h1) (h2 ((ok p).1 b)))
  exact hb.symm.trans (congrArg σ eq)

lemma chosen (m : ℕ) (hm : 7 ≤ m) (v : Values m) :
    ∃ L : Board m → Col, (∀ p, Top v p (L p)) ∧ Boundary m (paint L) := by
  choose L ok using top_exists v
  refine ⟨L,ok,paint_boundary hm L ?_ ?_ ?_⟩
  · exact top_symmetry v L ok outer flip_outer (by decide +kernel)
  · exact top_symmetry v L ok first flip_first (by decide +kernel)
  exact top_symmetry v L ok second flip_second (by decide +kernel)

lemma pending_hole {u v w : Tick} {g : Fin m} (hg : g ∈ pending (board m u v w)) :
    Hole u g.val ∨ Hole v g.val ∨ Hole w g.val := by
  by_contra! no
  have h := mem_pending.mp hg
  simp only [board, if_neg no.1, place, if_neg no.2.1, if_neg no.2.2] at h
  split at h <;> cases h

lemma pending_two (p : Board m) (a b : ℕ) (h : ∀ g ∈ pending p, g.val = a ∨ g.val = b) :
    (pending p).card ≤ 2 := by
  have e : (pending p).image Fin.val ⊆ ({a,b} : Finset ℕ) := by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
    simpa only [mem_insert,mem_singleton] using h g hg
  have hc := card_le_card e
  rw [card_image_of_injective _ Fin.val_injective] at hc
  exact hc.trans card_le_two

def reserve (L : Board m → Col) (r : Col) (p : Board m) :=
  if (pending p).card = 3 then r else L p

/-- Changing the interior colors leaves every boundary flag unchanged. -/
lemma same_degree (L : Board m → Col) (r : Col) (i j k : ℕ) :
    degree (paint (reserve L r)) i j k = degree (paint L) i j k := by
  have a (n : ℕ) (v w : Tick) :
      paint (reserve L r) (pt n) v w = paint L (pt n) v w := by
    have h : (pending (board m (pt n) v w)).card ≤ 2 := by
      apply pending_two _ v.1 w.1
      intro g hg
      rcases pending_hole hg with e|e|e
      · exact (pt_clear n _ e).elim
      · exact .inl e.2.symm
      exact .inr e.2.symm
    exact if_neg (by omega : (pending (board m (pt n) v w)).card ≠ 3)
  have b (n : ℕ) (u w : Tick) :
      paint (reserve L r) u (pt n) w = paint L u (pt n) w := by
    have h : (pending (board m u (pt n) w)).card ≤ 2 := by
      apply pending_two _ u.1 w.1
      intro g hg
      rcases pending_hole hg with e|e|e
      · exact .inl e.2.symm
      · exact (pt_clear n _ e).elim
      exact .inr e.2.symm
    exact if_neg (by omega : (pending (board m u (pt n) w)).card ≠ 3)
  have c (n : ℕ) (u v : Tick) :
      paint (reserve L r) u v (pt n) = paint L u v (pt n) := by
    have h : (pending (board m u v (pt n))).card ≤ 2 := by
      apply pending_two _ u.1 v.1
      intro g hg
      rcases pending_hole hg with e|e|e
      · exact .inl e.2.symm
      · exact .inr e.2.symm
      exact (pt_clear n _ e).elim
    exact if_neg (by omega : (pending (board m u v (pt n))).card ≠ 3)
  simp only [degree, shell, du, dv, dw, wallU, wallV, wallW, square, a, b, c]

lemma live_cube (hm : 7 ≤ m) (L : Board m → Col) (bd : Boundary m (paint L)) :
    ∃ i j k, degree (paint L) i j k ≠ 0 := by
  by_contra! no
  have h := ef1_four_box_parity (show 0 < m by omega) _ bd
  simp [volume,no] at h

lemma no_pending {F : Board m} (cf : Complete F) : (pending F).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro g hg
  obtain ⟨a,e⟩ := cf g
  have bad := (mem_pending.mp hg).symm.trans e
  cases bad

lemma bigChain (hm : 7 ≤ m) (v : Fin 3 → Finset (Fin m) → ℝ) :
    ∃ R : Board m, (pending R).card = 3 ∧ ∀ r : Col,
      ∃ F P Q : Board m, ∃ a b c : Col,
        Complete F ∧ Extends F P ∧ Extends P Q ∧ Extends Q R ∧
        (pending P).card = 1 ∧ (pending Q).card = 2 ∧ full a b c r ≠ 0 ∧
        (∀ s, v 0 (bag F s) ≤ v 0 (bag F a)) ∧
        (∀ s, v 1 (bag P s) ≤ v 1 (bag P b)) ∧
        (∀ s, v 2 (bag Q s) ≤ v 2 (bag Q c)) := by
  obtain ⟨L,ok,bd⟩ := chosen m hm v
  obtain ⟨i,j,k,hd⟩ := live_cube hm L bd
  obtain ⟨_,_,_,_,_,_,_,_,_,hr,_⟩ := degree_witness L i j k hd
  refine ⟨board m (bar i) (bar j) (bar k),hr,?_⟩
  intro r
  have hz : degree (paint (reserve L r)) i j k ≠ 0 := by rw [same_degree]; exact hd
  obtain ⟨F,P,Q,cf,fp,pq,qr,hp,hq,hr',colors⟩ := degree_witness (reserve L r) i j k hz
  have hf := no_pending cf
  refine ⟨F,P,Q,L F,L P,L Q,cf,fp,pq,qr,hp,hq,?_,?_,?_,?_⟩
  · simpa [reserve,hf,hp,hq,hr'] using colors
  · simpa [stage,hf] using (ok F).1
  · simpa [stage,hp] using (ok P).1
  simpa [stage,hq] using (ok Q).1

end EfWalk

namespace EfWalk
open EfBox Finset

variable {m : ℕ}

/-- The old items retain their indices when seven dummy items are appended. -/
def padIndex (g : Fin m) : Fin (m+7) := ⟨g.val, by omega⟩

def unpad (p : Board (m+7)) : Board m := fun g => p (padIndex g)

lemma unpad_extends {p q : Board (m+7)} (e : Extends p q) :
    Extends (unpad p) (unpad q) := fun g s h => e (padIndex g) s h

lemma unpad_pending (p : Board (m+7)) :
    (pending (unpad p)).card ≤ (pending p).card := by
  have inj : Function.Injective (@padIndex m) := by
    intro g h e
    exact Fin.ext (congrArg (fun j : Fin (m+7) => j.val) e)
  have sub : (pending (unpad p)).image padIndex ⊆ pending p := by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
    have k := mem_pending.mp hg
    exact mem_pending.mpr k
  have h := card_le_card sub
  rw [card_image_of_injective _ inj] at h
  exact h

def padValue (u : Finset (Fin m) → ℝ) (X : Finset (Fin (m+7))) : ℝ :=
  u (univ.filter fun g : Fin m => padIndex g ∈ X)

lemma pad_bag (u : Finset (Fin m) → ℝ) (p : Board (m+7)) (s : Col) :
    padValue u (bag p s) = u (bag (unpad p) s) := by
  unfold padValue
  apply congrArg u
  ext g
  rw [mem_filter,mem_bag,mem_bag]
  exact and_iff_right (mem_univ _)

end EfWalk

open EfWalk EfBox in
theorem ef1_four_nested_reservations {m : ℕ} (v : Fin 3 → Finset (Fin m) → ℝ) :
    ∃ R : Board m, (pending R).card ≤ 3 ∧ ∀ r : Col, ∃ F P Q : Board m, ∃ a b c : Col,
      Complete F ∧ Extends F P ∧ Extends P Q ∧ Extends Q R ∧
      (pending P).card ≤ 1 ∧ (pending Q).card ≤ 2 ∧ full a b c r ≠ 0 ∧
      (∀ s, v 0 (bag F s) ≤ v 0 (bag F a)) ∧
      (∀ s, v 1 (bag P s) ≤ v 1 (bag P b)) ∧
      (∀ s, v 2 (bag Q s) ≤ v 2 (bag Q c)) := by
  obtain ⟨R,hR,hr⟩ := bigChain (m := m+7) (by omega) (fun i => padValue (v i))
  refine ⟨unpad R,(unpad_pending R).trans_eq hR,?_⟩
  intro r
  obtain ⟨F,P,Q,a,b,c,hF,fp,pq,qr,hP,hQ,distinct,ha,hb,hc⟩ := hr r
  refine ⟨unpad F,unpad P,unpad Q,a,b,c,fun g => hF (padIndex g),
    unpad_extends fp,unpad_extends pq,unpad_extends qr,
    (unpad_pending P).trans_eq hP,(unpad_pending Q).trans_eq hQ,distinct,?_,?_,?_⟩
  · simpa only [pad_bag] using ha
  · simpa only [pad_bag] using hb
  simpa only [pad_bag] using hc
