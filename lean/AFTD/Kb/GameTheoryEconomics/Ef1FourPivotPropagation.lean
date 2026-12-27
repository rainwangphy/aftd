import AFTD.Prelude

/-!
# ef1_four_pivot_propagation

Topic: fair_division   Node: 7d271addf0a1

Provenance: helper lemma. OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf . AFTD campaign on four agents, parity method for three common rankings and a two-level observer. Apply a shared eight-case propagation certificate for both lower and all four upper pivots.

In the four-slot deletion model with cross-slot distinct scores and sorted bases, assume an upper crossing and a middle lower crossing. If all placements of the three movers are blocked for a binary observer and three common observers, including the marked transfer from slot 1 to 3 when the upper pivot is 0, each mover crosses both middle scores at every slot.
-/

namespace EfPivot
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

/-- A slot has code 64 times its index plus five bits.
Bits 0,1,2 are the three additions. Bit 3 is a private erasure marker
in slots 0,2,3. Bit 4 marks the item in slot 1 that may move to 3. -/
def cut (x z : ℕ) : Bool := x == z ||
  [1,2,4,8,16].any (fun t => (x &&& t) == t && x - t == z)

/-- The comparison still fails for one of the three equal observers. -/
def bad (v : ℕ → ℝ) (x y : ℕ) : Prop :=
  (∀ z, cut x z → v z < v y) ∧ (∀ z, cut y z → v x < v z)

/-- The last observer has only two levels, with h the upper level. -/
def barred (h : ℕ → Prop) (x y : ℕ) : Prop :=
  (∀ z, cut x z → ¬ h z) ∧ (∀ z, cut y z → h z)

def reject (v : ℕ → ℝ) (h : ℕ → Prop) (t i x y : ℕ) : Prop :=
  if t = i then barred h x y else bad v x y

/-- No slot for the last observer gives a solution. -/
def blocked (v : ℕ → ℝ) (h : ℕ → Prop) (a b c d : ℕ) : Prop :=
  ∀ t : ℕ, t < 4 →
    reject v h t 0 a b ∨ reject v h t 0 a c ∨ reject v h t 0 a d ∨
    reject v h t 1 b a ∨ reject v h t 1 b c ∨ reject v h t 1 b d ∨
    reject v h t 2 c a ∨ reject v h t 2 c b ∨ reject v h t 2 c d ∨
    reject v h t 3 d a ∨ reject v h t 3 d b ∨ reject v h t 3 d c

def masks (a b c d : ℕ) : Bool :=
  (a ||| b ||| c ||| d) == 7 && a+b+c+d == 7

def closed (v : ℕ → ℝ) (h : ℕ → Prop) (b d : ℕ) : Prop :=
  ∀ a i c j, masks a i c j → blocked v h (8+a) (b+i) (136+c) (d+j)

def plane (v : ℕ → ℝ) : Prop :=
  v 8 < v 80 ∧ v 80 < v 136 ∧ v 136 < v 200

/-- Erasing one marker in each nonpivot slot crosses the pivot's value. -/
def upper (v : ℕ → ℝ) (q : ℕ) : Prop :=
  (q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) ∧
  (q = 0 → v 64 < v 8 ∧ v 128 < v 8 ∧ v 192 < v 8) ∧
  (q = 1 → v 80 < v 0 ∧ v 128 < v 80 ∧ v 192 < v 80) ∧
  (q = 2 → v 136 < v 0 ∧ v 136 < v 64 ∧ v 192 < v 136) ∧
  (q = 3 → v 200 < v 0 ∧ v 200 < v 64 ∧ v 200 < v 128)

/-- Each of the three new items is added to one nonpivot slot.
Renumber them in order of their destinations. -/
def lower (v : ℕ → ℝ) (p : ℕ) : Prop :=
  (p = 1 ∨ p = 2) ∧
  (p = 1 → v 80 < v 9 ∧ v 138 < v 80 ∧ v 204 < v 80) ∧
  (p = 2 → v 136 < v 9 ∧ v 136 < v 82 ∧ v 204 < v 136)

def spread (v : ℕ → ℝ) : Prop :=
  ∀ t ∈ [1,2,4], v 136 < v (8+t) ∧ v 136 < v (80+t) ∧
    v (136+t) < v 80 ∧ v (200+t) < v 80

structure Obstruction where
  v : ℕ → ℝ
  h : ℕ → Prop
  q : ℕ
  p : ℕ
  sep : ∀ i j : ℕ, i / 64 ≠ j / 64 → v i ≠ v j
  base : plane v
  up : upper v q
  down : lower v p
  stay : closed v h 80 200
  move : q = 0 → closed v h 64 216
  missing : ¬ spread v

theorem discard {A B C D E F G H I J K L : Prop}
    (o : A ∨ B ∨ C ∨ D ∨ E ∨ F ∨ G ∨ H ∨ I ∨ J ∨ K ∨ L)
    (a : ¬ A) (b : ¬ B) (c : ¬ C) (d : ¬ D) (e : ¬ E) (f : ¬ F)
    (g : ¬ G) (h : ¬ H) (i : ¬ I) (j : ¬ J) (k : ¬ K) (l : ¬ L) : False :=
  l (((((((((((o.resolve_left a).resolve_left b).resolve_left c).resolve_left d).resolve_left e).resolve_left f).resolve_left g).resolve_left h).resolve_left i).resolve_left j).resolve_left k)

theorem rev (s : Obstruction) (x y : ℕ) (e : x / 64 ≠ y / 64)
    (h : ¬ s.v x < s.v y) : s.v y < s.v x :=
  lt_of_le_of_ne (not_lt.mp h) (s.sep x y e).symm

theorem Obstruction.complete (s : Obstruction)
    (h00 : ¬ s.v 9 < s.v 136)
    (h01 : ¬ s.v 10 < s.v 136)
    (h02 : ¬ s.v 12 < s.v 136)
    (h10 : ¬ s.v 81 < s.v 136)
    (h11 : ¬ s.v 82 < s.v 136)
    (h12 : ¬ s.v 84 < s.v 136)
    (h20 : ¬ s.v 80 < s.v 137)
    (h21 : ¬ s.v 80 < s.v 138)
    (h22 : ¬ s.v 80 < s.v 140)
    (h30 : ¬ s.v 80 < s.v 201)
    (h31 : ¬ s.v 80 < s.v 202)
    (h32 : ¬ s.v 80 < s.v 204)
    : False := by
  apply s.missing
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact ⟨rev s 9 136 (by decide) h00, rev s 81 136 (by decide) h10, rev s 80 137 (by decide) h20, rev s 80 201 (by decide) h30⟩
  · exact ⟨rev s 10 136 (by decide) h01, rev s 82 136 (by decide) h11, rev s 80 138 (by decide) h21, rev s 80 202 (by decide) h31⟩
  · exact ⟨rev s 12 136 (by decide) h02, rev s 84 136 (by decide) h12, rev s 80 140 (by decide) h22, rev s 80 204 (by decide) h32⟩

theorem deduce0 (s : Obstruction) :
    (¬ (s.h 8)) → (¬ (barred s.h 204 82)) → (¬ (bad s.v 9 136)) → (¬ (bad s.v 136 204)) → (¬ (bad s.v 82 136)) → (¬ (bad s.v 82 204)) → (¬ (bad s.v 9 204)) → (¬ (bad s.v 82 9)) → (¬ (bad s.v 9 82)) → (¬ (barred s.h 136 82)) → (¬ (bad s.v 204 82)) → (¬ (bad s.v 204 9)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
  have u12 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u13 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u12
  have u14 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u15 : ¬ (bad s.v 136 82) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u14
  have u16 : ¬ (barred s.h 204 9) := fun w => u0 (w.2 8 rfl)
  have u17 : barred s.h 204 136 := Classical.byContradiction (fun w => discard (s.stay 1 2 0 4 rfl 3 (by decide)) u8 u2 u6 u7 u4 u5 u13 u15 u3 u16 u1 w)
  have u18 : ¬ (barred s.h 136 9) := fun w => u0 (w.2 8 rfl)
  have u19 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u20 : ¬ (bad s.v 204 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u19
  have u21 : barred s.h 136 204 := Classical.byContradiction (fun w => discard (s.stay 1 2 0 4 rfl 2 (by decide)) u8 u2 u6 u7 u4 u5 u18 u9 w u11 u10 u20)
  have u22 : s.h 204 := Classical.byContradiction (fun w => w (u21.2 204 rfl))
  exact u17.1 204 rfl u22

theorem deduce1 (s : Obstruction) :
    (s.v 80 < s.v 204) → (¬ (barred s.h 204 82)) → (¬ (bad s.v 136 204)) → (¬ (bad s.v 9 82)) → (¬ (bad s.v 9 204)) → (¬ (s.h 8)) → (¬ (bad s.v 82 136)) → (¬ (bad s.v 82 204)) → (¬ (bad s.v 82 9)) → (¬ (bad s.v 9 136)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
  have u10 : ¬ (barred s.h 82 9) := fun w => u5 (w.2 8 rfl)
  have u11 : ¬ (bad s.v 204 82) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u0
  have u12 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u13 : s.v 8 < s.v 204 := Classical.byContradiction (fun w => w (lt_trans u12 u0))
  have u14 : ¬ (bad s.v 204 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u13
  have u15 : barred s.h 136 82 := Classical.byContradiction (fun w => deduce0 s u5 u1 u9 u2 u6 u7 u4 u8 u3 w u11 u14)
  have u16 : s.h 80 := Classical.byContradiction (fun w => w (u15.2 80 rfl))
  have u17 : ¬ (barred s.h 82 136) := fun w => w.1 80 rfl u16
  have u18 : ¬ (barred s.h 82 204) := fun w => w.1 80 rfl u16
  have u19 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u20 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u19
  have u21 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u22 : ¬ (bad s.v 136 82) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u21
  have u23 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u24 : ¬ (bad s.v 204 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u23
  exact discard (s.stay 1 2 0 4 rfl 1 (by decide)) u3 u9 u4 u10 u17 u18 u20 u22 u2 u14 u11 u24

theorem deduce2 (s : Obstruction) :
    (s.v 0 < s.v 80) → (¬ (s.q = 0)) → False := by
  intro u0 u1
  have u2 : ¬ (s.q = 1) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.1 w).1)) u0
  have u3 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u4 : s.v 0 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans u0 u3))
  have u5 : ¬ (s.q = 2) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.1 w).1)) u4
  have u6 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u7 : s.v 0 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u4 u6))
  have u8 : ¬ (s.q = 3) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.2 w).1)) u7
  exact u8 (Or.resolve_left (Or.resolve_left (Or.resolve_left s.up.1 u1) u2) u5)

theorem deduce3 (s : Obstruction) :
    (¬ (s.v 13 < s.v 200)) → (¬ (bad s.v 82 136)) → (¬ (barred s.h 136 200)) → (¬ (barred s.h 136 13)) → (¬ (bad s.v 200 13)) → (¬ (bad s.v 13 136)) → (¬ (bad s.v 82 13)) → (¬ (bad s.v 82 200)) → (¬ (barred s.h 136 82)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8
  have u9 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u10 : ¬ (s.v 13 < s.v 80) := fun w => u0 (lt_trans w u9)
  have u11 : ¬ (bad s.v 13 82) := fun w => u10 (w.2 80 rfl)
  have u12 : ¬ (bad s.v 13 200) := fun w => u0 (w.1 13 rfl)
  have u13 : ¬ (bad s.v 200 82) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u9
  have u14 : bad s.v 200 136 := Classical.byContradiction (fun w => discard (s.stay 5 2 0 0 rfl 2 (by decide)) u11 u5 u12 u6 u1 u7 u3 u8 u2 u4 u13 w)
  have u15 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  exact not_lt_of_ge (le_of_lt (u14.1 200 rfl)) u15

theorem deduce4 (s : Obstruction) :
    (¬ (s.v 9 < s.v 202)) → (¬ (bad s.v 13 136)) → (¬ (bad s.v 80 136)) → (¬ (barred s.h 136 13)) → (¬ (bad s.v 13 80)) → (¬ (barred s.h 136 80)) → (¬ (bad s.v 202 13)) → (¬ (bad s.v 80 13)) → (¬ (barred s.h 136 202)) → (s.v 9 < s.v 64) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
  have u10 : ¬ (bad s.v 13 202) := fun w => u0 (w.1 9 rfl)
  have u11 : ¬ (s.v 64 < s.v 202) := fun w => u0 (lt_trans u9 w)
  have u12 : ¬ (bad s.v 80 202) := fun w => u11 (w.1 64 rfl)
  have u13 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u14 : ¬ (bad s.v 202 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u13
  have u15 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u16 : ¬ (bad s.v 202 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u15
  exact discard (s.stay 5 0 0 2 rfl 2 (by decide)) u4 u1 u10 u7 u2 u12 u3 u5 u8 u6 u14 u16

theorem deduce5 (s : Obstruction) :
    (s.p = 2) → (¬ (s.v 136 < s.v 204)) → (¬ (barred s.h 136 82)) → (¬ (barred s.h 206 80)) → (¬ (s.v 0 < s.v 200)) → (¬ (barred s.h 204 82)) → (¬ (s.h 8)) → (¬ (bad s.v 205 136)) → (¬ (barred s.h 136 205)) → (¬ (bad s.v 82 205)) → (¬ (bad s.v 205 8)) → (¬ (bad s.v 205 82)) → (¬ (bad s.v 8 205)) → (¬ (s.v 64 < s.v 200)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have u14 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u15 : ¬ (s.v 9 < s.v 136) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.2 u0).1)) w
  have u16 : ¬ (s.v 9 < s.v 80) := fun w => u15 (lt_trans w u14)
  have u17 : ¬ (bad s.v 9 80) := fun w => u16 (w.1 9 rfl)
  have u18 : ¬ (bad s.v 9 136) := fun w => u15 (w.1 9 rfl)
  have u19 : ¬ (s.v 9 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u1) (not_lt.mp u15)) w
  have u20 : ¬ (bad s.v 9 206) := fun w => u19 (w.2 204 rfl)
  have u21 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u22 : ¬ (bad s.v 80 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u21
  have u23 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u24 : ¬ (s.v 64 < s.v 136) := fun w => u13 (lt_trans w u23)
  have u25 : ¬ (bad s.v 80 136) := fun w => u24 (w.1 64 rfl)
  have u26 : ¬ (bad s.v 136 204) := fun w => u1 (w.1 136 rfl)
  have u27 : ¬ (bad s.v 9 82) := fun w => u16 (w.2 80 rfl)
  have u28 : ¬ (bad s.v 9 204) := fun w => u19 (w.1 9 rfl)
  have u29 : ¬ (s.v 82 < s.v 136) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.2 u0).2.1)) w
  have u30 : ¬ (bad s.v 82 136) := fun w => u29 (w.1 82 rfl)
  have u31 : ¬ (s.v 82 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u1) (not_lt.mp u29)) w
  have u32 : ¬ (bad s.v 82 204) := fun w => u31 (w.1 82 rfl)
  have u33 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u34 : s.v 8 < s.v 82 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u29) (not_lt.mp w)) u33)
  have u35 : ¬ (bad s.v 82 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u34
  have u36 : ¬ (s.v 80 < s.v 204) := fun w => deduce1 s w u5 u26 u27 u28 u6 u30 u32 u35 u18
  have u37 : ¬ (bad s.v 80 206) := fun w => u36 (w.2 204 rfl)
  have u38 : ¬ (barred s.h 136 9) := fun w => u6 (w.2 8 rfl)
  have u39 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u33
  have u40 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u14
  have u41 : ¬ (bad s.v 136 206) := fun w => u1 (w.2 204 rfl)
  have u42 : ¬ (barred s.h 206 9) := fun w => u6 (w.2 8 rfl)
  have u43 : barred s.h 206 136 := Classical.byContradiction (fun w => discard (s.stay 1 0 0 6 rfl 3 (by decide)) u17 u18 u20 u22 u25 u37 u39 u40 u41 u42 u3 w)
  have u44 : s.h 136 := Classical.byContradiction (fun w => w (u43.2 136 rfl))
  have u45 : ¬ (barred s.h 136 80) := fun w => w.1 136 rfl u44
  have u46 : ¬ (bad s.v 136 82) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u14
  have u47 : ¬ (barred s.h 204 9) := fun w => u6 (w.2 8 rfl)
  have u48 : barred s.h 204 136 := Classical.byContradiction (fun w => discard (s.stay 1 2 0 4 rfl 3 (by decide)) u27 u18 u28 u35 u30 u32 u39 u46 u26 u47 u5 w)
  have u49 : ¬ (s.h 204) := fun w => u48.1 204 rfl w
  have u50 : ¬ (barred s.h 136 206) := fun w => u49 (w.2 204 rfl)
  have u51 : ¬ (bad s.v 13 136) := fun w => u15 (w.1 9 rfl)
  have u52 : ¬ (barred s.h 136 13) := fun w => w.1 136 rfl u44
  have u53 : ¬ (bad s.v 13 80) := fun w => u16 (w.1 9 rfl)
  have u54 : ¬ (s.h 200) := fun w => u48.1 200 rfl w
  have u55 : ¬ (barred s.h 136 200) := fun w => u54 (w.2 200 rfl)
  have u56 : ¬ (bad s.v 9 140) := fun w => u15 (w.2 136 rfl)
  have u57 : ¬ (bad s.v 82 140) := fun w => u29 (w.2 136 rfl)
  have u58 : ¬ (s.v 0 < s.v 136) := fun w => u4 (lt_trans w u23)
  have u59 : ¬ (bad s.v 8 136) := fun w => u58 (w.1 0 rfl)
  have u60 : ¬ (bad s.v 82 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u21
  have u61 : ¬ (barred s.h 136 8) := fun w => u6 (w.2 8 rfl)
  have u62 : bad s.v 8 82 := Classical.byContradiction (fun w => discard (s.stay 0 2 0 5 rfl 2 (by decide)) w u59 u12 u60 u30 u9 u61 u2 u8 u10 u11 u7)
  have u63 : s.v 0 < s.v 82 := Classical.byContradiction (fun w => w (u62.1 0 rfl))
  have u64 : ¬ (s.v 82 < s.v 200) := fun w => u4 (lt_trans u63 w)
  have u65 : ¬ (bad s.v 82 200) := fun w => u64 (w.1 82 rfl)
  have u66 : ¬ (barred s.h 140 9) := fun w => w.1 136 rfl u44
  have u67 : ¬ (barred s.h 140 82) := fun w => w.1 136 rfl u44
  have u68 : ¬ (barred s.h 140 200) := fun w => w.1 136 rfl u44
  have u69 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u70 : ¬ (bad s.v 200 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u69
  have u71 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u72 : ¬ (bad s.v 200 82) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u71
  have u73 : ¬ (bad s.v 200 140) := fun w => not_lt_of_ge (le_of_lt (w.2 136 rfl)) u23
  have u74 : bad s.v 9 200 := Classical.byContradiction (fun w => discard (s.stay 1 2 4 0 rfl 2 (by decide)) u27 u56 w u35 u57 u65 u66 u67 u68 u70 u72 u73)
  have u75 : s.v 9 < s.v 200 := Classical.byContradiction (fun w => w (u74.1 9 rfl))
  have u76 : ¬ (bad s.v 200 13) := fun w => not_lt_of_ge (le_of_lt (w.2 9 rfl)) u75
  have u77 : s.v 9 < s.v 82 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u64) (not_lt.mp w)) u75)
  have u78 : ¬ (bad s.v 82 13) := fun w => not_lt_of_ge (le_of_lt (w.2 9 rfl)) u77
  have u79 : s.v 13 < s.v 200 := Classical.byContradiction (fun w => deduce3 s w u30 u55 u52 u76 u51 u78 u65 u2)
  have u80 : ¬ (bad s.v 202 13) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u79
  have u81 : s.v 13 < s.v 64 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u13) (not_lt.mp w)) u79)
  have u82 : ¬ (bad s.v 80 13) := fun w => not_lt_of_ge (le_of_lt (w.1 64 rfl)) u81
  have u83 : ¬ (barred s.h 136 202) := fun w => u54 (w.2 200 rfl)
  have u84 : s.v 9 < s.v 64 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u13) (not_lt.mp w)) u75)
  have u85 : s.v 9 < s.v 202 := Classical.byContradiction (fun w => deduce4 s w u51 u25 u52 u53 u45 u80 u82 u83 u84)
  have u86 : ¬ (bad s.v 206 9) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u85
  have u87 : s.v 136 < s.v 202 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u15)) u85)
  have u88 : ¬ (bad s.v 206 136) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u87
  have u89 : bad s.v 206 80 := Classical.byContradiction (fun w => discard (s.stay 1 0 0 6 rfl 2 (by decide)) u17 u18 u20 u22 u25 u37 u38 u45 u50 u86 w u88)
  have u90 : s.v 80 < s.v 202 := Classical.byContradiction (fun w => w (lt_trans u14 u87))
  exact not_lt_of_ge (le_of_lt (u89.1 202 rfl)) u90

theorem deduce6 (s : Obstruction) :
    (s.v 136 < s.v 204) → False := by
  intro u0
  have u1 : ¬ (s.p = 2) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.2 w).2.2)) u0
  have u2 : s.p = 1 := Classical.byContradiction (fun w => u1 (Or.resolve_left s.down.1 w))
  have u3 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u4 : s.v 80 < s.v 204 := Classical.byContradiction (fun w => w (lt_trans u3 u0))
  exact not_lt_of_ge (le_of_lt ((s.down.2.1 u2).2.2)) u4

theorem deduce7 (s : Obstruction) :
    (s.v 136 < s.v 202) → (¬ (bad s.v 9 136)) → (¬ (barred s.h 136 9)) → (¬ (bad s.v 9 80)) → (¬ (bad s.v 80 206)) → (¬ (bad s.v 80 136)) → (¬ (barred s.h 136 80)) → (¬ (bad s.v 206 9)) → (¬ (bad s.v 9 206)) → (¬ (barred s.h 136 206)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
  have u10 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u11 : ¬ (bad s.v 80 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u10
  have u12 : ¬ (bad s.v 206 136) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u0
  have u13 : bad s.v 206 80 := Classical.byContradiction (fun w => discard (s.stay 1 0 0 6 rfl 2 (by decide)) u3 u1 u8 u11 u5 u4 u2 u6 u9 u7 w u12)
  have u14 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u15 : s.v 80 < s.v 202 := Classical.byContradiction (fun w => w (lt_trans u14 u0))
  exact not_lt_of_ge (le_of_lt (u13.1 202 rfl)) u15

theorem deduce8 (s : Obstruction) :
    (s.h 80) → (¬ (bad s.v 138 9)) → (¬ (bad s.v 204 138)) → (¬ (bad s.v 9 138)) → (¬ (bad s.v 204 9)) → (¬ (bad s.v 9 80)) → (¬ (barred s.h 80 9)) → (¬ (bad s.v 9 204)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7
  have u8 : ¬ (barred s.h 80 138) := fun w => w.1 80 rfl u0
  have u9 : ¬ (barred s.h 80 204) := fun w => w.1 80 rfl u0
  have u10 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u11 : ¬ (bad s.v 138 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u10
  have u12 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u13 : ¬ (bad s.v 138 204) := fun w => u12 (w.1 136 rfl)
  have u14 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u15 : ¬ (bad s.v 204 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u14
  exact discard (s.stay 1 0 2 4 rfl 1 (by decide)) u5 u3 u7 u6 u8 u9 u1 u11 u13 u4 u15 u2

theorem deduce9 (s : Obstruction) :
    (¬ (s.v 9 < s.v 136)) → (¬ (barred s.h 206 80)) → (¬ (bad s.v 9 80)) → (¬ (bad s.v 80 206)) → (¬ (bad s.v 80 136)) → (¬ (bad s.v 9 206)) → (¬ (barred s.h 136 9)) → (¬ (barred s.h 206 9)) → (¬ (bad s.v 9 204)) → (¬ (barred s.h 204 9)) → (¬ (barred s.h 204 82)) → (¬ (bad s.v 82 204)) → (¬ (bad s.v 82 136)) → (¬ (bad s.v 82 9)) → (¬ (bad s.v 9 82)) → (s.v 9 < s.v 202) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
  have u16 : s.v 136 < s.v 202 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u0)) u15)
  have u17 : ¬ (bad s.v 9 136) := fun w => u0 (w.1 9 rfl)
  have u18 : ¬ (bad s.v 206 9) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u15
  have u19 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u20 : ¬ (bad s.v 80 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u19
  have u21 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u22 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u21
  have u23 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u24 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u23
  have u25 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u26 : ¬ (bad s.v 136 206) := fun w => u25 (w.2 204 rfl)
  have u27 : barred s.h 206 136 := Classical.byContradiction (fun w => discard (s.stay 1 0 0 6 rfl 3 (by decide)) u2 u17 u5 u20 u4 u3 u22 u24 u26 u7 u1 w)
  have u28 : ¬ (s.h 204) := fun w => u27.1 204 rfl w
  have u29 : ¬ (barred s.h 136 206) := fun w => u28 (w.2 204 rfl)
  have u30 : barred s.h 136 80 := Classical.byContradiction (fun w => deduce7 s u16 u17 u6 u2 u3 u4 w u18 u5 u29)
  have u31 : s.h 136 := Classical.byContradiction (fun w => w (u27.2 136 rfl))
  exact u30.1 136 rfl u31

theorem deduce10 (s : Obstruction) :
    (s.v 9 < s.v 136) → (s.h 80) → (¬ (bad s.v 9 138)) → (¬ (bad s.v 204 138)) → (¬ (bad s.v 9 80)) → (¬ (barred s.h 80 9)) → (¬ (bad s.v 9 204)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : ¬ (bad s.v 138 9) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u0
  have u8 : bad s.v 204 9 := Classical.byContradiction (fun w => deduce8 s u1 u7 u3 u2 w u4 u5 u6)
  have u9 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u10 : s.v 9 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u0 u9))
  exact not_lt_of_ge (le_of_lt (u8.1 200 rfl)) u10

theorem deduce11 (s : Obstruction) :
    (s.h 80) → (s.v 9 < s.v 202) → (¬ (bad s.v 9 80)) → (¬ (bad s.v 9 206)) → (¬ (barred s.h 80 9)) → (¬ (bad s.v 9 138)) → (¬ (bad s.v 204 138)) → (¬ (bad s.v 9 204)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7
  have u8 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u9 : ¬ (s.v 9 < s.v 136) := fun w => deduce10 s w u0 u5 u6 u2 u4 u7
  have u10 : s.v 136 < s.v 202 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u9)) u1)
  have u11 : ¬ (bad s.v 9 136) := fun w => u9 (w.1 9 rfl)
  have u12 : ¬ (barred s.h 80 136) := fun w => w.1 80 rfl u0
  have u13 : ¬ (barred s.h 80 206) := fun w => w.1 80 rfl u0
  have u14 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u15 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u14
  have u16 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u8
  have u17 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u18 : ¬ (bad s.v 136 206) := fun w => u17 (w.2 204 rfl)
  have u19 : ¬ (bad s.v 206 9) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u1
  have u20 : ¬ (bad s.v 206 136) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u10
  have u21 : bad s.v 206 80 := Classical.byContradiction (fun w => discard (s.stay 1 0 0 6 rfl 1 (by decide)) u2 u11 u3 u4 u12 u13 u15 u16 u18 u19 w u20)
  have u22 : ¬ (s.v 80 < s.v 202) := fun w => not_lt_of_ge (le_of_lt (u21.1 202 rfl)) w
  exact u22 (lt_trans u8 u10)

theorem deduce12 (s : Obstruction) :
    (bad s.v 80 136) → False := by
  intro u0
  have u1 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u2 : s.v 80 < s.v 128 := Classical.byContradiction (fun w => w (u0.2 128 rfl))
  have u3 : s.v 8 < s.v 128 := Classical.byContradiction (fun w => w (lt_trans u1 u2))
  have u4 : ¬ (s.q = 0) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.1 w).2.1)) u3
  have u5 : ¬ (s.q = 1) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.1 w).2.1)) u2
  have u6 : s.v 64 < s.v 136 := Classical.byContradiction (fun w => w (u0.1 64 rfl))
  have u7 : ¬ (s.q = 2) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.1 w).2.1)) u6
  have u8 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u9 : s.v 64 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u6 u8))
  have u10 : ¬ (s.q = 3) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.2 w).2.1)) u9
  exact u10 (Or.resolve_left (Or.resolve_left (Or.resolve_left s.up.1 u4) u5) u7)

theorem deduce13 (s : Obstruction) :
    (¬ (s.v 80 < s.v 137)) → (¬ (bad s.v 80 206)) → (¬ (barred s.h 8 137)) → (¬ (barred s.h 8 80)) → (¬ (barred s.h 8 206)) → (¬ (bad s.v 137 206)) → (s.v 80 < s.v 202) → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u8 : ¬ (bad s.v 80 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u7
  have u9 : ¬ (bad s.v 80 137) := fun w => u0 (w.1 80 rfl)
  have u10 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u11 : ¬ (bad s.v 137 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u10
  have u12 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u13 : ¬ (bad s.v 137 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u12
  have u14 : s.v 8 < s.v 202 := Classical.byContradiction (fun w => w (lt_trans u7 u6))
  have u15 : ¬ (bad s.v 206 8) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u14
  have u16 : ¬ (bad s.v 206 80) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u6
  have u17 : s.v 137 < s.v 202 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u0)) u6)
  have u18 : ¬ (bad s.v 206 137) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u17
  exact discard (s.stay 0 0 1 6 rfl 0 (by decide)) u3 u2 u4 u8 u9 u1 u11 u13 u5 u15 u16 u18

theorem deduce14 (s : Obstruction) :
    (¬ (s.v 80 < s.v 138)) → (¬ (bad s.v 80 204)) → (¬ (barred s.h 12 139)) → (¬ (barred s.h 12 200)) → (¬ (bad s.v 80 200)) → (¬ (bad s.v 139 80)) → (¬ (barred s.h 8 139)) → (¬ (barred s.h 8 204)) → (¬ (bad s.v 139 8)) → (¬ (barred s.h 12 80)) → (¬ (barred s.h 8 80)) → (¬ (bad s.v 139 204)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
  have u12 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u13 : ¬ (bad s.v 80 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u12
  have u14 : ¬ (bad s.v 80 139) := fun w => u0 (w.2 138 rfl)
  have u15 : ¬ (bad s.v 80 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u12
  have u16 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u17 : ¬ (bad s.v 204 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u16
  have u18 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u19 : ¬ (bad s.v 204 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u18
  have u20 : bad s.v 204 139 := Classical.byContradiction (fun w => discard (s.stay 0 0 3 4 rfl 0 (by decide)) u10 u6 u7 u15 u14 u1 u8 u5 u11 u17 u19 w)
  have u21 : ¬ (s.v 139 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u20.1 200 rfl)) w
  have u22 : ¬ (bad s.v 139 200) := fun w => u21 (w.1 139 rfl)
  have u23 : ¬ (bad s.v 200 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u16
  have u24 : ¬ (bad s.v 200 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u18
  have u25 : s.v 138 < s.v 200 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u0)) u18)
  have u26 : ¬ (bad s.v 200 139) := fun w => not_lt_of_ge (le_of_lt (w.2 138 rfl)) u25
  have u27 : bad s.v 139 12 := Classical.byContradiction (fun w => discard (s.stay 4 0 3 0 rfl 0 (by decide)) u9 u2 u3 u13 u14 u4 w u5 u22 u23 u24 u26)
  have u28 : s.v 8 < s.v 139 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u21) (not_lt.mp w)) u16)
  exact not_lt_of_ge (le_of_lt (u27.2 8 rfl)) u28

theorem deduce15 (s : Obstruction) :
    (¬ (s.v 82 < s.v 136)) → (¬ (bad s.v 137 200)) → (¬ (barred s.h 12 82)) → (¬ (barred s.h 12 137)) → (¬ (barred s.h 12 200)) → (¬ (bad s.v 137 12)) → (¬ (bad s.v 137 82)) → (¬ (s.v 136 < s.v 192)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7
  have u8 : ¬ (bad s.v 82 137) := fun w => u0 (w.2 136 rfl)
  have u9 : ¬ (s.v 82 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u7) (not_lt.mp u0)) w
  have u10 : ¬ (bad s.v 82 200) := fun w => u9 (w.2 192 rfl)
  have u11 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u12 : ¬ (bad s.v 200 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u11
  have u13 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u14 : ¬ (bad s.v 200 82) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u13
  have u15 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u16 : ¬ (bad s.v 200 137) := fun w => not_lt_of_ge (le_of_lt (w.2 136 rfl)) u15
  have u17 : bad s.v 82 12 := Classical.byContradiction (fun w => discard (s.stay 4 2 1 0 rfl 0 (by decide)) u2 u3 u4 w u8 u10 u5 u6 u1 u12 u14 u16)
  have u18 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u19 : s.v 8 < s.v 82 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp w)) u18)
  exact not_lt_of_ge (le_of_lt (u17.2 8 rfl)) u19

theorem deduce16 (s : Obstruction) :
    (¬ (s.v 80 < s.v 192)) → (¬ (barred s.h 12 139)) → (¬ (barred s.h 12 200)) → (¬ (barred s.h 8 139)) → (¬ (barred s.h 8 204)) → (¬ (barred s.h 12 80)) → (¬ (barred s.h 8 80)) → (s.v 80 < s.v 137) → (¬ (barred s.h 12 82)) → (¬ (barred s.h 12 137)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
  have u10 : ¬ (s.v 137 < s.v 192) := fun w => u0 (lt_trans u7 w)
  have u11 : ¬ (bad s.v 137 200) := fun w => u10 (w.2 192 rfl)
  have u12 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u13 : s.v 8 < s.v 137 := Classical.byContradiction (fun w => w (lt_trans u12 u7))
  have u14 : ¬ (bad s.v 137 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u13
  have u15 : ¬ (bad s.v 137 82) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u7
  have u16 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u17 : ¬ (s.v 136 < s.v 192) := fun w => u0 (lt_trans u16 w)
  have u18 : s.v 82 < s.v 136 := Classical.byContradiction (fun w => deduce15 s w u11 u8 u9 u2 u14 u15 u17)
  have u19 : ¬ (s.p = 2) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.2 w).2.1)) u18
  have u20 : s.p = 1 := Classical.byContradiction (fun w => u19 (Or.resolve_left s.down.1 w))
  have u21 : ¬ (s.v 80 < s.v 138) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 u20).2.1)) w
  have u22 : ¬ (s.v 80 < s.v 204) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 u20).2.2)) w
  have u23 : ¬ (bad s.v 80 204) := fun w => u22 (w.1 80 rfl)
  have u24 : ¬ (bad s.v 80 200) := fun w => u0 (w.2 192 rfl)
  have u25 : ¬ (bad s.v 139 80) := fun w => not_lt_of_ge (le_of_lt (w.1 137 rfl)) u7
  have u26 : ¬ (bad s.v 139 8) := fun w => not_lt_of_ge (le_of_lt (w.1 137 rfl)) u13
  have u27 : ¬ (s.v 137 < s.v 204) := fun w => u22 (lt_trans u7 w)
  have u28 : ¬ (bad s.v 139 204) := fun w => u27 (w.1 137 rfl)
  exact deduce14 s u21 u23 u1 u2 u24 u25 u3 u4 u26 u5 u6 u28

theorem deduce17 (s : Obstruction) :
    (¬ (s.v 84 < s.v 200)) → (¬ (barred s.h 8 200)) → (¬ (barred s.h 8 84)) → (¬ (barred s.h 8 139)) → (¬ (bad s.v 139 200)) → (¬ (bad s.v 139 8)) → (¬ (bad s.v 139 84)) → (s.v 138 < s.v 200) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7
  have u8 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u9 : ¬ (bad s.v 84 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u8
  have u10 : ¬ (s.v 84 < s.v 138) := fun w => u0 (lt_trans w u7)
  have u11 : ¬ (bad s.v 84 139) := fun w => u10 (w.2 138 rfl)
  have u12 : ¬ (bad s.v 84 200) := fun w => u0 (w.1 84 rfl)
  have u13 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u14 : ¬ (bad s.v 200 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u13
  have u15 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u16 : ¬ (bad s.v 200 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u15
  have u17 : ¬ (bad s.v 200 139) := fun w => not_lt_of_ge (le_of_lt (w.2 138 rfl)) u7
  exact discard (s.stay 0 4 3 0 rfl 0 (by decide)) u2 u3 u1 u9 u11 u12 u5 u6 u4 u14 u16 u17

theorem deduce18 (s : Obstruction) :
    (¬ (s.v 80 < s.v 201)) → (¬ (bad s.v 138 84)) → (¬ (barred s.h 8 84)) → (¬ (bad s.v 84 138)) → (¬ (bad s.v 201 84)) → (¬ (barred s.h 8 201)) → (¬ (barred s.h 8 138)) → (¬ (bad s.v 201 138)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7
  have u8 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u9 : ¬ (bad s.v 84 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u8
  have u10 : ¬ (bad s.v 84 201) := fun w => u0 (w.1 80 rfl)
  have u11 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u12 : ¬ (bad s.v 138 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u11
  have u13 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u14 : ¬ (s.v 136 < s.v 201) := fun w => u0 (lt_trans u13 w)
  have u15 : ¬ (bad s.v 138 201) := fun w => u14 (w.1 136 rfl)
  have u16 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u17 : ¬ (bad s.v 201 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u16
  exact discard (s.stay 0 4 2 1 rfl 0 (by decide)) u2 u6 u5 u9 u3 u10 u12 u1 u15 u17 u4 u7

theorem deduce19 (s : Obstruction) :
    (s.v 80 < s.v 201) → (¬ (barred s.h 8 80)) → (¬ (barred s.h 8 138)) → (¬ (bad s.v 80 205)) → (¬ (barred s.h 8 205)) → (¬ (bad s.v 138 205)) → (¬ (s.v 80 < s.v 138)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u8 : ¬ (bad s.v 80 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u7
  have u9 : ¬ (bad s.v 80 138) := fun w => u6 (w.1 80 rfl)
  have u10 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u11 : ¬ (bad s.v 138 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u10
  have u12 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u13 : ¬ (bad s.v 138 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u12
  have u14 : ¬ (bad s.v 205 80) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u0
  have u15 : s.v 138 < s.v 201 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u6)) u0)
  have u16 : ¬ (bad s.v 205 138) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u15
  have u17 : bad s.v 205 8 := Classical.byContradiction (fun w => discard (s.stay 0 0 2 5 rfl 0 (by decide)) u1 u2 u4 u8 u9 u3 u11 u13 u5 w u14 u16)
  have u18 : s.v 8 < s.v 201 := Classical.byContradiction (fun w => w (lt_trans u7 u0))
  exact not_lt_of_ge (le_of_lt (u17.1 201 rfl)) u18

theorem deduce20 (s : Obstruction) :
    (s.v 80 < s.v 204) → (¬ (barred s.h 136 82)) → (¬ (bad s.v 9 204)) → (¬ (bad s.v 9 136)) → (¬ (bad s.v 9 82)) → (¬ (barred s.h 204 82)) → False := by
  intro u0 u1 u2 u3 u4 u5
  have u6 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u7 : ¬ (bad s.v 136 204) := fun w => u6 (w.1 136 rfl)
  have u8 : ¬ (s.p = 1) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 w).2.2)) u0
  have u9 : s.p = 2 := Classical.byContradiction (fun w => w (Or.resolve_left s.down.1 u8))
  have u10 : ¬ (s.v 82 < s.v 136) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.2 u9).2.1)) w
  have u11 : ¬ (bad s.v 82 136) := fun w => u10 (w.1 82 rfl)
  have u12 : ¬ (s.v 82 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u6) (not_lt.mp u10)) w
  have u13 : ¬ (bad s.v 82 204) := fun w => u12 (w.1 82 rfl)
  have u14 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u15 : s.v 8 < s.v 82 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u10) (not_lt.mp w)) u14)
  have u16 : ¬ (bad s.v 82 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u15
  have u17 : ¬ (bad s.v 204 82) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u0
  have u18 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u19 : s.v 8 < s.v 204 := Classical.byContradiction (fun w => w (lt_trans u18 u0))
  have u20 : ¬ (bad s.v 204 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u19
  have u21 : s.h 8 := Classical.byContradiction (fun w => deduce0 s w u5 u3 u7 u11 u13 u2 u16 u4 u1 u17 u20)
  have u22 : ¬ (barred s.h 9 82) := fun w => w.1 8 rfl u21
  have u23 : ¬ (barred s.h 9 136) := fun w => w.1 8 rfl u21
  have u24 : ¬ (barred s.h 9 204) := fun w => w.1 8 rfl u21
  have u25 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u14
  have u26 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u27 : ¬ (bad s.v 136 82) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u26
  have u28 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u29 : ¬ (bad s.v 204 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u28
  exact discard (s.stay 1 2 0 4 rfl 0 (by decide)) u22 u23 u24 u16 u11 u13 u25 u27 u7 u20 u17 u29

theorem deduce21 (s : Obstruction) :
    (¬ (s.v 139 < s.v 200)) → (¬ (bad s.v 139 8)) → (¬ (bad s.v 200 139)) → (¬ (barred s.h 8 84)) → (¬ (barred s.h 8 139)) → (¬ (bad s.v 84 200)) → (¬ (bad s.v 84 139)) → (¬ (barred s.h 8 200)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7
  have u8 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u9 : ¬ (bad s.v 84 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u8
  have u10 : ¬ (bad s.v 139 200) := fun w => u0 (w.1 139 rfl)
  have u11 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u12 : ¬ (bad s.v 200 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u11
  have u13 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u14 : ¬ (bad s.v 200 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u13
  have u15 : bad s.v 139 84 := Classical.byContradiction (fun w => discard (s.stay 0 4 3 0 rfl 0 (by decide)) u3 u4 u7 u9 u6 u5 u1 w u10 u12 u14 u2)
  have u16 : s.v 80 < s.v 139 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp w)) u13)
  exact not_lt_of_ge (le_of_lt (u15.2 80 rfl)) u16

theorem deduce22 (s : Obstruction) :
    (¬ (s.v 81 < s.v 136)) → (¬ (bad s.v 202 85)) → (¬ (barred s.h 8 85)) → (¬ (bad s.v 136 85)) → (¬ (barred s.h 8 202)) → (¬ (s.v 136 < s.v 202)) → (¬ (barred s.h 8 136)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : ¬ (bad s.v 85 136) := fun w => u0 (w.1 81 rfl)
  have u8 : ¬ (s.v 81 < s.v 202) := fun w => not_lt_of_ge (le_trans (not_lt.mp u5) (not_lt.mp u0)) w
  have u9 : ¬ (bad s.v 85 202) := fun w => u8 (w.1 81 rfl)
  have u10 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u11 : ¬ (bad s.v 136 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u10
  have u12 : ¬ (bad s.v 136 202) := fun w => u5 (w.1 136 rfl)
  have u13 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u14 : ¬ (bad s.v 202 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u13
  have u15 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u16 : ¬ (bad s.v 202 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u15
  have u17 : bad s.v 85 8 := Classical.byContradiction (fun w => discard (s.stay 0 5 0 2 rfl 0 (by decide)) u2 u6 u4 w u7 u9 u11 u3 u12 u14 u1 u16)
  have u18 : s.v 8 < s.v 81 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp w)) u10)
  exact not_lt_of_ge (le_of_lt (u17.1 81 rfl)) u18

theorem deduce23 (s : Obstruction) :
    (¬ (s.v 81 < s.v 136)) → (¬ (s.v 12 < s.v 136)) → (¬ (barred s.h 8 81)) → (¬ (barred s.h 8 142)) → (¬ (barred s.h 8 80)) → (¬ (barred s.h 8 201)) → (¬ (s.v 80 < s.v 201)) → (s.v 138 < s.v 192) → (¬ (s.v 82 < s.v 136)) → (¬ (s.v 9 < s.v 136)) → (¬ (s.v 80 < s.v 204)) → (¬ (s.v 80 < s.v 138)) → (¬ (s.v 10 < s.v 136)) → (¬ (s.v 84 < s.v 136)) → (¬ (s.v 80 < s.v 137)) → (¬ (barred s.h 8 200)) → (¬ (s.v 80 < s.v 202)) → (¬ (s.v 136 < s.v 192)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17
  have u18 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u19 : ¬ (bad s.v 81 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u18
  have u20 : ¬ (s.v 81 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u17) (not_lt.mp u0)) w
  have u21 : ¬ (s.v 81 < s.v 138) := fun w => u20 (lt_trans w u7)
  have u22 : ¬ (bad s.v 81 142) := fun w => u21 (w.2 138 rfl)
  have u23 : ¬ (bad s.v 81 200) := fun w => u20 (w.2 192 rfl)
  have u24 : s.v 80 < s.v 140 := Classical.byContradiction (fun w => s.complete u9 u12 u1 u0 u8 u13 u14 u11 w u6 u16 u10)
  have u25 : s.v 8 < s.v 140 := Classical.byContradiction (fun w => w (lt_trans u18 u24))
  have u26 : ¬ (bad s.v 142 8) := fun w => not_lt_of_ge (le_of_lt (w.1 140 rfl)) u25
  have u27 : ¬ (bad s.v 80 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u18
  have u28 : ¬ (bad s.v 80 142) := fun w => u11 (w.2 138 rfl)
  have u29 : ¬ (bad s.v 80 201) := fun w => u6 (w.1 80 rfl)
  have u30 : ¬ (bad s.v 142 80) := fun w => not_lt_of_ge (le_of_lt (w.1 140 rfl)) u24
  have u31 : ¬ (s.v 140 < s.v 201) := fun w => u6 (lt_trans u24 w)
  have u32 : ¬ (bad s.v 142 201) := fun w => u31 (w.1 140 rfl)
  have u33 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u34 : ¬ (bad s.v 201 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u33
  have u35 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u36 : ¬ (bad s.v 201 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u35
  have u37 : bad s.v 201 142 := Classical.byContradiction (fun w => discard (s.stay 0 0 6 1 rfl 0 (by decide)) u4 u3 u5 u27 u28 u29 u26 u30 u32 u34 u36 w)
  have u38 : ¬ (s.v 142 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u37.1 200 rfl)) w
  have u39 : s.v 80 < s.v 142 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u38) (not_lt.mp w)) u35)
  have u40 : ¬ (bad s.v 142 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u39
  have u41 : ¬ (bad s.v 142 200) := fun w => u38 (w.1 142 rfl)
  have u42 : ¬ (bad s.v 200 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u33
  have u43 : ¬ (bad s.v 200 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u35
  have u44 : s.v 138 < s.v 200 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u11)) u35)
  have u45 : ¬ (bad s.v 200 142) := fun w => not_lt_of_ge (le_of_lt (w.2 138 rfl)) u44
  exact discard (s.stay 0 1 6 0 rfl 0 (by decide)) u2 u3 u15 u19 u22 u23 u26 u40 u41 u42 u43 u45

theorem deduce24 (s : Obstruction) :
    (s.v 81 < s.v 136) → (¬ (bad s.v 136 200)) → (¬ (barred s.h 12 83)) → (¬ (barred s.h 12 200)) → (¬ (bad s.v 83 136)) → (¬ (barred s.h 12 136)) → (¬ (barred s.h 8 83)) → (¬ (bad s.v 83 8)) → (¬ (barred s.h 8 204)) → (¬ (bad s.v 83 204)) → (¬ (barred s.h 8 136)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
  have u11 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u12 : ¬ (bad s.v 136 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u11
  have u13 : ¬ (bad s.v 136 83) := fun w => not_lt_of_ge (le_of_lt (w.2 81 rfl)) u0
  have u14 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u15 : ¬ (bad s.v 136 204) := fun w => u14 (w.1 136 rfl)
  have u16 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u17 : ¬ (bad s.v 204 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u16
  have u18 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u19 : ¬ (bad s.v 204 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u18
  have u20 : bad s.v 204 83 := Classical.byContradiction (fun w => discard (s.stay 0 3 0 4 rfl 0 (by decide)) u6 u10 u8 u7 u4 u9 u12 u13 u15 u17 w u19)
  have u21 : ¬ (s.v 83 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u20.1 200 rfl)) w
  have u22 : ¬ (bad s.v 83 200) := fun w => u21 (w.1 83 rfl)
  have u23 : ¬ (bad s.v 136 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u11
  have u24 : ¬ (bad s.v 200 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u16
  have u25 : s.v 81 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u0 u18))
  have u26 : ¬ (bad s.v 200 83) := fun w => not_lt_of_ge (le_of_lt (w.2 81 rfl)) u25
  have u27 : ¬ (bad s.v 200 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u18
  have u28 : bad s.v 83 12 := Classical.byContradiction (fun w => discard (s.stay 4 3 0 0 rfl 0 (by decide)) u2 u5 u3 w u4 u22 u23 u13 u1 u24 u26 u27)
  have u29 : s.v 8 < s.v 83 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u21) (not_lt.mp w)) u16)
  exact not_lt_of_ge (le_of_lt (u28.2 8 rfl)) u29

theorem deduce25 (s : Obstruction) :
    (s.v 10 < s.v 136) → (¬ (bad s.v 204 137)) → (¬ (barred s.h 10 204)) → (¬ (barred s.h 10 137)) → (¬ (bad s.v 80 204)) → (¬ (barred s.h 10 80)) → (¬ (bad s.v 80 137)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u8 : ¬ (bad s.v 80 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u7
  have u9 : ¬ (bad s.v 137 10) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u0
  have u10 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u11 : ¬ (bad s.v 137 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u10
  have u12 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u13 : ¬ (bad s.v 137 204) := fun w => u12 (w.1 136 rfl)
  have u14 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u15 : s.v 10 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u0 u14))
  have u16 : ¬ (bad s.v 204 10) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u15
  have u17 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u18 : ¬ (bad s.v 204 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u17
  exact discard (s.stay 2 0 1 4 rfl 0 (by decide)) u5 u3 u2 u8 u6 u4 u9 u11 u13 u16 u18 u1

theorem deduce26 (s : Obstruction) :
    (s.v 12 < s.v 136) → (¬ (bad s.v 137 202)) → (¬ (barred s.h 12 202)) → (¬ (barred s.h 12 137)) → (¬ (bad s.v 202 137)) → (¬ (barred s.h 12 80)) → (¬ (bad s.v 80 137)) → (¬ (bad s.v 80 202)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7
  have u8 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u9 : ¬ (bad s.v 80 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u8
  have u10 : ¬ (bad s.v 137 12) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u0
  have u11 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u12 : ¬ (bad s.v 137 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u11
  have u13 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u14 : s.v 12 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u0 u13))
  have u15 : ¬ (bad s.v 202 12) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u14
  have u16 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u17 : ¬ (bad s.v 202 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u16
  exact discard (s.stay 4 0 1 2 rfl 0 (by decide)) u5 u3 u2 u9 u6 u7 u10 u12 u1 u15 u17 u4

theorem deduce27 (s : Obstruction) :
    (s.v 84 < s.v 136) → (¬ (bad s.v 84 138)) → (¬ (s.v 80 < s.v 201)) → (¬ (barred s.h 8 84)) → (¬ (barred s.h 8 201)) → (¬ (barred s.h 8 138)) → (¬ (bad s.v 201 138)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : ¬ (bad s.v 138 84) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u0
  have u8 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u9 : s.v 84 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u0 u8))
  have u10 : ¬ (bad s.v 201 84) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u9
  exact deduce18 s u2 u7 u3 u1 u10 u4 u5 u6

theorem deduce28 (s : Obstruction) :
    (¬ (s.v 80 < s.v 202)) → (¬ (s.v 12 < s.v 136)) → (¬ (barred s.h 10 81)) → (¬ (barred s.h 10 140)) → (¬ (s.v 80 < s.v 138)) → (¬ (s.v 82 < s.v 136)) → (¬ (s.v 9 < s.v 136)) → (¬ (s.v 80 < s.v 204)) → (¬ (s.v 10 < s.v 136)) → (¬ (s.v 81 < s.v 136)) → (¬ (s.v 80 < s.v 137)) → (¬ (s.v 84 < s.v 136)) → (¬ (s.v 80 < s.v 201)) → (¬ (barred s.h 10 200)) → (¬ (barred s.h 8 81)) → (¬ (barred s.h 8 142)) → (¬ (barred s.h 8 80)) → (¬ (barred s.h 8 201)) → (¬ (barred s.h 8 200)) → (¬ (s.v 136 < s.v 192)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19
  have u20 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u21 : s.v 8 < s.v 81 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u9) (not_lt.mp w)) u20)
  have u22 : ¬ (bad s.v 81 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u21
  have u23 : ¬ (bad s.v 81 140) := fun w => u9 (w.2 136 rfl)
  have u24 : ¬ (s.v 81 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u19) (not_lt.mp u9)) w
  have u25 : ¬ (bad s.v 81 200) := fun w => u24 (w.2 192 rfl)
  have u26 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u27 : s.v 80 < s.v 140 := Classical.byContradiction (fun w => s.complete u6 u8 u1 u9 u5 u11 u10 u4 w u12 u0 u7)
  have u28 : s.v 8 < s.v 140 := Classical.byContradiction (fun w => w (lt_trans u26 u27))
  have u29 : ¬ (bad s.v 140 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u28
  have u30 : ¬ (bad s.v 140 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u27
  have u31 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u32 : ¬ (bad s.v 200 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u31
  have u33 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u34 : ¬ (bad s.v 200 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u33
  have u35 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u36 : ¬ (bad s.v 200 140) := fun w => not_lt_of_ge (le_of_lt (w.2 136 rfl)) u35
  have u37 : bad s.v 140 200 := Classical.byContradiction (fun w => discard (s.stay 2 1 4 0 rfl 0 (by decide)) u2 u3 u13 u22 u23 u25 u29 u30 w u32 u34 u36)
  have u38 : ¬ (s.v 138 < s.v 192) := fun w => deduce23 s u9 u1 u14 u15 u16 u17 u12 w u5 u6 u7 u4 u8 u11 u10 u18 u0 u19
  have u39 : ¬ (s.v 80 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u38) (not_lt.mp u4)) w
  have u40 : ¬ (s.v 140 < s.v 192) := fun w => u39 (lt_trans u27 w)
  exact u40 (u37.2 192 rfl)

theorem deduce29 (s : Obstruction) :
    (s.v 80 < s.v 202) → (¬ (s.v 81 < s.v 136)) → (¬ (barred s.h 12 81)) → (¬ (barred s.h 12 202)) → (¬ (barred s.h 12 136)) → (¬ (bad s.v 80 206)) → (¬ (barred s.h 9 136)) → (¬ (barred s.h 9 206)) → (¬ (barred s.h 9 80)) → (¬ (barred s.h 8 80)) → (¬ (barred s.h 8 206)) → (¬ (barred s.h 8 137)) → (¬ (s.v 80 < s.v 137)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
  have u13 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u14 : s.v 8 < s.v 81 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u1) (not_lt.mp w)) u13)
  have u15 : ¬ (bad s.v 81 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u14
  have u16 : ¬ (bad s.v 81 136) := fun w => u1 (w.1 81 rfl)
  have u17 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u18 : ¬ (bad s.v 80 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u17
  have u19 : ¬ (bad s.v 80 136) := fun w => deduce12 s w
  have u20 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u13
  have u21 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u22 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u21
  have u23 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u24 : ¬ (bad s.v 136 206) := fun w => u23 (w.2 204 rfl)
  have u25 : bad s.v 137 206 := Classical.byContradiction (fun w => deduce13 s u12 u5 u11 u9 u10 w u0)
  have u26 : s.v 136 < s.v 206 := Classical.byContradiction (fun w => w (u25.1 136 rfl))
  have u27 : s.v 8 < s.v 206 := Classical.byContradiction (fun w => w (lt_trans u13 u26))
  have u28 : ¬ (bad s.v 206 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u27
  have u29 : ¬ (bad s.v 206 80) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u0
  have u30 : bad s.v 206 136 := Classical.byContradiction (fun w => discard (s.stay 1 0 0 6 rfl 0 (by decide)) u8 u6 u7 u18 u19 u5 u20 u22 u24 u28 u29 w)
  have u31 : ¬ (s.v 136 < s.v 202) := fun w => not_lt_of_ge (le_of_lt (u30.1 202 rfl)) w
  have u32 : ¬ (s.v 81 < s.v 202) := fun w => not_lt_of_ge (le_trans (not_lt.mp u31) (not_lt.mp u1)) w
  have u33 : ¬ (bad s.v 81 202) := fun w => u32 (w.1 81 rfl)
  have u34 : ¬ (bad s.v 136 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u13
  have u35 : ¬ (bad s.v 136 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u21
  have u36 : s.v 8 < s.v 202 := Classical.byContradiction (fun w => w (lt_trans u17 u0))
  have u37 : ¬ (bad s.v 202 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u36
  have u38 : ¬ (bad s.v 202 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u0
  have u39 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u40 : ¬ (bad s.v 202 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u39
  have u41 : bad s.v 136 202 := Classical.byContradiction (fun w => discard (s.stay 4 1 0 2 rfl 0 (by decide)) u2 u4 u3 u15 u16 u33 u34 u35 w u37 u38 u40)
  exact u31 (u41.1 136 rfl)

theorem deduce30 (s : Obstruction) :
    (s.v 136 < s.v 192) → (¬ (s.q = 3)) → False := by
  intro u0 u1
  have u2 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u3 : s.v 80 < s.v 192 := Classical.byContradiction (fun w => w (lt_trans u2 u0))
  have u4 : ¬ (s.q = 1) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.1 w).2.2)) u3
  have u5 : ¬ (s.q = 2) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.1 w).2.2)) u0
  have u6 : s.q = 0 := Classical.byContradiction (fun w => u1 (Or.resolve_left (Or.resolve_left (Or.resolve_left s.up.1 w) u4) u5))
  have u7 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u8 : s.v 8 < s.v 192 := Classical.byContradiction (fun w => w (lt_trans u7 u3))
  exact not_lt_of_ge (le_of_lt ((s.up.2.1 u6).2.2)) u8

theorem deduce31 (s : Obstruction) :
    (s.h 136) → (¬ (bad s.v 82 200)) → (¬ (bad s.v 9 200)) → (¬ (bad s.v 9 82)) → (¬ (bad s.v 9 140)) → (¬ (bad s.v 82 9)) → (¬ (bad s.v 82 140)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : ¬ (barred s.h 140 9) := fun w => w.1 136 rfl u0
  have u8 : ¬ (barred s.h 140 82) := fun w => w.1 136 rfl u0
  have u9 : ¬ (barred s.h 140 200) := fun w => w.1 136 rfl u0
  have u10 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u11 : ¬ (bad s.v 200 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u10
  have u12 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u13 : ¬ (bad s.v 200 82) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u12
  have u14 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u15 : ¬ (bad s.v 200 140) := fun w => not_lt_of_ge (le_of_lt (w.2 136 rfl)) u14
  exact discard (s.stay 1 2 4 0 rfl 2 (by decide)) u3 u4 u2 u5 u6 u1 u7 u8 u9 u11 u13 u15

theorem deduce32 (s : Obstruction) :
    (¬ (s.h 8)) → (¬ (bad s.v 80 206)) → (¬ (bad s.v 138 9)) → (¬ (bad s.v 138 84)) → (¬ (bad s.v 9 84)) → (¬ (bad s.v 9 138)) → (¬ (bad s.v 138 200)) → (¬ (barred s.h 206 136)) → (¬ (bad s.v 9 206)) → (¬ (bad s.v 9 80)) → (¬ (bad s.v 9 200)) → (¬ (bad s.v 9 136)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
  have u12 : ¬ (barred s.h 84 9) := fun w => u0 (w.2 8 rfl)
  have u13 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u14 : ¬ (bad s.v 80 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u13
  have u15 : ¬ (bad s.v 80 136) := fun w => deduce12 s w
  have u16 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u17 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u16
  have u18 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u19 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u18
  have u20 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u21 : ¬ (bad s.v 136 206) := fun w => u20 (w.2 204 rfl)
  have u22 : ¬ (barred s.h 206 9) := fun w => u0 (w.2 8 rfl)
  have u23 : barred s.h 206 80 := Classical.byContradiction (fun w => discard (s.stay 1 0 0 6 rfl 3 (by decide)) u9 u11 u8 u14 u15 u1 u17 u19 u21 u22 w u7)
  have u24 : s.h 80 := Classical.byContradiction (fun w => w (u23.2 80 rfl))
  have u25 : ¬ (barred s.h 84 138) := fun w => w.1 80 rfl u24
  have u26 : ¬ (barred s.h 84 200) := fun w => w.1 80 rfl u24
  have u27 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u28 : ¬ (bad s.v 200 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u27
  have u29 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u30 : ¬ (bad s.v 200 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u29
  have u31 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u32 : ¬ (bad s.v 200 138) := fun w => not_lt_of_ge (le_of_lt (w.2 136 rfl)) u31
  exact discard (s.stay 1 4 2 0 rfl 1 (by decide)) u4 u5 u10 u12 u25 u26 u2 u3 u6 u28 u30 u32

theorem deduce33 (s : Obstruction) :
    (s.h 8) → (¬ (bad s.v 138 200)) → (¬ (bad s.v 138 12)) → (¬ (bad s.v 138 81)) → (¬ (bad s.v 81 200)) → (¬ (bad s.v 81 138)) → (¬ (bad s.v 81 12)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : ¬ (barred s.h 12 81) := fun w => w.1 8 rfl u0
  have u8 : ¬ (barred s.h 12 138) := fun w => w.1 8 rfl u0
  have u9 : ¬ (barred s.h 12 200) := fun w => w.1 8 rfl u0
  have u10 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u11 : ¬ (bad s.v 200 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u10
  have u12 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u13 : ¬ (bad s.v 200 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u12
  have u14 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u15 : ¬ (bad s.v 200 138) := fun w => not_lt_of_ge (le_of_lt (w.2 136 rfl)) u14
  exact discard (s.stay 4 1 2 0 rfl 0 (by decide)) u7 u8 u9 u6 u5 u4 u2 u3 u1 u11 u13 u15

theorem deduce34 (s : Obstruction) :
    (¬ (bad s.v 138 200)) → (¬ (bad s.v 138 9)) → (¬ (bad s.v 9 200)) → (¬ (bad s.v 138 84)) → (¬ (bad s.v 9 84)) → (¬ (bad s.v 9 138)) → (¬ (bad s.v 9 82)) → (¬ (bad s.v 9 204)) → (¬ (bad s.v 82 204)) → (¬ (bad s.v 82 136)) → (¬ (bad s.v 82 9)) → (¬ (bad s.v 9 136)) → (¬ (barred s.h 206 136)) → (¬ (bad s.v 9 206)) → (¬ (bad s.v 9 80)) → (¬ (bad s.v 138 12)) → (¬ (bad s.v 138 81)) → (¬ (bad s.v 81 200)) → (¬ (bad s.v 81 138)) → (¬ (bad s.v 81 12)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19
  have u20 : ¬ (s.h 8) := fun w => deduce33 s w u0 u15 u16 u17 u18 u19
  have u21 : ¬ (barred s.h 84 9) := fun w => u20 (w.2 8 rfl)
  have u22 : bad s.v 80 206 := Classical.byContradiction (fun w => deduce32 s u20 w u1 u3 u4 u5 u0 u12 u13 u14 u2 u11)
  have u23 : s.v 80 < s.v 204 := Classical.byContradiction (fun w => w (u22.2 204 rfl))
  have u24 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u25 : ¬ (bad s.v 136 204) := fun w => u24 (w.1 136 rfl)
  have u26 : barred s.h 204 82 := Classical.byContradiction (fun w => deduce1 s u23 w u25 u6 u7 u20 u9 u8 u10 u11)
  have u27 : s.h 80 := Classical.byContradiction (fun w => w (u26.2 80 rfl))
  have u28 : ¬ (barred s.h 84 200) := fun w => w.1 80 rfl u27
  have u29 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u30 : ¬ (bad s.v 200 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u29
  have u31 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u32 : ¬ (bad s.v 200 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u31
  have u33 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u34 : ¬ (bad s.v 200 138) := fun w => not_lt_of_ge (le_of_lt (w.2 136 rfl)) u33
  have u35 : barred s.h 84 138 := Classical.byContradiction (fun w => discard (s.stay 1 4 2 0 rfl 1 (by decide)) u4 u5 u2 u21 w u28 u1 u3 u0 u30 u32 u34)
  exact u35.1 80 rfl u27

theorem deduce35 (s : Obstruction) :
    (s.v 80 < s.v 204) → (¬ (s.h 8)) → (¬ (bad s.v 9 138)) → (¬ (bad s.v 204 138)) → (¬ (bad s.v 9 80)) → (¬ (bad s.v 9 204)) → (¬ (bad s.v 9 82)) → (¬ (bad s.v 138 9)) → (¬ (bad s.v 82 204)) → (¬ (bad s.v 82 136)) → (¬ (bad s.v 82 9)) → (¬ (bad s.v 9 136)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
  have u12 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u13 : ¬ (bad s.v 136 204) := fun w => u12 (w.1 136 rfl)
  have u14 : barred s.h 204 82 := Classical.byContradiction (fun w => deduce1 s u0 w u13 u6 u5 u1 u9 u8 u10 u11)
  have u15 : s.h 80 := Classical.byContradiction (fun w => w (u14.2 80 rfl))
  have u16 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u17 : s.v 8 < s.v 204 := Classical.byContradiction (fun w => w (lt_trans u16 u0))
  have u18 : ¬ (bad s.v 204 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u17
  have u19 : ¬ (barred s.h 80 9) := fun w => u1 (w.2 8 rfl)
  exact deduce8 s u15 u7 u3 u2 u18 u4 u19 u5

theorem deduce36 (s : Obstruction) :
    (¬ (s.v 139 < s.v 200)) → (¬ (bad s.v 12 200)) → (¬ (bad s.v 139 80)) → (¬ (barred s.h 80 200)) → (¬ (barred s.h 80 139)) → (¬ (bad s.v 12 80)) → (¬ (bad s.v 12 139)) → (¬ (barred s.h 80 12)) → (¬ (bad s.v 200 139)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8
  have u9 : ¬ (bad s.v 139 200) := fun w => u0 (w.1 139 rfl)
  have u10 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u11 : ¬ (bad s.v 200 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u10
  have u12 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u13 : ¬ (bad s.v 200 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u12
  have u14 : bad s.v 139 12 := Classical.byContradiction (fun w => discard (s.stay 4 0 3 0 rfl 1 (by decide)) u5 u6 u1 u7 u4 u3 w u2 u9 u11 u13 u8)
  have u15 : s.v 8 < s.v 139 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp w)) u10)
  exact not_lt_of_ge (le_of_lt (u14.2 8 rfl)) u15

theorem deduce37 (s : Obstruction) :
    (¬ (s.v 12 < s.v 136)) → (¬ (s.v 80 < s.v 137)) → (¬ (bad s.v 139 80)) → (¬ (barred s.h 80 200)) → (¬ (barred s.h 80 12)) → (¬ (bad s.v 200 139)) → (¬ (s.v 0 < s.v 192)) → (¬ (bad s.v 8 204)) → (¬ (barred s.h 80 8)) → (¬ (barred s.h 80 204)) → (¬ (bad s.v 8 80)) → (¬ (bad s.v 139 8)) → (¬ (bad s.v 139 204)) → (¬ (barred s.h 80 139)) → (¬ (s.v 136 < s.v 192)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
  have u15 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u16 : ¬ (s.v 12 < s.v 80) := fun w => u0 (lt_trans w u15)
  have u17 : ¬ (bad s.v 12 80) := fun w => u16 (w.1 12 rfl)
  have u18 : ¬ (s.v 12 < s.v 137) := fun w => not_lt_of_ge (le_trans (not_lt.mp u1) (not_lt.mp u16)) w
  have u19 : ¬ (bad s.v 12 139) := fun w => u18 (w.2 137 rfl)
  have u20 : ¬ (s.v 12 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u14) (not_lt.mp u0)) w
  have u21 : ¬ (bad s.v 12 200) := fun w => u20 (w.2 192 rfl)
  have u22 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u23 : ¬ (bad s.v 204 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u22
  have u24 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u25 : ¬ (bad s.v 204 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u24
  have u26 : s.v 139 < s.v 200 := Classical.byContradiction (fun w => deduce36 s w u21 u2 u3 u13 u17 u19 u4 u5)
  have u27 : ¬ (bad s.v 204 139) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u26
  have u28 : bad s.v 8 139 := Classical.byContradiction (fun w => discard (s.stay 0 0 3 4 rfl 1 (by decide)) u10 w u7 u8 u13 u9 u11 u2 u12 u23 u25 u27)
  have u29 : s.v 8 < s.v 139 := Classical.byContradiction (fun w => w (u28.1 8 rfl))
  have u30 : ¬ (bad s.v 139 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u29
  have u31 : ¬ (bad s.v 200 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u22
  have u32 : ¬ (bad s.v 200 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u24
  have u33 : bad s.v 139 200 := Classical.byContradiction (fun w => discard (s.stay 4 0 3 0 rfl 1 (by decide)) u17 u19 u21 u4 u13 u3 u30 u2 w u31 u32 u5)
  have u34 : s.v 0 < s.v 139 := Classical.byContradiction (fun w => w (u28.1 0 rfl))
  have u35 : ¬ (s.v 139 < s.v 192) := fun w => u6 (lt_trans u34 w)
  exact u35 (u33.2 192 rfl)

theorem deduce38 (s : Obstruction) :
    (¬ (s.v 13 < s.v 200)) → (¬ (bad s.v 136 13)) → (¬ (barred s.h 82 13)) → (¬ (bad s.v 13 136)) → (¬ (bad s.v 136 200)) → (¬ (bad s.v 200 13)) → (¬ (barred s.h 82 136)) → (¬ (barred s.h 82 200)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7
  have u8 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u9 : ¬ (s.v 13 < s.v 80) := fun w => u0 (lt_trans w u8)
  have u10 : ¬ (bad s.v 13 82) := fun w => u9 (w.2 80 rfl)
  have u11 : ¬ (bad s.v 13 200) := fun w => u0 (w.1 13 rfl)
  have u12 : ¬ (bad s.v 200 82) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u8
  have u13 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u14 : ¬ (bad s.v 200 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u13
  have u15 : bad s.v 136 82 := Classical.byContradiction (fun w => discard (s.stay 5 2 0 0 rfl 1 (by decide)) u10 u3 u11 u2 u6 u7 u1 w u4 u5 u12 u14)
  have u16 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  exact not_lt_of_ge (le_of_lt (u15.2 80 rfl)) u16

theorem deduce39 (s : Obstruction) :
    (¬ (s.v 80 < s.v 137)) → (¬ (barred s.h 80 137)) → (¬ (barred s.h 80 206)) → (¬ (barred s.h 80 8)) → (¬ (barred s.h 80 9)) → (¬ (barred s.h 80 136)) → (¬ (bad s.v 9 80)) → (¬ (bad s.v 9 206)) → (¬ (bad s.v 9 136)) → (¬ (bad s.v 13 136)) → (¬ (barred s.h 80 202)) → (¬ (bad s.v 13 202)) → (¬ (barred s.h 80 13)) → (¬ (bad s.v 13 80)) → (¬ (barred s.h 82 13)) → (¬ (barred s.h 82 136)) → (¬ (barred s.h 82 200)) → (¬ (bad s.v 139 80)) → (¬ (barred s.h 80 200)) → (¬ (barred s.h 80 12)) → (¬ (bad s.v 200 139)) → (¬ (s.v 0 < s.v 192)) → (¬ (bad s.v 8 204)) → (¬ (barred s.h 80 204)) → (¬ (bad s.v 139 8)) → (¬ (bad s.v 139 204)) → (¬ (barred s.h 80 139)) → (¬ (s.v 136 < s.v 192)) → (¬ (s.v 0 < s.v 80)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28
  have u29 : ¬ (bad s.v 8 80) := fun w => u28 (w.1 0 rfl)
  have u30 : ¬ (s.v 0 < s.v 137) := fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp u28)) w
  have u31 : ¬ (bad s.v 8 137) := fun w => u30 (w.1 0 rfl)
  have u32 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u33 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u32
  have u34 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u35 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u34
  have u36 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u37 : ¬ (bad s.v 136 206) := fun w => u36 (w.2 204 rfl)
  have u38 : s.v 12 < s.v 136 := Classical.byContradiction (fun w => deduce37 s w u0 u17 u18 u19 u20 u21 u22 u3 u23 u29 u24 u25 u26 u27)
  have u39 : ¬ (bad s.v 136 13) := fun w => not_lt_of_ge (le_of_lt (w.2 12 rfl)) u38
  have u40 : ¬ (bad s.v 136 200) := fun w => u27 (w.2 192 rfl)
  have u41 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u42 : s.v 12 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u38 u41))
  have u43 : ¬ (bad s.v 200 13) := fun w => not_lt_of_ge (le_of_lt (w.2 12 rfl)) u42
  have u44 : s.v 13 < s.v 200 := Classical.byContradiction (fun w => deduce38 s w u39 u14 u9 u40 u43 u15 u16)
  have u45 : ¬ (bad s.v 202 13) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u44
  have u46 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u47 : ¬ (bad s.v 202 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u46
  have u48 : ¬ (bad s.v 202 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u41
  have u49 : bad s.v 136 202 := Classical.byContradiction (fun w => discard (s.stay 5 0 0 2 rfl 1 (by decide)) u13 u9 u11 u12 u5 u10 u39 u35 w u45 u47 u48)
  have u50 : s.v 136 < s.v 202 := Classical.byContradiction (fun w => w (u49.1 136 rfl))
  have u51 : s.v 80 < s.v 202 := Classical.byContradiction (fun w => w (lt_trans u34 u50))
  have u52 : ¬ (bad s.v 206 80) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u51
  have u53 : ¬ (bad s.v 206 136) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u50
  have u54 : bad s.v 206 9 := Classical.byContradiction (fun w => discard (s.stay 1 0 0 6 rfl 1 (by decide)) u6 u8 u7 u4 u5 u2 u33 u35 u37 w u52 u53)
  have u55 : ¬ (s.v 8 < s.v 206) := fun w => not_lt_of_ge (le_of_lt (u54.2 8 rfl)) w
  have u56 : ¬ (bad s.v 8 206) := fun w => u55 (w.1 8 rfl)
  have u57 : ¬ (bad s.v 137 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u32
  have u58 : ¬ (bad s.v 137 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u34
  have u59 : ¬ (s.v 136 < s.v 206) := fun w => u55 (lt_trans u32 w)
  have u60 : ¬ (bad s.v 137 206) := fun w => u59 (w.1 136 rfl)
  have u61 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u62 : s.v 8 < s.v 202 := Classical.byContradiction (fun w => w (lt_trans u61 u51))
  have u63 : ¬ (bad s.v 206 8) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u62
  have u64 : s.v 137 < s.v 202 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u0)) u51)
  have u65 : ¬ (bad s.v 206 137) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u64
  exact discard (s.stay 0 0 1 6 rfl 1 (by decide)) u29 u31 u56 u3 u1 u2 u57 u58 u60 u63 u52 u65

theorem deduce40 (s : Obstruction) :
    (¬ (s.v 10 < s.v 136)) → (¬ (bad s.v 137 200)) → (¬ (bad s.v 137 84)) → (¬ (bad s.v 137 10)) → (¬ (barred s.h 84 200)) → (¬ (barred s.h 84 10)) → (¬ (barred s.h 84 137)) → (¬ (s.v 136 < s.v 192)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7
  have u8 : ¬ (bad s.v 10 137) := fun w => u0 (w.2 136 rfl)
  have u9 : ¬ (s.v 10 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u7) (not_lt.mp u0)) w
  have u10 : ¬ (bad s.v 10 200) := fun w => u9 (w.2 192 rfl)
  have u11 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u12 : ¬ (bad s.v 200 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u11
  have u13 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u14 : ¬ (bad s.v 200 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u13
  have u15 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u16 : ¬ (bad s.v 200 137) := fun w => not_lt_of_ge (le_of_lt (w.2 136 rfl)) u15
  have u17 : bad s.v 10 84 := Classical.byContradiction (fun w => discard (s.stay 2 4 1 0 rfl 1 (by decide)) w u8 u10 u5 u6 u4 u3 u2 u1 u12 u14 u16)
  have u18 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u19 : ¬ (s.v 10 < s.v 80) := fun w => u0 (lt_trans w u18)
  exact u19 (u17.2 80 rfl)

theorem deduce41 (s : Obstruction) :
    (s.v 10 < s.v 136) → (¬ (barred s.h 84 11)) → (¬ (bad s.v 11 136)) → (¬ (bad s.v 136 200)) → (¬ (barred s.h 84 136)) → (¬ (barred s.h 84 200)) → (¬ (barred s.h 80 136)) → (¬ (barred s.h 80 11)) → (¬ (bad s.v 11 80)) → (¬ (bad s.v 11 204)) → (¬ (barred s.h 80 204)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
  have u11 : ¬ (bad s.v 136 11) := fun w => not_lt_of_ge (le_of_lt (w.2 10 rfl)) u0
  have u12 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u13 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u12
  have u14 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u15 : ¬ (bad s.v 136 204) := fun w => u14 (w.1 136 rfl)
  have u16 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u17 : ¬ (bad s.v 204 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u16
  have u18 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u19 : ¬ (bad s.v 204 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u18
  have u20 : bad s.v 204 11 := Classical.byContradiction (fun w => discard (s.stay 3 0 0 4 rfl 1 (by decide)) u8 u2 u9 u7 u6 u10 u11 u13 u15 w u17 u19)
  have u21 : ¬ (s.v 11 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u20.1 200 rfl)) w
  have u22 : ¬ (bad s.v 11 200) := fun w => u21 (w.1 11 rfl)
  have u23 : ¬ (bad s.v 136 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u12
  have u24 : s.v 10 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u0 u18))
  have u25 : ¬ (bad s.v 200 11) := fun w => not_lt_of_ge (le_of_lt (w.2 10 rfl)) u24
  have u26 : ¬ (bad s.v 200 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u16
  have u27 : ¬ (bad s.v 200 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u18
  have u28 : bad s.v 11 84 := Classical.byContradiction (fun w => discard (s.stay 3 4 0 0 rfl 1 (by decide)) w u2 u22 u1 u4 u5 u11 u23 u3 u25 u26 u27)
  have u29 : ¬ (s.v 11 < s.v 80) := fun w => u21 (lt_trans w u16)
  exact u29 (u28.2 80 rfl)

theorem deduce42 (s : Obstruction) :
    (¬ (s.v 136 < s.v 201)) → (¬ (bad s.v 136 14)) → (¬ (barred s.h 80 136)) → (¬ (barred s.h 80 14)) → (¬ (bad s.v 201 14)) → (¬ (barred s.h 80 201)) → (¬ (s.v 10 < s.v 136)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u8 : ¬ (s.v 10 < s.v 80) := fun w => u6 (lt_trans w u7)
  have u9 : ¬ (bad s.v 14 80) := fun w => u8 (w.1 10 rfl)
  have u10 : ¬ (bad s.v 14 136) := fun w => u6 (w.1 10 rfl)
  have u11 : ¬ (s.v 10 < s.v 201) := fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp u6)) w
  have u12 : ¬ (bad s.v 14 201) := fun w => u11 (w.1 10 rfl)
  have u13 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u7
  have u14 : ¬ (bad s.v 136 201) := fun w => u0 (w.1 136 rfl)
  have u15 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u16 : ¬ (bad s.v 201 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u15
  have u17 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u18 : ¬ (bad s.v 201 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u17
  exact discard (s.stay 6 0 0 1 rfl 1 (by decide)) u9 u10 u12 u3 u2 u5 u1 u13 u14 u4 u16 u18

theorem deduce43 (s : Obstruction) :
    (¬ (s.v 141 < s.v 200)) → (¬ (bad s.v 141 80)) → (¬ (barred s.h 80 10)) → (¬ (barred s.h 80 200)) → (¬ (bad s.v 10 200)) → (¬ (bad s.v 10 80)) → (¬ (bad s.v 200 141)) → (¬ (bad s.v 10 141)) → (¬ (barred s.h 80 141)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8
  have u9 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u10 : s.v 8 < s.v 141 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp w)) u9)
  have u11 : ¬ (bad s.v 141 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u10
  have u12 : ¬ (bad s.v 141 200) := fun w => u0 (w.1 141 rfl)
  have u13 : ¬ (bad s.v 200 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u9
  have u14 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u15 : ¬ (bad s.v 200 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u14
  exact discard (s.stay 2 0 5 0 rfl 1 (by decide)) u5 u7 u4 u2 u8 u3 u11 u1 u12 u13 u15 u6

theorem deduce44 (s : Obstruction) :
    (bad s.v 8 141) → (¬ (bad s.v 141 80)) → (¬ (barred s.h 80 10)) → (¬ (barred s.h 80 200)) → (¬ (bad s.v 10 200)) → (¬ (bad s.v 10 80)) → (¬ (bad s.v 200 141)) → (¬ (bad s.v 10 141)) → (¬ (barred s.h 80 141)) → (¬ (s.v 0 < s.v 192)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
  have u10 : s.v 8 < s.v 141 := Classical.byContradiction (fun w => w (u0.1 8 rfl))
  have u11 : ¬ (bad s.v 141 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u10
  have u12 : s.v 0 < s.v 141 := Classical.byContradiction (fun w => w (u0.1 0 rfl))
  have u13 : ¬ (s.v 141 < s.v 192) := fun w => u9 (lt_trans u12 w)
  have u14 : ¬ (bad s.v 141 200) := fun w => u13 (w.2 192 rfl)
  have u15 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u16 : ¬ (bad s.v 200 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u15
  have u17 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u18 : ¬ (bad s.v 200 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u17
  exact discard (s.stay 2 0 5 0 rfl 1 (by decide)) u5 u7 u4 u2 u8 u3 u11 u1 u14 u16 u18 u6

theorem deduce45 (s : Obstruction) :
    (¬ (s.v 137 < s.v 202)) → (¬ (barred s.h 80 202)) → (¬ (bad s.v 202 141)) → (¬ (bad s.v 141 8)) → (¬ (bad s.v 141 80)) → (¬ (bad s.v 8 80)) → (¬ (barred s.h 80 8)) → (¬ (bad s.v 8 141)) → (¬ (barred s.h 80 141)) → (¬ (s.v 0 < s.v 137)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
  have u10 : ¬ (bad s.v 141 202) := fun w => u0 (w.1 137 rfl)
  have u11 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u12 : ¬ (bad s.v 202 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u11
  have u13 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u14 : ¬ (bad s.v 202 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u13
  have u15 : bad s.v 8 202 := Classical.byContradiction (fun w => discard (s.stay 0 0 5 2 rfl 1 (by decide)) u5 u7 w u6 u8 u1 u3 u4 u10 u12 u14 u2)
  have u16 : ¬ (s.v 0 < s.v 202) := fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp u9)) w
  exact u16 (u15.1 0 rfl)

theorem deduce46 (s : Obstruction) :
    (¬ (s.h 8)) → (¬ (s.v 0 < s.v 192)) → (¬ (bad s.v 9 206)) → (¬ (bad s.v 9 136)) → (¬ (bad s.v 9 84)) → (¬ (bad s.v 9 80)) → (¬ (s.v 136 < s.v 192)) → (¬ (bad s.v 11 136)) → (¬ (bad s.v 11 80)) → (¬ (bad s.v 11 204)) → (¬ (bad s.v 13 136)) → (¬ (bad s.v 13 80)) → (¬ (bad s.v 200 139)) → (¬ (bad s.v 8 204)) → (¬ (s.v 0 < s.v 80)) → (¬ (bad s.v 9 138)) → (¬ (bad s.v 204 138)) → (¬ (bad s.v 9 204)) → (¬ (barred s.h 206 136)) → (s.v 80 < s.v 138) → (¬ (bad s.v 9 82)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20
  have u21 : ¬ (bad s.v 8 80) := fun w => u14 (w.1 0 rfl)
  have u22 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u23 : ¬ (bad s.v 80 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u22
  have u24 : ¬ (bad s.v 80 136) := fun w => deduce12 s w
  have u25 : s.v 8 < s.v 138 := Classical.byContradiction (fun w => w (lt_trans u22 u19))
  have u26 : ¬ (bad s.v 138 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u25
  have u27 : ¬ (s.p = 1) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 w).2.1)) u19
  have u28 : s.p = 2 := Classical.byContradiction (fun w => w (Or.resolve_left s.down.1 u27))
  have u29 : ¬ (s.v 82 < s.v 136) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.2 u28).2.1)) w
  have u30 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u31 : ¬ (s.v 82 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u30) (not_lt.mp u29)) w
  have u32 : ¬ (bad s.v 82 204) := fun w => u31 (w.1 82 rfl)
  have u33 : ¬ (bad s.v 82 136) := fun w => u29 (w.1 82 rfl)
  have u34 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u35 : s.v 8 < s.v 82 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u29) (not_lt.mp w)) u34)
  have u36 : ¬ (bad s.v 82 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u35
  have u37 : ¬ (s.v 80 < s.v 204) := fun w => deduce35 s w u0 u15 u16 u5 u17 u20 u26 u32 u33 u36 u3
  have u38 : ¬ (bad s.v 80 206) := fun w => u37 (w.2 204 rfl)
  have u39 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u34
  have u40 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u41 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u40
  have u42 : ¬ (bad s.v 136 206) := fun w => u30 (w.2 204 rfl)
  have u43 : ¬ (barred s.h 206 9) := fun w => u0 (w.2 8 rfl)
  have u44 : barred s.h 206 80 := Classical.byContradiction (fun w => discard (s.stay 1 0 0 6 rfl 3 (by decide)) u5 u3 u2 u23 u24 u38 u39 u41 u42 u43 w u18)
  have u45 : s.h 80 := Classical.byContradiction (fun w => w (u44.2 80 rfl))
  have u46 : ¬ (barred s.h 84 11) := fun w => w.1 80 rfl u45
  have u47 : ¬ (bad s.v 136 200) := fun w => u6 (w.2 192 rfl)
  have u48 : ¬ (barred s.h 84 136) := fun w => w.1 80 rfl u45
  have u49 : ¬ (barred s.h 84 200) := fun w => w.1 80 rfl u45
  have u50 : ¬ (barred s.h 80 136) := fun w => w.1 80 rfl u45
  have u51 : ¬ (barred s.h 80 11) := fun w => w.1 80 rfl u45
  have u52 : ¬ (barred s.h 80 204) := fun w => w.1 80 rfl u45
  have u53 : ¬ (s.v 10 < s.v 136) := fun w => deduce41 s w u46 u7 u47 u48 u49 u50 u51 u8 u9 u52
  have u54 : ¬ (barred s.h 80 137) := fun w => w.1 80 rfl u45
  have u55 : ¬ (barred s.h 80 206) := fun w => w.1 80 rfl u45
  have u56 : ¬ (barred s.h 80 8) := fun w => u0 (w.2 8 rfl)
  have u57 : ¬ (barred s.h 80 9) := fun w => u0 (w.2 8 rfl)
  have u58 : ¬ (barred s.h 80 202) := fun w => w.1 80 rfl u45
  have u59 : ¬ (s.v 9 < s.v 202) := fun w => deduce11 s u45 w u5 u2 u57 u15 u16 u17
  have u60 : ¬ (bad s.v 13 202) := fun w => u59 (w.1 9 rfl)
  have u61 : ¬ (barred s.h 80 13) := fun w => w.1 80 rfl u45
  have u62 : ¬ (barred s.h 82 13) := fun w => w.1 80 rfl u45
  have u63 : ¬ (barred s.h 82 136) := fun w => w.1 80 rfl u45
  have u64 : ¬ (barred s.h 82 200) := fun w => w.1 80 rfl u45
  have u65 : ¬ (bad s.v 139 80) := fun w => not_lt_of_ge (le_of_lt (w.1 138 rfl)) u19
  have u66 : ¬ (barred s.h 80 200) := fun w => w.1 80 rfl u45
  have u67 : ¬ (barred s.h 80 12) := fun w => u0 (w.2 8 rfl)
  have u68 : ¬ (bad s.v 139 8) := fun w => not_lt_of_ge (le_of_lt (w.1 138 rfl)) u25
  have u69 : ¬ (s.v 138 < s.v 204) := fun w => u37 (lt_trans u19 w)
  have u70 : ¬ (bad s.v 139 204) := fun w => u69 (w.1 138 rfl)
  have u71 : ¬ (barred s.h 80 139) := fun w => w.1 80 rfl u45
  have u72 : s.v 80 < s.v 137 := Classical.byContradiction (fun w => deduce39 s w u54 u55 u56 u57 u50 u5 u2 u3 u10 u58 u60 u61 u11 u62 u63 u64 u65 u66 u67 u12 u1 u13 u52 u68 u70 u71 u6 u14)
  have u73 : ¬ (bad s.v 137 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u72
  have u74 : s.v 8 < s.v 137 := Classical.byContradiction (fun w => w (lt_trans u22 u72))
  have u75 : ¬ (bad s.v 137 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u74
  have u76 : ¬ (barred s.h 84 10) := fun w => u0 (w.2 8 rfl)
  have u77 : ¬ (barred s.h 84 137) := fun w => w.1 80 rfl u45
  have u78 : bad s.v 137 200 := Classical.byContradiction (fun w => deduce40 s u53 w u73 u75 u49 u76 u77 u6)
  have u79 : s.v 137 < s.v 192 := Classical.byContradiction (fun w => w (u78.2 192 rfl))
  have u80 : ¬ (s.v 0 < s.v 137) := fun w => u1 (lt_trans w u79)
  have u81 : ¬ (bad s.v 8 137) := fun w => u80 (w.1 0 rfl)
  have u82 : ¬ (bad s.v 141 80) := fun w => not_lt_of_ge (le_of_lt (w.1 137 rfl)) u72
  have u83 : ¬ (barred s.h 80 10) := fun w => u0 (w.2 8 rfl)
  have u84 : ¬ (s.v 10 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u6) (not_lt.mp u53)) w
  have u85 : ¬ (bad s.v 10 200) := fun w => u84 (w.2 192 rfl)
  have u86 : ¬ (s.v 10 < s.v 80) := fun w => u53 (lt_trans w u40)
  have u87 : ¬ (bad s.v 10 80) := fun w => u86 (w.1 10 rfl)
  have u88 : s.v 137 < s.v 200 := Classical.byContradiction (fun w => w (u78.1 137 rfl))
  have u89 : ¬ (bad s.v 200 141) := fun w => not_lt_of_ge (le_of_lt (w.2 137 rfl)) u88
  have u90 : ¬ (bad s.v 10 137) := fun w => u53 (w.2 136 rfl)
  have u91 : ¬ (s.v 10 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u30) (not_lt.mp u53)) w
  have u92 : ¬ (bad s.v 10 204) := fun w => u91 (w.1 10 rfl)
  have u93 : ¬ (bad s.v 137 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u40
  have u94 : ¬ (bad s.v 137 204) := fun w => u30 (w.1 136 rfl)
  have u95 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u96 : ¬ (bad s.v 204 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u95
  have u97 : ¬ (bad s.v 204 137) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u88
  have u98 : bad s.v 204 10 := Classical.byContradiction (fun w => discard (s.stay 2 0 1 4 rfl 1 (by decide)) u87 u90 u92 u83 u54 u52 u75 u93 u94 w u96 u97)
  have u99 : ¬ (s.v 10 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u98.1 200 rfl)) w
  have u100 : ¬ (s.v 10 < s.v 137) := fun w => u99 (lt_trans w u88)
  have u101 : ¬ (bad s.v 10 141) := fun w => u100 (w.2 137 rfl)
  have u102 : ¬ (barred s.h 80 141) := fun w => w.1 80 rfl u45
  have u103 : s.v 141 < s.v 200 := Classical.byContradiction (fun w => deduce43 s w u82 u83 u66 u85 u87 u89 u101 u102)
  have u104 : ¬ (bad s.v 202 141) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u103
  have u105 : ¬ (bad s.v 141 8) := fun w => not_lt_of_ge (le_of_lt (w.1 137 rfl)) u74
  have u106 : ¬ (bad s.v 8 141) := fun w => deduce44 s w u82 u83 u66 u85 u87 u89 u101 u102 u1
  have u107 : s.v 137 < s.v 202 := Classical.byContradiction (fun w => deduce45 s w u58 u104 u105 u82 u21 u56 u106 u102 u80)
  have u108 : s.v 80 < s.v 202 := Classical.byContradiction (fun w => w (lt_trans u72 u107))
  have u109 : ¬ (bad s.v 206 80) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u108
  have u110 : ¬ (bad s.v 9 202) := fun w => u59 (w.1 9 rfl)
  have u111 : ¬ (barred s.h 84 9) := fun w => u0 (w.2 8 rfl)
  have u112 : ¬ (barred s.h 84 202) := fun w => w.1 80 rfl u45
  have u113 : ¬ (bad s.v 136 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u40
  have u114 : s.v 8 < s.v 202 := Classical.byContradiction (fun w => w (lt_trans u22 u108))
  have u115 : ¬ (bad s.v 202 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u114
  have u116 : ¬ (bad s.v 202 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u108
  have u117 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u118 : ¬ (bad s.v 202 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u117
  have u119 : bad s.v 136 202 := Classical.byContradiction (fun w => discard (s.stay 1 4 0 2 rfl 1 (by decide)) u4 u3 u110 u111 u48 u112 u39 u113 w u115 u116 u118)
  have u120 : s.v 136 < s.v 202 := Classical.byContradiction (fun w => w (u119.1 136 rfl))
  have u121 : ¬ (bad s.v 206 136) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u120
  have u122 : bad s.v 206 9 := Classical.byContradiction (fun w => discard (s.stay 1 0 0 6 rfl 1 (by decide)) u5 u3 u2 u57 u50 u55 u39 u41 u42 w u109 u121)
  have u123 : ¬ (s.v 8 < s.v 206) := fun w => not_lt_of_ge (le_of_lt (u122.2 8 rfl)) w
  have u124 : ¬ (bad s.v 8 206) := fun w => u123 (w.1 8 rfl)
  have u125 : ¬ (bad s.v 137 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u34
  have u126 : ¬ (s.v 136 < s.v 206) := fun w => u123 (lt_trans u34 w)
  have u127 : ¬ (bad s.v 137 206) := fun w => u126 (w.1 136 rfl)
  have u128 : ¬ (bad s.v 206 8) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u114
  have u129 : ¬ (bad s.v 206 137) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u107
  exact discard (s.stay 0 0 1 6 rfl 1 (by decide)) u21 u81 u124 u56 u54 u55 u125 u93 u127 u128 u109 u129

theorem deduce47 (s : Obstruction) :
    (s.v 80 < s.v 137) → (¬ (bad s.v 80 137)) → (¬ (barred s.h 12 81)) → (¬ (barred s.h 12 202)) → (¬ (s.v 81 < s.v 136)) → (¬ (barred s.h 9 80)) → (¬ (barred s.h 9 136)) → (¬ (barred s.h 9 206)) → (¬ (barred s.h 8 137)) → (¬ (barred s.h 12 136)) → (¬ (barred s.h 8 80)) → (¬ (barred s.h 8 206)) → (¬ (barred s.h 8 204)) → (¬ (bad s.v 82 137)) → (¬ (bad s.v 82 204)) → (¬ (barred s.h 8 82)) → (¬ (bad s.v 204 137)) → (s.v 137 < s.v 202) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17
  have u18 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u19 : s.v 8 < s.v 81 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u4) (not_lt.mp w)) u18)
  have u20 : ¬ (bad s.v 81 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u19
  have u21 : ¬ (bad s.v 81 136) := fun w => u4 (w.1 81 rfl)
  have u22 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u23 : ¬ (bad s.v 80 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u22
  have u24 : ¬ (bad s.v 80 136) := fun w => deduce12 s w
  have u25 : ¬ (bad s.v 82 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u22
  have u26 : ¬ (bad s.v 137 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u18
  have u27 : ¬ (bad s.v 137 82) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u0
  have u28 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u29 : ¬ (bad s.v 137 204) := fun w => u28 (w.1 136 rfl)
  have u30 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u31 : ¬ (bad s.v 204 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u30
  have u32 : bad s.v 204 82 := Classical.byContradiction (fun w => discard (s.stay 0 2 1 4 rfl 0 (by decide)) u15 u8 u12 u25 u13 u14 u26 u27 u29 u31 w u16)
  have u33 : ¬ (s.v 80 < s.v 204) := fun w => not_lt_of_ge (le_of_lt (u32.2 80 rfl)) w
  have u34 : ¬ (bad s.v 80 206) := fun w => u33 (w.2 204 rfl)
  have u35 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u18
  have u36 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u37 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u36
  have u38 : ¬ (bad s.v 136 206) := fun w => u28 (w.2 204 rfl)
  have u39 : ¬ (bad s.v 80 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u22
  have u40 : ¬ (bad s.v 137 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u36
  have u41 : s.v 80 < s.v 202 := Classical.byContradiction (fun w => w (lt_trans u0 u17))
  have u42 : s.v 8 < s.v 202 := Classical.byContradiction (fun w => w (lt_trans u22 u41))
  have u43 : ¬ (bad s.v 206 8) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u42
  have u44 : ¬ (bad s.v 206 80) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u41
  have u45 : ¬ (bad s.v 206 137) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u17
  have u46 : bad s.v 137 206 := Classical.byContradiction (fun w => discard (s.stay 0 0 1 6 rfl 0 (by decide)) u10 u8 u11 u39 u1 u34 u26 u40 w u43 u44 u45)
  have u47 : s.v 136 < s.v 206 := Classical.byContradiction (fun w => w (u46.1 136 rfl))
  have u48 : s.v 8 < s.v 206 := Classical.byContradiction (fun w => w (lt_trans u18 u47))
  have u49 : ¬ (bad s.v 206 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u48
  have u50 : bad s.v 206 136 := Classical.byContradiction (fun w => discard (s.stay 1 0 0 6 rfl 0 (by decide)) u5 u6 u7 u23 u24 u34 u35 u37 u38 u49 u44 w)
  have u51 : ¬ (s.v 136 < s.v 202) := fun w => not_lt_of_ge (le_of_lt (u50.1 202 rfl)) w
  have u52 : ¬ (s.v 81 < s.v 202) := fun w => not_lt_of_ge (le_trans (not_lt.mp u51) (not_lt.mp u4)) w
  have u53 : ¬ (bad s.v 81 202) := fun w => u52 (w.1 81 rfl)
  have u54 : ¬ (bad s.v 136 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u18
  have u55 : ¬ (bad s.v 136 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u36
  have u56 : ¬ (bad s.v 202 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u42
  have u57 : ¬ (bad s.v 202 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u41
  have u58 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u59 : ¬ (bad s.v 202 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u58
  have u60 : bad s.v 136 202 := Classical.byContradiction (fun w => discard (s.stay 4 1 0 2 rfl 0 (by decide)) u2 u9 u3 u20 u21 u53 u54 u55 w u56 u57 u59)
  exact u51 (u60.1 136 rfl)

theorem deduce48 (s : Obstruction) :
    (s.v 80 < s.v 204) → (¬ (barred s.h 9 136)) → (¬ (bad s.v 82 136)) → (¬ (barred s.h 9 204)) → (¬ (bad s.v 82 204)) → (¬ (bad s.v 82 9)) → (¬ (barred s.h 9 82)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u8 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u7
  have u9 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u10 : ¬ (bad s.v 136 82) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u9
  have u11 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u12 : ¬ (bad s.v 136 204) := fun w => u11 (w.1 136 rfl)
  have u13 : ¬ (bad s.v 204 82) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u0
  have u14 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u15 : ¬ (bad s.v 204 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u14
  have u16 : bad s.v 204 9 := Classical.byContradiction (fun w => discard (s.stay 1 2 0 4 rfl 0 (by decide)) u6 u1 u3 u5 u2 u4 u8 u10 u12 w u13 u15)
  have u17 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u18 : s.v 8 < s.v 204 := Classical.byContradiction (fun w => w (lt_trans u17 u0))
  exact not_lt_of_ge (le_of_lt (u16.2 8 rfl)) u18

theorem deduce49 (s : Obstruction) :
    (¬ (bad s.v 136 85)) → (¬ (bad s.v 200 85)) → (¬ (barred s.h 10 200)) → (¬ (barred s.h 10 85)) → (¬ (bad s.v 136 200)) → (¬ (barred s.h 10 136)) → (¬ (barred s.h 8 85)) → (¬ (s.v 81 < s.v 136)) → (¬ (barred s.h 8 202)) → (¬ (s.v 136 < s.v 202)) → (¬ (barred s.h 8 136)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
  have u11 : bad s.v 202 85 := Classical.byContradiction (fun w => deduce22 s u7 w u6 u0 u8 u9 u10)
  have u12 : ¬ (s.v 85 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u11.1 200 rfl)) w
  have u13 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u14 : s.v 8 < s.v 85 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u12) (not_lt.mp w)) u13)
  have u15 : ¬ (bad s.v 85 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u14
  have u16 : ¬ (bad s.v 85 136) := fun w => u7 (w.1 81 rfl)
  have u17 : ¬ (bad s.v 85 200) := fun w => u12 (w.1 85 rfl)
  have u18 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u19 : ¬ (bad s.v 136 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u18
  have u20 : ¬ (bad s.v 200 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u13
  have u21 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u22 : ¬ (bad s.v 200 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u21
  exact discard (s.stay 2 5 0 0 rfl 0 (by decide)) u3 u5 u2 u15 u16 u17 u19 u0 u4 u20 u1 u22

theorem deduce50 (s : Obstruction) :
    (¬ (s.v 80 < s.v 137)) → (¬ (bad s.v 139 8)) → (¬ (barred s.h 8 139)) → (¬ (barred s.h 8 84)) → (¬ (barred s.h 8 200)) → (s.v 138 < s.v 192) → (¬ (s.v 136 < s.v 192)) → (¬ (barred s.h 10 200)) → (¬ (barred s.h 10 85)) → (¬ (barred s.h 10 136)) → (¬ (barred s.h 8 85)) → (¬ (s.v 81 < s.v 136)) → (¬ (barred s.h 8 202)) → (¬ (barred s.h 8 136)) → (s.v 138 < s.v 200) → (¬ (barred s.h 8 204)) → (¬ (bad s.v 139 204)) → (¬ (bad s.v 80 204)) → (¬ (barred s.h 8 80)) → (¬ (bad s.v 139 80)) → (¬ (barred s.h 12 81)) → (¬ (barred s.h 9 80)) → (¬ (bad s.v 80 206)) → (¬ (barred s.h 12 202)) → (¬ (barred s.h 12 136)) → (¬ (barred s.h 9 136)) → (¬ (barred s.h 8 206)) → (¬ (barred s.h 8 137)) → (¬ (barred s.h 9 206)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28
  have u29 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u30 : ¬ (bad s.v 80 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u29
  have u31 : ¬ (bad s.v 80 139) := fun w => u0 (w.2 137 rfl)
  have u32 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u33 : ¬ (bad s.v 204 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u32
  have u34 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u35 : ¬ (bad s.v 204 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u34
  have u36 : bad s.v 204 139 := Classical.byContradiction (fun w => discard (s.stay 0 0 3 4 rfl 0 (by decide)) u18 u2 u15 u30 u31 u17 u1 u19 u16 u33 u35 w)
  have u37 : ¬ (s.v 139 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u36.1 200 rfl)) w
  have u38 : ¬ (bad s.v 200 139) := fun w => not_lt_of_ge (le_of_lt (w.2 138 rfl)) u14
  have u39 : ¬ (bad s.v 139 200) := fun w => u37 (w.1 139 rfl)
  have u40 : s.v 80 < s.v 139 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u37) (not_lt.mp w)) u34)
  have u41 : ¬ (bad s.v 139 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u40
  have u42 : s.v 84 < s.v 200 := Classical.byContradiction (fun w => deduce17 s w u4 u3 u2 u39 u1 u41 u14)
  have u43 : ¬ (bad s.v 200 85) := fun w => not_lt_of_ge (le_of_lt (w.2 84 rfl)) u42
  have u44 : ¬ (bad s.v 136 200) := fun w => u6 (w.2 192 rfl)
  have u45 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u46 : ¬ (s.v 80 < s.v 202) := fun w => deduce29 s w u11 u20 u23 u24 u22 u25 u28 u21 u18 u26 u27 u0
  have u47 : ¬ (s.v 136 < s.v 202) := fun w => u46 (lt_trans u45 w)
  have u48 : bad s.v 136 85 := Classical.byContradiction (fun w => deduce49 s w u43 u7 u8 u44 u9 u10 u11 u12 u47 u13)
  have u49 : ¬ (s.v 84 < s.v 136) := fun w => not_lt_of_ge (le_of_lt (u48.2 84 rfl)) w
  have u50 : ¬ (s.v 84 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u6) (not_lt.mp u49)) w
  have u51 : ¬ (bad s.v 84 200) := fun w => u50 (w.2 192 rfl)
  have u52 : bad s.v 84 139 := Classical.byContradiction (fun w => deduce21 s u37 u1 u38 u3 u2 u51 w u4)
  have u53 : ¬ (s.v 84 < s.v 138) := fun w => u50 (lt_trans w u5)
  exact u53 (u52.2 138 rfl)

theorem deduce51 (s : Obstruction) :
    (s.v 84 < s.v 138) → (¬ (barred s.h 10 200)) → (¬ (barred s.h 10 85)) → (¬ (barred s.h 10 136)) → (¬ (barred s.h 8 85)) → (¬ (s.v 81 < s.v 136)) → (¬ (barred s.h 8 202)) → (¬ (s.v 136 < s.v 202)) → (¬ (barred s.h 8 136)) → (¬ (s.v 136 < s.v 192)) → (s.v 138 < s.v 200) → (s.v 138 < s.v 192) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
  have u12 : s.v 84 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u0 u10))
  have u13 : ¬ (bad s.v 200 85) := fun w => not_lt_of_ge (le_of_lt (w.2 84 rfl)) u12
  have u14 : ¬ (bad s.v 136 200) := fun w => u9 (w.2 192 rfl)
  have u15 : bad s.v 136 85 := Classical.byContradiction (fun w => deduce49 s w u13 u1 u2 u14 u3 u4 u5 u6 u7 u8)
  have u16 : s.v 84 < s.v 192 := Classical.byContradiction (fun w => w (lt_trans u0 u11))
  have u17 : s.v 84 < s.v 136 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u9) (not_lt.mp w)) u16)
  exact not_lt_of_ge (le_of_lt (u15.2 84 rfl)) u17

theorem deduce52 (s : Obstruction) :
    (s.v 84 < s.v 200) → (¬ (barred s.h 8 202)) → (¬ (bad s.v 137 84)) → (¬ (bad s.v 84 202)) → (¬ (barred s.h 8 137)) → (¬ (barred s.h 8 84)) → (¬ (bad s.v 137 202)) → (¬ (bad s.v 202 137)) → (¬ (barred s.h 10 200)) → (¬ (barred s.h 10 85)) → (¬ (bad s.v 136 200)) → (¬ (barred s.h 10 136)) → (¬ (barred s.h 8 85)) → (¬ (s.v 81 < s.v 136)) → (¬ (s.v 136 < s.v 202)) → (¬ (barred s.h 8 136)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
  have u16 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u17 : ¬ (bad s.v 84 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u16
  have u18 : ¬ (bad s.v 200 85) := fun w => not_lt_of_ge (le_of_lt (w.2 84 rfl)) u0
  have u19 : bad s.v 136 85 := Classical.byContradiction (fun w => deduce49 s w u18 u8 u9 u10 u11 u12 u13 u1 u14 u15)
  have u20 : ¬ (s.v 84 < s.v 136) := fun w => not_lt_of_ge (le_of_lt (u19.2 84 rfl)) w
  have u21 : ¬ (bad s.v 84 137) := fun w => u20 (w.2 136 rfl)
  have u22 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u23 : ¬ (bad s.v 137 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u22
  have u24 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u25 : ¬ (bad s.v 202 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u24
  have u26 : ¬ (bad s.v 202 84) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u0
  exact discard (s.stay 0 4 1 2 rfl 0 (by decide)) u5 u4 u1 u17 u21 u3 u23 u2 u6 u25 u26 u7

theorem deduce53 (s : Obstruction) :
    (s.v 80 < s.v 138) → (¬ (s.v 81 < s.v 136)) → (¬ (s.q = 3)) → (¬ (bad s.v 9 206)) → (¬ (bad s.v 9 136)) → (¬ (bad s.v 9 84)) → (¬ (bad s.v 9 80)) → (¬ (bad s.v 11 136)) → (¬ (bad s.v 11 80)) → (¬ (bad s.v 11 204)) → (¬ (bad s.v 13 136)) → (¬ (bad s.v 13 80)) → (¬ (bad s.v 9 138)) → (¬ (bad s.v 9 204)) → (¬ (bad s.v 9 82)) → (¬ (bad s.v 9 200)) → (¬ (bad s.v 9 140)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
  have u17 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u18 : s.v 8 < s.v 138 := Classical.byContradiction (fun w => w (lt_trans u17 u0))
  have u19 : ¬ (bad s.v 138 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u18
  have u20 : ¬ (bad s.v 138 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u0
  have u21 : ¬ (s.p = 1) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 w).2.1)) u0
  have u22 : s.p = 2 := Classical.byContradiction (fun w => w (Or.resolve_left s.down.1 u21))
  have u23 : ¬ (s.v 82 < s.v 136) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.2 u22).2.1)) w
  have u24 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u25 : ¬ (s.v 82 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u24) (not_lt.mp u23)) w
  have u26 : ¬ (bad s.v 82 204) := fun w => u25 (w.1 82 rfl)
  have u27 : ¬ (bad s.v 82 136) := fun w => u23 (w.1 82 rfl)
  have u28 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u29 : s.v 8 < s.v 82 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u23) (not_lt.mp w)) u28)
  have u30 : ¬ (bad s.v 82 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u29
  have u31 : ¬ (s.v 136 < s.v 192) := fun w => deduce30 s w u2
  have u32 : ¬ (s.v 82 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u31) (not_lt.mp u23)) w
  have u33 : ¬ (bad s.v 82 200) := fun w => u32 (w.2 192 rfl)
  have u34 : ¬ (bad s.v 82 140) := fun w => u23 (w.2 136 rfl)
  have u35 : ¬ (s.h 136) := fun w => deduce31 s w u33 u15 u14 u16 u30 u34
  have u36 : ¬ (barred s.h 206 136) := fun w => u35 (w.2 136 rfl)
  have u37 : ¬ (bad s.v 138 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u18
  have u38 : ¬ (bad s.v 138 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u0
  have u39 : ¬ (s.v 81 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u31) (not_lt.mp u1)) w
  have u40 : ¬ (bad s.v 81 200) := fun w => u39 (w.2 192 rfl)
  have u41 : ¬ (bad s.v 81 138) := fun w => u1 (w.2 136 rfl)
  have u42 : s.v 8 < s.v 81 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u1) (not_lt.mp w)) u28)
  have u43 : ¬ (bad s.v 81 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u42
  have u44 : bad s.v 138 200 := Classical.byContradiction (fun w => deduce34 s w u19 u15 u20 u5 u12 u14 u13 u26 u27 u30 u4 u36 u3 u6 u37 u38 u40 u41 u43)
  have u45 : s.v 138 < s.v 192 := Classical.byContradiction (fun w => w (u44.2 192 rfl))
  have u46 : s.v 80 < s.v 192 := Classical.byContradiction (fun w => w (lt_trans u0 u45))
  have u47 : s.v 8 < s.v 192 := Classical.byContradiction (fun w => w (lt_trans u17 u46))
  have u48 : ¬ (s.q = 0) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.1 w).2.2)) u47
  have u49 : ¬ (s.q = 1) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.1 w).2.2)) u46
  have u50 : s.q = 2 := Classical.byContradiction (fun w => u2 (Or.resolve_left (Or.resolve_left (Or.resolve_left s.up.1 u48) u49) w))
  have u51 : ¬ (s.v 0 < s.v 136) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.1 u50).1)) w
  have u52 : ¬ (s.v 0 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u31) (not_lt.mp u51)) w
  have u53 : s.v 138 < s.v 200 := Classical.byContradiction (fun w => w (u44.1 138 rfl))
  have u54 : ¬ (bad s.v 200 139) := fun w => not_lt_of_ge (le_of_lt (w.2 138 rfl)) u53
  have u55 : ¬ (s.v 0 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u24) (not_lt.mp u51)) w
  have u56 : ¬ (bad s.v 8 204) := fun w => u55 (w.1 0 rfl)
  have u57 : ¬ (s.v 0 < s.v 80) := fun w => deduce2 s w u48
  have u58 : ¬ (bad s.v 204 138) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u53
  have u59 : s.h 8 := Classical.byContradiction (fun w => deduce46 s w u52 u3 u4 u5 u6 u31 u7 u8 u9 u10 u11 u54 u56 u57 u12 u58 u13 u36 u0 u14)
  have u60 : ¬ (barred s.h 8 202) := fun w => w.1 8 rfl u59
  have u61 : ¬ (bad s.v 139 8) := fun w => not_lt_of_ge (le_of_lt (w.1 138 rfl)) u18
  have u62 : ¬ (barred s.h 8 139) := fun w => w.1 8 rfl u59
  have u63 : ¬ (barred s.h 8 84) := fun w => w.1 8 rfl u59
  have u64 : ¬ (barred s.h 8 200) := fun w => w.1 8 rfl u59
  have u65 : ¬ (barred s.h 10 200) := fun w => w.1 8 rfl u59
  have u66 : ¬ (barred s.h 10 85) := fun w => w.1 8 rfl u59
  have u67 : ¬ (barred s.h 10 136) := fun w => w.1 8 rfl u59
  have u68 : ¬ (barred s.h 8 85) := fun w => w.1 8 rfl u59
  have u69 : ¬ (barred s.h 8 136) := fun w => w.1 8 rfl u59
  have u70 : ¬ (barred s.h 8 204) := fun w => w.1 8 rfl u59
  have u71 : ¬ (barred s.h 9 136) := fun w => w.1 8 rfl u59
  have u72 : ¬ (barred s.h 9 204) := fun w => w.1 8 rfl u59
  have u73 : ¬ (barred s.h 9 82) := fun w => w.1 8 rfl u59
  have u74 : ¬ (s.v 80 < s.v 204) := fun w => deduce48 s w u71 u27 u72 u26 u30 u73
  have u75 : ¬ (s.v 138 < s.v 204) := fun w => u74 (lt_trans u0 w)
  have u76 : ¬ (bad s.v 139 204) := fun w => u75 (w.1 138 rfl)
  have u77 : ¬ (bad s.v 80 204) := fun w => u74 (w.1 80 rfl)
  have u78 : ¬ (barred s.h 8 80) := fun w => w.1 8 rfl u59
  have u79 : ¬ (bad s.v 139 80) := fun w => not_lt_of_ge (le_of_lt (w.1 138 rfl)) u0
  have u80 : ¬ (barred s.h 12 81) := fun w => w.1 8 rfl u59
  have u81 : ¬ (barred s.h 9 80) := fun w => w.1 8 rfl u59
  have u82 : ¬ (bad s.v 80 206) := fun w => u74 (w.2 204 rfl)
  have u83 : ¬ (barred s.h 12 202) := fun w => w.1 8 rfl u59
  have u84 : ¬ (barred s.h 12 136) := fun w => w.1 8 rfl u59
  have u85 : ¬ (barred s.h 8 206) := fun w => w.1 8 rfl u59
  have u86 : ¬ (barred s.h 8 137) := fun w => w.1 8 rfl u59
  have u87 : ¬ (barred s.h 9 206) := fun w => w.1 8 rfl u59
  have u88 : s.v 80 < s.v 137 := Classical.byContradiction (fun w => deduce50 s w u61 u62 u63 u64 u45 u31 u65 u66 u67 u68 u1 u60 u69 u53 u70 u76 u77 u78 u79 u80 u81 u82 u83 u84 u71 u85 u86 u87)
  have u89 : ¬ (bad s.v 137 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u88
  have u90 : ¬ (barred s.h 12 80) := fun w => w.1 8 rfl u59
  have u91 : ¬ (barred s.h 12 137) := fun w => w.1 8 rfl u59
  have u92 : ¬ (bad s.v 80 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u17
  have u93 : ¬ (barred s.h 12 82) := fun w => w.1 8 rfl u59
  have u94 : ¬ (barred s.h 12 200) := fun w => w.1 8 rfl u59
  have u95 : s.v 8 < s.v 137 := Classical.byContradiction (fun w => w (lt_trans u17 u88))
  have u96 : ¬ (bad s.v 137 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u95
  have u97 : ¬ (bad s.v 137 82) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u88
  have u98 : bad s.v 137 200 := Classical.byContradiction (fun w => deduce15 s u23 w u93 u91 u94 u96 u97 u31)
  have u99 : s.v 137 < s.v 192 := Classical.byContradiction (fun w => w (u98.2 192 rfl))
  have u100 : ¬ (s.v 64 < s.v 136) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.1 u50).2.1)) w
  have u101 : ¬ (s.v 64 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u31) (not_lt.mp u100)) w
  have u102 : ¬ (s.v 64 < s.v 137) := fun w => u101 (lt_trans w u99)
  have u103 : ¬ (bad s.v 80 137) := fun w => u102 (w.1 64 rfl)
  have u104 : ¬ (bad s.v 82 137) := fun w => u23 (w.2 136 rfl)
  have u105 : ¬ (barred s.h 8 82) := fun w => w.1 8 rfl u59
  have u106 : s.v 137 < s.v 200 := Classical.byContradiction (fun w => w (u98.1 137 rfl))
  have u107 : ¬ (bad s.v 204 137) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u106
  have u108 : ¬ (s.v 137 < s.v 202) := fun w => deduce47 s u88 u103 u80 u83 u1 u81 u71 u87 u86 u84 u78 u85 u70 u104 u26 u105 u107 w
  have u109 : ¬ (s.v 64 < s.v 202) := fun w => not_lt_of_ge (le_trans (not_lt.mp u108) (not_lt.mp u102)) w
  have u110 : ¬ (bad s.v 80 202) := fun w => u109 (w.1 64 rfl)
  have u111 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u112 : ¬ (bad s.v 137 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u111
  have u113 : ¬ (bad s.v 137 202) := fun w => u108 (w.1 137 rfl)
  have u114 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u115 : ¬ (bad s.v 202 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u114
  have u116 : ¬ (bad s.v 202 137) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u106
  have u117 : bad s.v 202 12 := Classical.byContradiction (fun w => discard (s.stay 4 0 1 2 rfl 0 (by decide)) u90 u91 u83 u92 u103 u110 u96 u112 u113 w u115 u116)
  have u118 : ¬ (s.v 8 < s.v 202) := fun w => not_lt_of_ge (le_of_lt (u117.2 8 rfl)) w
  have u119 : ¬ (s.v 80 < s.v 202) := fun w => u118 (lt_trans u17 w)
  have u120 : ¬ (bad s.v 84 202) := fun w => u119 (w.1 80 rfl)
  have u121 : ¬ (bad s.v 136 200) := fun w => u31 (w.2 192 rfl)
  have u122 : ¬ (s.v 136 < s.v 202) := fun w => u119 (lt_trans u111 w)
  have u123 : ¬ (s.v 84 < s.v 200) := fun w => deduce52 s w u60 u89 u120 u86 u63 u113 u116 u65 u66 u121 u67 u68 u1 u122 u69
  have u124 : ¬ (bad s.v 80 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u17
  have u125 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u126 : ¬ (bad s.v 204 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u125
  have u127 : ¬ (bad s.v 204 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u114
  have u128 : ¬ (bad s.v 84 200) := fun w => u123 (w.1 84 rfl)
  have u129 : ¬ (s.v 84 < s.v 138) := fun w => deduce51 s w u65 u66 u67 u68 u1 u60 u122 u69 u31 u53 u45
  have u130 : ¬ (bad s.v 84 139) := fun w => u129 (w.2 138 rfl)
  have u131 : s.v 139 < s.v 200 := Classical.byContradiction (fun w => deduce21 s w u61 u54 u63 u62 u128 u130 u64)
  have u132 : ¬ (bad s.v 204 139) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u131
  have u133 : bad s.v 80 139 := Classical.byContradiction (fun w => discard (s.stay 0 0 3 4 rfl 0 (by decide)) u78 u62 u70 u124 w u77 u61 u79 u76 u126 u127 u132)
  have u134 : s.v 80 < s.v 139 := Classical.byContradiction (fun w => w (u133.1 80 rfl))
  have u135 : ¬ (bad s.v 139 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u134
  have u136 : bad s.v 139 200 := Classical.byContradiction (fun w => deduce17 s u123 u64 u63 u62 w u61 u135 u53)
  have u137 : s.v 64 < s.v 139 := Classical.byContradiction (fun w => w (u133.1 64 rfl))
  have u138 : ¬ (s.v 139 < s.v 192) := fun w => u101 (lt_trans u137 w)
  exact u138 (u136.2 192 rfl)

theorem deduce54 (s : Obstruction) :
    (s.h 8) → (¬ (bad s.v 204 139)) → (¬ (bad s.v 80 139)) → (¬ (bad s.v 139 204)) → (¬ (bad s.v 80 204)) → (¬ (bad s.v 139 80)) → (¬ (bad s.v 139 8)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : ¬ (barred s.h 8 80) := fun w => w.1 8 rfl u0
  have u8 : ¬ (barred s.h 8 139) := fun w => w.1 8 rfl u0
  have u9 : ¬ (barred s.h 8 204) := fun w => w.1 8 rfl u0
  have u10 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u11 : ¬ (bad s.v 204 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u10
  have u12 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u13 : ¬ (bad s.v 204 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u12
  have u14 : bad s.v 80 8 := Classical.byContradiction (fun w => discard (s.stay 0 0 3 4 rfl 0 (by decide)) u7 u8 u9 w u2 u4 u6 u5 u3 u11 u13 u1)
  have u15 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  exact not_lt_of_ge (le_of_lt (u14.1 80 rfl)) u15

theorem deduce55 (s : Obstruction) :
    (s.v 137 < s.v 192) → (¬ (s.q = 2)) → (¬ (s.q = 3)) → (s.v 80 < s.v 137) → False := by
  intro u0 u1 u2 u3
  have u4 : s.v 80 < s.v 192 := Classical.byContradiction (fun w => w (lt_trans u3 u0))
  have u5 : ¬ (s.q = 1) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.1 w).2.2)) u4
  have u6 : s.q = 0 := Classical.byContradiction (fun w => u2 (Or.resolve_left (Or.resolve_left (Or.resolve_left s.up.1 w) u5) u1))
  have u7 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u8 : s.v 8 < s.v 192 := Classical.byContradiction (fun w => w (lt_trans u7 u4))
  exact not_lt_of_ge (le_of_lt ((s.up.2.1 u6).2.2)) u8

theorem deduce56 (s : Obstruction) :
    (¬ (s.h 80)) → (¬ (barred s.h 138 9)) → (¬ (bad s.v 84 200)) → (¬ (bad s.v 84 138)) → (¬ (bad s.v 9 84)) → (¬ (bad s.v 9 138)) → (¬ (bad s.v 84 9)) → (¬ (bad s.v 9 200)) → (¬ (barred s.h 206 9)) → (¬ (bad s.v 9 206)) → (¬ (bad s.v 9 80)) → (¬ (bad s.v 80 206)) → (¬ (bad s.v 9 136)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
  have u13 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u14 : ¬ (bad s.v 80 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u13
  have u15 : ¬ (bad s.v 80 136) := fun w => deduce12 s w
  have u16 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u17 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u16
  have u18 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u19 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u18
  have u20 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u21 : ¬ (bad s.v 136 206) := fun w => u20 (w.2 204 rfl)
  have u22 : ¬ (barred s.h 206 80) := fun w => u0 (w.2 80 rfl)
  have u23 : ¬ (barred s.h 138 84) := fun w => u0 (w.2 80 rfl)
  have u24 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u25 : ¬ (bad s.v 200 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u24
  have u26 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u27 : ¬ (bad s.v 200 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u26
  have u28 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u29 : ¬ (bad s.v 200 138) := fun w => not_lt_of_ge (le_of_lt (w.2 136 rfl)) u28
  have u30 : barred s.h 138 200 := Classical.byContradiction (fun w => discard (s.stay 1 4 2 0 rfl 2 (by decide)) u4 u5 u7 u6 u3 u2 u1 u23 w u25 u27 u29)
  have u31 : ¬ (s.h 136) := fun w => u30.1 136 rfl w
  have u32 : ¬ (barred s.h 206 136) := fun w => u31 (w.2 136 rfl)
  exact discard (s.stay 1 0 0 6 rfl 3 (by decide)) u10 u12 u9 u14 u15 u11 u17 u19 u21 u8 u22 u32

theorem deduce57 (s : Obstruction) :
    (s.h 8) → (s.v 80 < s.v 204) → False := by
  intro u0 u1
  have u2 : ¬ (barred s.h 9 136) := fun w => w.1 8 rfl u0
  have u3 : ¬ (s.p = 1) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 w).2.2)) u1
  have u4 : s.p = 2 := Classical.byContradiction (fun w => w (Or.resolve_left s.down.1 u3))
  have u5 : ¬ (s.v 82 < s.v 136) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.2 u4).2.1)) w
  have u6 : ¬ (bad s.v 82 136) := fun w => u5 (w.1 82 rfl)
  have u7 : ¬ (barred s.h 9 204) := fun w => w.1 8 rfl u0
  have u8 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u9 : ¬ (s.v 82 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u8) (not_lt.mp u5)) w
  have u10 : ¬ (bad s.v 82 204) := fun w => u9 (w.1 82 rfl)
  have u11 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u12 : s.v 8 < s.v 82 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u5) (not_lt.mp w)) u11)
  have u13 : ¬ (bad s.v 82 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u12
  have u14 : ¬ (barred s.h 9 82) := fun w => w.1 8 rfl u0
  exact deduce48 s u1 u2 u6 u7 u10 u13 u14

theorem deduce58 (s : Obstruction) :
    (s.v 80 < s.v 204) → (¬ (bad s.v 9 136)) → (¬ (bad s.v 9 82)) → (¬ (bad s.v 9 204)) → False := by
  intro u0 u1 u2 u3
  have u4 : ¬ (s.h 8) := fun w => deduce57 s w u0
  have u5 : ¬ (barred s.h 82 9) := fun w => u4 (w.2 8 rfl)
  have u6 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u7 : ¬ (bad s.v 136 204) := fun w => u6 (w.1 136 rfl)
  have u8 : ¬ (s.p = 1) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 w).2.2)) u0
  have u9 : s.p = 2 := Classical.byContradiction (fun w => w (Or.resolve_left s.down.1 u8))
  have u10 : ¬ (s.v 82 < s.v 136) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.2 u9).2.1)) w
  have u11 : ¬ (bad s.v 82 136) := fun w => u10 (w.1 82 rfl)
  have u12 : ¬ (s.v 82 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u6) (not_lt.mp u10)) w
  have u13 : ¬ (bad s.v 82 204) := fun w => u12 (w.1 82 rfl)
  have u14 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u15 : s.v 8 < s.v 82 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u10) (not_lt.mp w)) u14)
  have u16 : ¬ (bad s.v 82 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u15
  have u17 : barred s.h 204 82 := Classical.byContradiction (fun w => deduce1 s u0 w u7 u2 u3 u4 u11 u13 u16 u1)
  have u18 : s.h 80 := Classical.byContradiction (fun w => w (u17.2 80 rfl))
  have u19 : ¬ (barred s.h 82 136) := fun w => w.1 80 rfl u18
  have u20 : ¬ (barred s.h 82 204) := fun w => w.1 80 rfl u18
  have u21 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u14
  have u22 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u23 : ¬ (bad s.v 136 82) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u22
  have u24 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u25 : s.v 8 < s.v 204 := Classical.byContradiction (fun w => w (lt_trans u24 u0))
  have u26 : ¬ (bad s.v 204 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u25
  have u27 : ¬ (bad s.v 204 82) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u0
  have u28 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u29 : ¬ (bad s.v 204 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u28
  exact discard (s.stay 1 2 0 4 rfl 1 (by decide)) u2 u1 u3 u5 u19 u20 u21 u23 u7 u26 u27 u29

theorem deduce59 (s : Obstruction) :
    (¬ (s.v 136 < s.v 202)) → (¬ (bad s.v 202 84)) → (¬ (barred s.h 84 9)) → (¬ (barred s.h 84 202)) → (¬ (bad s.v 202 9)) → (¬ (barred s.h 84 136)) → (¬ (s.v 9 < s.v 136)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : ¬ (bad s.v 9 136) := fun w => u6 (w.1 9 rfl)
  have u8 : ¬ (s.v 9 < s.v 202) := fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp u6)) w
  have u9 : ¬ (bad s.v 9 202) := fun w => u8 (w.1 9 rfl)
  have u10 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u11 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u10
  have u12 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u13 : ¬ (bad s.v 136 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u12
  have u14 : ¬ (bad s.v 136 202) := fun w => u0 (w.1 136 rfl)
  have u15 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u16 : ¬ (bad s.v 202 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u15
  have u17 : bad s.v 9 84 := Classical.byContradiction (fun w => discard (s.stay 1 4 0 2 rfl 1 (by decide)) w u7 u9 u2 u5 u3 u11 u13 u14 u4 u1 u16)
  have u18 : ¬ (s.v 9 < s.v 80) := fun w => u6 (lt_trans w u12)
  exact u18 (u17.2 80 rfl)

theorem deduce60 (s : Obstruction) :
    (¬ (s.v 0 < s.v 192)) → (s.v 80 < s.v 137) → (¬ (barred s.h 80 206)) → (¬ (barred s.h 80 8)) → (¬ (barred s.h 80 9)) → (¬ (barred s.h 80 136)) → (¬ (bad s.v 9 80)) → (¬ (barred s.h 84 9)) → (¬ (barred s.h 84 202)) → (¬ (barred s.h 84 136)) → (¬ (s.v 9 < s.v 136)) → (¬ (barred s.h 80 137)) → (¬ (barred s.h 80 202)) → (¬ (barred s.h 80 141)) → (¬ (barred s.h 80 10)) → (¬ (barred s.h 80 200)) → (¬ (bad s.v 10 80)) → (¬ (bad s.v 10 200)) → (¬ (bad s.v 200 141)) → (¬ (bad s.v 10 141)) → (s.v 137 < s.v 192) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20
  have u21 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u22 : s.v 80 < s.v 192 := Classical.byContradiction (fun w => w (lt_trans u1 u20))
  have u23 : s.v 8 < s.v 192 := Classical.byContradiction (fun w => w (lt_trans u21 u22))
  have u24 : ¬ (s.q = 0) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.1 w).2.2)) u23
  have u25 : ¬ (s.v 0 < s.v 80) := fun w => deduce2 s w u24
  have u26 : ¬ (bad s.v 8 80) := fun w => u25 (w.1 0 rfl)
  have u27 : ¬ (s.v 0 < s.v 137) := fun w => u0 (lt_trans w u20)
  have u28 : ¬ (bad s.v 8 137) := fun w => u27 (w.1 0 rfl)
  have u29 : ¬ (bad s.v 9 136) := fun w => u10 (w.1 9 rfl)
  have u30 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u31 : ¬ (s.v 9 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u30) (not_lt.mp u10)) w
  have u32 : ¬ (bad s.v 9 206) := fun w => u31 (w.2 204 rfl)
  have u33 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u34 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u33
  have u35 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u36 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u35
  have u37 : ¬ (bad s.v 136 206) := fun w => u30 (w.2 204 rfl)
  have u38 : ¬ (bad s.v 141 80) := fun w => not_lt_of_ge (le_of_lt (w.1 137 rfl)) u1
  have u39 : s.v 141 < s.v 200 := Classical.byContradiction (fun w => deduce43 s w u38 u14 u15 u17 u16 u18 u19 u13)
  have u40 : ¬ (bad s.v 202 141) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u39
  have u41 : s.v 8 < s.v 137 := Classical.byContradiction (fun w => w (lt_trans u21 u1))
  have u42 : ¬ (bad s.v 141 8) := fun w => not_lt_of_ge (le_of_lt (w.1 137 rfl)) u41
  have u43 : ¬ (bad s.v 8 141) := fun w => deduce44 s w u38 u14 u15 u17 u16 u18 u19 u13 u0
  have u44 : s.v 137 < s.v 202 := Classical.byContradiction (fun w => deduce45 s w u12 u40 u42 u38 u26 u3 u43 u13 u27)
  have u45 : s.v 80 < s.v 202 := Classical.byContradiction (fun w => w (lt_trans u1 u44))
  have u46 : ¬ (bad s.v 206 80) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u45
  have u47 : ¬ (bad s.v 202 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u45
  have u48 : s.v 8 < s.v 202 := Classical.byContradiction (fun w => w (lt_trans u21 u45))
  have u49 : ¬ (bad s.v 202 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u48
  have u50 : s.v 136 < s.v 202 := Classical.byContradiction (fun w => deduce59 s w u47 u7 u8 u49 u9 u10)
  have u51 : ¬ (bad s.v 206 136) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u50
  have u52 : bad s.v 206 9 := Classical.byContradiction (fun w => discard (s.stay 1 0 0 6 rfl 1 (by decide)) u6 u29 u32 u4 u5 u2 u34 u36 u37 w u46 u51)
  have u53 : ¬ (s.v 8 < s.v 206) := fun w => not_lt_of_ge (le_of_lt (u52.2 8 rfl)) w
  have u54 : ¬ (bad s.v 8 206) := fun w => u53 (w.1 8 rfl)
  have u55 : ¬ (bad s.v 137 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u33
  have u56 : ¬ (bad s.v 137 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u35
  have u57 : ¬ (s.v 136 < s.v 206) := fun w => u53 (lt_trans u33 w)
  have u58 : ¬ (bad s.v 137 206) := fun w => u57 (w.1 136 rfl)
  have u59 : ¬ (bad s.v 206 8) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u48
  have u60 : ¬ (bad s.v 206 137) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u44
  exact discard (s.stay 0 0 1 6 rfl 1 (by decide)) u26 u28 u54 u3 u11 u2 u55 u56 u58 u59 u46 u60

theorem deduce61 (s : Obstruction) :
    (¬ (s.q = 3)) → (s.v 0 < s.v 192) → (s.v 137 < s.v 192) → (s.v 80 < s.v 137) → False := by
  intro u0 u1 u2 u3
  have u4 : s.q = 2 := Classical.byContradiction (fun w => deduce55 s u2 w u0 u3)
  have u5 : ¬ (s.v 136 < s.v 192) := fun w => deduce30 s w u0
  have u6 : s.v 0 < s.v 136 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u5) (not_lt.mp w)) u1)
  exact not_lt_of_ge (le_of_lt ((s.up.2.2.2.1 u4).1)) u6

theorem deduce62 (s : Obstruction) :
    (s.v 80 < s.v 137) → (¬ (bad s.v 10 80)) → (¬ (barred s.h 80 206)) → (¬ (barred s.h 80 8)) → (¬ (barred s.h 80 9)) → (¬ (barred s.h 80 136)) → (¬ (bad s.v 9 80)) → (¬ (barred s.h 84 9)) → (¬ (barred s.h 84 202)) → (¬ (barred s.h 84 136)) → (¬ (s.v 9 < s.v 136)) → (¬ (barred s.h 80 202)) → (¬ (barred s.h 80 141)) → (s.v 137 < s.v 200) → (s.v 137 < s.v 192) → (¬ (barred s.h 80 10)) → (¬ (barred s.h 80 200)) → (¬ (barred s.h 80 137)) → (¬ (barred s.h 80 204)) → (¬ (bad s.v 10 137)) → (¬ (bad s.v 10 204)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20
  have u21 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u22 : s.v 80 < s.v 192 := Classical.byContradiction (fun w => w (lt_trans u0 u14))
  have u23 : s.v 8 < s.v 192 := Classical.byContradiction (fun w => w (lt_trans u21 u22))
  have u24 : ¬ (s.q = 0) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.1 w).2.2)) u23
  have u25 : ¬ (s.v 0 < s.v 80) := fun w => deduce2 s w u24
  have u26 : ¬ (bad s.v 8 80) := fun w => u25 (w.1 0 rfl)
  have u27 : s.v 8 < s.v 137 := Classical.byContradiction (fun w => w (lt_trans u21 u0))
  have u28 : ¬ (bad s.v 137 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u27
  have u29 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u30 : ¬ (bad s.v 137 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u29
  have u31 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u32 : ¬ (bad s.v 137 204) := fun w => u31 (w.1 136 rfl)
  have u33 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u34 : ¬ (bad s.v 204 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u33
  have u35 : ¬ (bad s.v 204 137) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u13
  have u36 : bad s.v 204 10 := Classical.byContradiction (fun w => discard (s.stay 2 0 1 4 rfl 1 (by decide)) u1 u19 u20 u15 u17 u18 u28 u30 u32 w u34 u35)
  have u37 : ¬ (s.v 10 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u36.1 200 rfl)) w
  have u38 : ¬ (bad s.v 10 200) := fun w => u37 (w.1 10 rfl)
  have u39 : ¬ (bad s.v 200 141) := fun w => not_lt_of_ge (le_of_lt (w.2 137 rfl)) u13
  have u40 : ¬ (s.v 10 < s.v 137) := fun w => u37 (lt_trans w u13)
  have u41 : ¬ (bad s.v 10 141) := fun w => u40 (w.2 137 rfl)
  have u42 : s.v 0 < s.v 192 := Classical.byContradiction (fun w => deduce60 s w u0 u2 u3 u4 u5 u6 u7 u8 u9 u10 u17 u11 u12 u15 u16 u1 u38 u39 u41 u14)
  have u43 : s.q = 3 := Classical.byContradiction (fun w => deduce61 s w u42 u14 u0)
  have u44 : ¬ (s.v 0 < s.v 200) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.2 u43).1)) w
  have u45 : ¬ (s.v 0 < s.v 137) := fun w => u44 (lt_trans w u13)
  have u46 : ¬ (bad s.v 8 137) := fun w => u45 (w.1 0 rfl)
  have u47 : ¬ (bad s.v 9 136) := fun w => u10 (w.1 9 rfl)
  have u48 : ¬ (s.v 9 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u31) (not_lt.mp u10)) w
  have u49 : ¬ (bad s.v 9 206) := fun w => u48 (w.2 204 rfl)
  have u50 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u51 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u50
  have u52 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u29
  have u53 : ¬ (bad s.v 136 206) := fun w => u31 (w.2 204 rfl)
  have u54 : ¬ (bad s.v 141 80) := fun w => not_lt_of_ge (le_of_lt (w.1 137 rfl)) u0
  have u55 : s.v 141 < s.v 200 := Classical.byContradiction (fun w => deduce43 s w u54 u15 u16 u38 u1 u39 u41 u12)
  have u56 : ¬ (bad s.v 202 141) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u55
  have u57 : ¬ (bad s.v 141 8) := fun w => not_lt_of_ge (le_of_lt (w.1 137 rfl)) u27
  have u58 : ¬ (s.v 0 < s.v 141) := fun w => u44 (lt_trans w u55)
  have u59 : ¬ (bad s.v 8 141) := fun w => u58 (w.1 0 rfl)
  have u60 : s.v 137 < s.v 202 := Classical.byContradiction (fun w => deduce45 s w u11 u56 u57 u54 u26 u3 u59 u12 u45)
  have u61 : s.v 80 < s.v 202 := Classical.byContradiction (fun w => w (lt_trans u0 u60))
  have u62 : ¬ (bad s.v 206 80) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u61
  have u63 : ¬ (bad s.v 202 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u61
  have u64 : s.v 8 < s.v 202 := Classical.byContradiction (fun w => w (lt_trans u21 u61))
  have u65 : ¬ (bad s.v 202 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u64
  have u66 : s.v 136 < s.v 202 := Classical.byContradiction (fun w => deduce59 s w u63 u7 u8 u65 u9 u10)
  have u67 : ¬ (bad s.v 206 136) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u66
  have u68 : bad s.v 206 9 := Classical.byContradiction (fun w => discard (s.stay 1 0 0 6 rfl 1 (by decide)) u6 u47 u49 u4 u5 u2 u51 u52 u53 w u62 u67)
  have u69 : ¬ (s.v 8 < s.v 206) := fun w => not_lt_of_ge (le_of_lt (u68.2 8 rfl)) w
  have u70 : ¬ (bad s.v 8 206) := fun w => u69 (w.1 8 rfl)
  have u71 : ¬ (bad s.v 137 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u50
  have u72 : ¬ (s.v 136 < s.v 206) := fun w => u69 (lt_trans u50 w)
  have u73 : ¬ (bad s.v 137 206) := fun w => u72 (w.1 136 rfl)
  have u74 : ¬ (bad s.v 206 8) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u64
  have u75 : ¬ (bad s.v 206 137) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u60
  exact discard (s.stay 0 0 1 6 rfl 1 (by decide)) u26 u46 u70 u3 u17 u2 u71 u30 u73 u74 u62 u75

theorem deduce63 (s : Obstruction) :
    (¬ (s.v 0 < s.v 80)) → (¬ (bad s.v 8 206)) → (¬ (barred s.h 80 137)) → (¬ (bad s.v 206 137)) → (¬ (bad s.v 206 80)) → (¬ (bad s.v 137 206)) → (¬ (barred s.h 80 206)) → (¬ (bad s.v 206 8)) → (¬ (barred s.h 80 8)) → (¬ (s.v 80 < s.v 137)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
  have u10 : ¬ (bad s.v 8 80) := fun w => u0 (w.1 0 rfl)
  have u11 : ¬ (s.v 0 < s.v 137) := fun w => not_lt_of_ge (le_trans (not_lt.mp u9) (not_lt.mp u0)) w
  have u12 : ¬ (bad s.v 8 137) := fun w => u11 (w.1 0 rfl)
  have u13 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u14 : ¬ (bad s.v 137 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u13
  have u15 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u16 : ¬ (bad s.v 137 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u15
  exact discard (s.stay 0 0 1 6 rfl 1 (by decide)) u10 u12 u1 u8 u2 u6 u14 u16 u5 u7 u4 u3

theorem deduce64 (s : Obstruction) :
    (s.v 136 < s.v 202) → (¬ (s.v 80 < s.v 137)) → (¬ (barred s.h 80 206)) → (¬ (barred s.h 80 8)) → (s.v 137 < s.v 192) → (¬ (barred s.h 80 137)) → (¬ (barred s.h 80 9)) → (¬ (barred s.h 80 136)) → (¬ (bad s.v 9 80)) → (¬ (bad s.v 9 206)) → (¬ (bad s.v 9 136)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
  have u11 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u12 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u11
  have u13 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u14 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u13
  have u15 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u16 : ¬ (bad s.v 136 206) := fun w => u15 (w.2 204 rfl)
  have u17 : s.v 80 < s.v 202 := Classical.byContradiction (fun w => w (lt_trans u13 u0))
  have u18 : ¬ (bad s.v 206 80) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u17
  have u19 : ¬ (bad s.v 206 136) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u0
  have u20 : bad s.v 206 9 := Classical.byContradiction (fun w => discard (s.stay 1 0 0 6 rfl 1 (by decide)) u8 u10 u9 u6 u7 u2 u12 u14 u16 w u18 u19)
  have u21 : ¬ (s.v 8 < s.v 206) := fun w => not_lt_of_ge (le_of_lt (u20.2 8 rfl)) w
  have u22 : ¬ (bad s.v 8 206) := fun w => u21 (w.1 8 rfl)
  have u23 : s.v 137 < s.v 202 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u1)) u17)
  have u24 : ¬ (bad s.v 206 137) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u23
  have u25 : ¬ (s.v 136 < s.v 206) := fun w => u21 (lt_trans u11 w)
  have u26 : ¬ (bad s.v 137 206) := fun w => u25 (w.1 136 rfl)
  have u27 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u28 : s.v 8 < s.v 202 := Classical.byContradiction (fun w => w (lt_trans u27 u17))
  have u29 : ¬ (bad s.v 206 8) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u28
  have u30 : s.v 0 < s.v 80 := Classical.byContradiction (fun w => deduce63 s w u22 u5 u24 u18 u26 u2 u29 u3 u1)
  have u31 : s.q = 0 := Classical.byContradiction (fun w => deduce2 s u30 w)
  have u32 : ¬ (s.v 8 < s.v 64) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.1 u31).1)) w
  have u33 : ¬ (bad s.v 8 80) := fun w => u32 (w.2 64 rfl)
  have u34 : ¬ (bad s.v 137 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u11
  have u35 : ¬ (bad s.v 137 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u13
  have u36 : bad s.v 8 137 := Classical.byContradiction (fun w => discard (s.stay 0 0 1 6 rfl 1 (by decide)) u33 w u22 u3 u5 u2 u34 u35 u26 u29 u18 u24)
  have u37 : ¬ (s.v 8 < s.v 192) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.1 u31).2.2)) w
  have u38 : ¬ (s.v 8 < s.v 137) := fun w => u37 (lt_trans w u4)
  exact u38 (u36.1 8 rfl)

theorem deduce65 (s : Obstruction) :
    (s.v 80 < s.v 202) → (¬ (s.v 136 < s.v 202)) → (¬ (barred s.h 84 202)) → (¬ (barred s.h 84 9)) → (¬ (barred s.h 84 136)) → (¬ (s.v 9 < s.v 136)) → False := by
  intro u0 u1 u2 u3 u4 u5
  have u6 : ¬ (bad s.v 202 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u0
  have u7 : bad s.v 202 9 := Classical.byContradiction (fun w => deduce59 s u1 u6 u3 u2 w u4 u5)
  have u8 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u9 : s.v 8 < s.v 202 := Classical.byContradiction (fun w => w (lt_trans u8 u0))
  exact not_lt_of_ge (le_of_lt (u7.2 8 rfl)) u9

theorem deduce66 (s : Obstruction) :
    (¬ (s.v 12 < s.v 136)) → (¬ (bad s.v 200 139)) → (¬ (bad s.v 139 80)) → (¬ (barred s.h 80 139)) → (¬ (bad s.v 139 12)) → (¬ (bad s.v 139 200)) → (¬ (barred s.h 80 200)) → (¬ (barred s.h 80 12)) → (¬ (s.v 80 < s.v 137)) → (¬ (s.v 136 < s.v 192)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
  have u10 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u11 : ¬ (s.v 12 < s.v 80) := fun w => u0 (lt_trans w u10)
  have u12 : ¬ (bad s.v 12 80) := fun w => u11 (w.1 12 rfl)
  have u13 : ¬ (s.v 12 < s.v 137) := fun w => not_lt_of_ge (le_trans (not_lt.mp u8) (not_lt.mp u11)) w
  have u14 : ¬ (bad s.v 12 139) := fun w => u13 (w.2 137 rfl)
  have u15 : ¬ (s.v 12 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u9) (not_lt.mp u0)) w
  have u16 : ¬ (bad s.v 12 200) := fun w => u15 (w.2 192 rfl)
  have u17 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u18 : ¬ (bad s.v 200 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u17
  have u19 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u20 : ¬ (bad s.v 200 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u19
  exact discard (s.stay 4 0 3 0 rfl 1 (by decide)) u12 u14 u16 u7 u3 u6 u4 u2 u5 u18 u20 u1

theorem deduce67 (s : Obstruction) :
    (s.v 12 < s.v 136) → (¬ (bad s.v 136 200)) → (¬ (bad s.v 13 136)) → (¬ (barred s.h 82 13)) → (¬ (barred s.h 82 136)) → (¬ (barred s.h 82 200)) → (¬ (barred s.h 80 202)) → (¬ (bad s.v 13 202)) → (¬ (bad s.v 136 202)) → (¬ (bad s.v 13 80)) → (¬ (barred s.h 80 136)) → (¬ (barred s.h 80 13)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
  have u12 : ¬ (bad s.v 136 13) := fun w => not_lt_of_ge (le_of_lt (w.2 12 rfl)) u0
  have u13 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u14 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u13
  have u15 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u16 : ¬ (bad s.v 202 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u15
  have u17 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u18 : ¬ (bad s.v 202 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u17
  have u19 : bad s.v 202 13 := Classical.byContradiction (fun w => discard (s.stay 5 0 0 2 rfl 1 (by decide)) u9 u2 u7 u11 u10 u6 u12 u14 u8 w u16 u18)
  have u20 : s.v 12 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u0 u17))
  have u21 : ¬ (bad s.v 200 13) := fun w => not_lt_of_ge (le_of_lt (w.2 12 rfl)) u20
  have u22 : s.v 13 < s.v 200 := Classical.byContradiction (fun w => deduce38 s w u12 u3 u2 u1 u21 u4 u5)
  exact not_lt_of_ge (le_of_lt (u19.1 200 rfl)) u22

theorem deduce68 (s : Obstruction) :
    (s.v 136 < s.v 201) → (¬ (bad s.v 8 138)) → (¬ (barred s.h 80 205)) → (¬ (barred s.h 80 8)) → (¬ (bad s.v 8 80)) → (¬ (bad s.v 8 205)) → (¬ (barred s.h 80 138)) → (¬ (bad s.v 10 136)) → (¬ (bad s.v 10 80)) → (¬ (barred s.h 80 10)) → (¬ (barred s.h 80 136)) → (¬ (bad s.v 10 205)) → (¬ (s.v 80 < s.v 138)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
  have u13 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u14 : ¬ (bad s.v 138 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u13
  have u15 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u16 : ¬ (bad s.v 138 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u15
  have u17 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u18 : s.v 80 < s.v 201 := Classical.byContradiction (fun w => w (lt_trans u15 u0))
  have u19 : s.v 8 < s.v 201 := Classical.byContradiction (fun w => w (lt_trans u17 u18))
  have u20 : ¬ (bad s.v 205 8) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u19
  have u21 : ¬ (bad s.v 205 80) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u18
  have u22 : s.v 138 < s.v 201 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u12)) u18)
  have u23 : ¬ (bad s.v 205 138) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u22
  have u24 : bad s.v 138 205 := Classical.byContradiction (fun w => discard (s.stay 0 0 2 5 rfl 1 (by decide)) u4 u1 u5 u3 u6 u2 u14 u16 w u20 u21 u23)
  have u25 : s.v 136 < s.v 205 := Classical.byContradiction (fun w => w (u24.1 136 rfl))
  have u26 : ¬ (bad s.v 136 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u13
  have u27 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u15
  have u28 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u29 : ¬ (bad s.v 136 205) := fun w => u28 (w.2 204 rfl)
  have u30 : ¬ (bad s.v 205 136) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u0
  have u31 : bad s.v 205 10 := Classical.byContradiction (fun w => discard (s.stay 2 0 0 5 rfl 1 (by decide)) u8 u7 u11 u9 u10 u2 u26 u27 u29 w u21 u30)
  have u32 : ¬ (s.v 8 < s.v 205) := fun w => not_lt_of_ge (le_of_lt (u31.2 8 rfl)) w
  exact u32 (lt_trans u13 u25)

theorem deduce69 (s : Obstruction) :
    (s.v 80 < s.v 201) → (¬ (bad s.v 136 201)) → (¬ (bad s.v 10 136)) → (¬ (barred s.h 84 136)) → (¬ (barred s.h 84 10)) → (¬ (bad s.v 10 84)) → (¬ (bad s.v 10 201)) → (¬ (barred s.h 84 201)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7
  have u8 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u9 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u10 : ¬ (bad s.v 136 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u9
  have u11 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u12 : ¬ (bad s.v 136 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u11
  have u13 : ¬ (bad s.v 201 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u0
  have u14 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u15 : ¬ (bad s.v 201 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u14
  have u16 : bad s.v 201 10 := Classical.byContradiction (fun w => discard (s.stay 2 4 0 1 rfl 1 (by decide)) u5 u2 u6 u4 u3 u7 u10 u12 u1 w u13 u15)
  have u17 : ¬ (s.v 8 < s.v 201) := fun w => not_lt_of_ge (le_of_lt (u16.2 8 rfl)) w
  exact u17 (lt_trans u8 u0)

theorem deduce70 (s : Obstruction) :
    (s.v 80 < s.v 140) → (¬ (bad s.v 9 200)) → (¬ (barred s.h 82 200)) → (¬ (barred s.h 82 140)) → (¬ (bad s.v 9 82)) → (¬ (bad s.v 9 140)) → (¬ (barred s.h 82 9)) → (¬ (s.v 80 < s.v 192)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7
  have u8 : ¬ (bad s.v 140 82) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u0
  have u9 : ¬ (s.v 140 < s.v 192) := fun w => u7 (lt_trans u0 w)
  have u10 : ¬ (bad s.v 140 200) := fun w => u9 (w.2 192 rfl)
  have u11 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u12 : ¬ (bad s.v 200 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u11
  have u13 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u14 : ¬ (bad s.v 200 82) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u13
  have u15 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u16 : ¬ (bad s.v 200 140) := fun w => not_lt_of_ge (le_of_lt (w.2 136 rfl)) u15
  have u17 : bad s.v 140 9 := Classical.byContradiction (fun w => discard (s.stay 1 2 4 0 rfl 1 (by decide)) u4 u5 u1 u6 u3 u2 w u8 u10 u12 u14 u16)
  have u18 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u19 : s.v 8 < s.v 140 := Classical.byContradiction (fun w => w (lt_trans u18 u0))
  exact not_lt_of_ge (le_of_lt (u17.2 8 rfl)) u19

theorem deduce71 (s : Obstruction) :
    (¬ (s.v 82 < s.v 136)) → (¬ (bad s.v 82 9)) → (¬ (barred s.h 202 9)) → (¬ (bad s.v 9 202)) → (¬ (barred s.h 85 10)) → (¬ (bad s.v 136 202)) → (¬ (s.v 10 < s.v 136)) → (¬ (s.v 9 < s.v 136)) → (¬ (s.v 80 < s.v 140)) → (¬ (s.v 80 < s.v 201)) → (¬ (s.v 80 < s.v 202)) → (¬ (s.v 80 < s.v 137)) → (¬ (s.v 84 < s.v 136)) → (¬ (s.v 80 < s.v 138)) → (¬ (s.v 12 < s.v 136)) → (¬ (s.v 136 < s.v 192)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
  have u16 : ¬ (bad s.v 9 136) := fun w => u7 (w.1 9 rfl)
  have u17 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u18 : ¬ (s.v 9 < s.v 80) := fun w => u7 (lt_trans w u17)
  have u19 : ¬ (bad s.v 9 82) := fun w => u18 (w.2 80 rfl)
  have u20 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u21 : ¬ (s.v 9 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u20) (not_lt.mp u7)) w
  have u22 : ¬ (bad s.v 9 204) := fun w => u21 (w.1 9 rfl)
  have u23 : ¬ (s.v 80 < s.v 204) := fun w => deduce58 s w u16 u19 u22
  have u24 : s.v 81 < s.v 136 := Classical.byContradiction (fun w => s.complete u7 u6 u14 w u0 u12 u11 u13 u8 u9 u10 u23)
  have u25 : ¬ (s.v 10 < s.v 81) := fun w => u6 (lt_trans w u24)
  have u26 : ¬ (bad s.v 10 85) := fun w => u25 (w.2 81 rfl)
  have u27 : ¬ (bad s.v 10 136) := fun w => u6 (w.1 10 rfl)
  have u28 : ¬ (s.v 10 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u15) (not_lt.mp u6)) w
  have u29 : ¬ (bad s.v 10 200) := fun w => u28 (w.2 192 rfl)
  have u30 : ¬ (s.v 82 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u15) (not_lt.mp u0)) w
  have u31 : ¬ (bad s.v 82 200) := fun w => u30 (w.2 192 rfl)
  have u32 : ¬ (s.v 9 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u15) (not_lt.mp u7)) w
  have u33 : ¬ (bad s.v 9 200) := fun w => u32 (w.2 192 rfl)
  have u34 : ¬ (bad s.v 9 140) := fun w => u7 (w.2 136 rfl)
  have u35 : ¬ (bad s.v 82 140) := fun w => u0 (w.2 136 rfl)
  have u36 : ¬ (s.h 136) := fun w => deduce31 s w u31 u33 u19 u34 u1 u35
  have u37 : ¬ (barred s.h 85 136) := fun w => u36 (w.2 136 rfl)
  have u38 : ¬ (bad s.v 9 84) := fun w => u18 (w.2 80 rfl)
  have u39 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u40 : s.v 8 < s.v 84 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u12) (not_lt.mp w)) u39)
  have u41 : ¬ (bad s.v 84 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u40
  have u42 : ¬ (bad s.v 84 136) := fun w => u12 (w.1 84 rfl)
  have u43 : ¬ (bad s.v 84 202) := fun w => u10 (w.1 80 rfl)
  have u44 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u39
  have u45 : ¬ (bad s.v 136 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u17
  have u46 : ¬ (barred s.h 202 136) := fun w => u36 (w.2 136 rfl)
  have u47 : barred s.h 202 84 := Classical.byContradiction (fun w => discard (s.stay 1 4 0 2 rfl 3 (by decide)) u38 u16 u3 u41 u42 u43 u44 u45 u5 u2 w u46)
  have u48 : s.h 84 := Classical.byContradiction (fun w => w (u47.2 84 rfl))
  have u49 : ¬ (barred s.h 85 200) := fun w => w.1 84 rfl u48
  have u50 : ¬ (bad s.v 136 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u39
  have u51 : ¬ (bad s.v 136 85) := fun w => not_lt_of_ge (le_of_lt (w.2 81 rfl)) u24
  have u52 : ¬ (bad s.v 136 200) := fun w => u15 (w.2 192 rfl)
  have u53 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u54 : ¬ (bad s.v 200 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u53
  have u55 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u56 : s.v 81 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u24 u55))
  have u57 : ¬ (bad s.v 200 85) := fun w => not_lt_of_ge (le_of_lt (w.2 81 rfl)) u56
  have u58 : ¬ (bad s.v 200 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u55
  exact discard (s.stay 2 5 0 0 rfl 1 (by decide)) u26 u27 u29 u4 u37 u49 u50 u51 u52 u54 u57 u58

theorem deduce72 (s : Obstruction) :
    (s.h 137) → (¬ (bad s.v 10 200)) → (¬ (bad s.v 200 141)) → (¬ (bad s.v 10 80)) → (¬ (bad s.v 10 141)) → (¬ (barred s.h 141 10)) → (¬ (bad s.v 80 200)) → (¬ (bad s.v 80 141)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7
  have u8 : ¬ (barred s.h 141 80) := fun w => w.1 137 rfl u0
  have u9 : ¬ (barred s.h 141 200) := fun w => w.1 137 rfl u0
  have u10 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u11 : ¬ (bad s.v 200 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u10
  have u12 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u13 : ¬ (bad s.v 200 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u12
  have u14 : bad s.v 80 10 := Classical.byContradiction (fun w => discard (s.stay 2 0 5 0 rfl 2 (by decide)) u3 u4 u1 w u7 u6 u5 u8 u9 u11 u13 u2)
  have u15 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  exact not_lt_of_ge (le_of_lt (u14.2 8 rfl)) u15

theorem deduce73 (s : Obstruction) :
    (s.v 82 < s.v 136) → (¬ (barred s.h 86 136)) → (¬ (barred s.h 86 9)) → (¬ (bad s.v 9 136)) → (¬ (bad s.v 9 200)) → (¬ (bad s.v 136 200)) → (¬ (bad s.v 204 137)) → (¬ (barred s.h 8 137)) → (¬ (bad s.v 82 137)) → (¬ (barred s.h 8 204)) → (¬ (barred s.h 82 204)) → (¬ (barred s.h 82 136)) → (¬ (bad s.v 9 82)) → (¬ (bad s.v 9 204)) → (¬ (barred s.h 82 9)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
  have u15 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u16 : s.v 82 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u0 u15))
  have u17 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u18 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u17
  have u19 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u20 : ¬ (bad s.v 136 82) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u19
  have u21 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u22 : ¬ (bad s.v 136 204) := fun w => u21 (w.1 136 rfl)
  have u23 : ¬ (bad s.v 204 82) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u16
  have u24 : ¬ (bad s.v 204 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u15
  have u25 : bad s.v 204 9 := Classical.byContradiction (fun w => discard (s.stay 1 2 0 4 rfl 1 (by decide)) u12 u3 u13 u14 u11 u10 u18 u20 u22 w u23 u24)
  have u26 : ¬ (s.v 9 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u25.1 200 rfl)) w
  have u27 : ¬ (s.v 9 < s.v 82) := fun w => u26 (lt_trans w u16)
  have u28 : ¬ (bad s.v 9 86) := fun w => u27 (w.2 82 rfl)
  have u29 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u30 : ¬ (bad s.v 82 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u29
  have u31 : ¬ (s.v 80 < s.v 204) := fun w => deduce58 s w u3 u12 u13
  have u32 : ¬ (bad s.v 82 204) := fun w => u31 (w.1 80 rfl)
  have u33 : ¬ (bad s.v 137 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u17
  have u34 : ¬ (bad s.v 137 82) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u0
  have u35 : ¬ (bad s.v 137 204) := fun w => u21 (w.1 136 rfl)
  have u36 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u37 : ¬ (bad s.v 204 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u36
  have u38 : barred s.h 8 82 := Classical.byContradiction (fun w => discard (s.stay 0 2 1 4 rfl 0 (by decide)) w u7 u9 u30 u8 u32 u33 u34 u35 u37 u23 u6)
  have u39 : s.h 82 := Classical.byContradiction (fun w => w (u38.2 82 rfl))
  have u40 : ¬ (barred s.h 86 200) := fun w => w.1 82 rfl u39
  have u41 : ¬ (bad s.v 136 86) := fun w => not_lt_of_ge (le_of_lt (w.2 82 rfl)) u0
  have u42 : ¬ (bad s.v 200 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u36
  have u43 : ¬ (bad s.v 200 86) := fun w => not_lt_of_ge (le_of_lt (w.2 82 rfl)) u16
  have u44 : ¬ (bad s.v 200 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u15
  exact discard (s.stay 1 6 0 0 rfl 1 (by decide)) u28 u3 u4 u2 u1 u40 u18 u41 u5 u42 u43 u44

theorem deduce74 (s : Obstruction) :
    (s.v 80 < s.v 138) → (¬ (barred s.h 206 136)) → (¬ (bad s.v 9 84)) → (¬ (bad s.v 9 138)) → (¬ (s.h 8)) → (¬ (bad s.v 80 206)) → (¬ (bad s.v 9 206)) → (¬ (bad s.v 9 80)) → (¬ (bad s.v 9 200)) → (¬ (bad s.v 9 136)) → (¬ (s.v 80 < s.v 192)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
  have u11 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u12 : s.v 8 < s.v 138 := Classical.byContradiction (fun w => w (lt_trans u11 u0))
  have u13 : ¬ (bad s.v 138 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u12
  have u14 : ¬ (bad s.v 138 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u0
  have u15 : ¬ (s.v 138 < s.v 192) := fun w => u10 (lt_trans u0 w)
  have u16 : ¬ (bad s.v 138 200) := fun w => u15 (w.2 192 rfl)
  exact deduce32 s u4 u5 u13 u14 u2 u3 u16 u1 u6 u7 u8 u9

theorem deduce75 (s : Obstruction) :
    (¬ (s.v 82 < s.v 136)) → (s.h 136) → (¬ (bad s.v 9 82)) → (¬ (bad s.v 9 140)) → (¬ (bad s.v 9 200)) → (¬ (s.v 136 < s.v 192)) → False := by
  intro u0 u1 u2 u3 u4 u5
  have u6 : ¬ (s.v 82 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u5) (not_lt.mp u0)) w
  have u7 : ¬ (bad s.v 82 200) := fun w => u6 (w.2 192 rfl)
  have u8 : ¬ (bad s.v 82 140) := fun w => u0 (w.2 136 rfl)
  have u9 : bad s.v 82 9 := Classical.byContradiction (fun w => deduce31 s u1 u7 u4 u2 u3 w u8)
  have u10 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u11 : s.v 8 < s.v 82 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp w)) u10)
  exact not_lt_of_ge (le_of_lt (u9.2 8 rfl)) u11

theorem deduce76 (s : Obstruction) :
    (¬ (barred s.h 8 204)) → (s.v 82 < s.v 136) → (¬ (barred s.h 8 137)) → (¬ (bad s.v 82 137)) → (¬ (barred s.h 86 9)) → (¬ (bad s.v 9 136)) → (¬ (bad s.v 9 200)) → (¬ (bad s.v 136 200)) → (¬ (bad s.v 204 137)) → (¬ (barred s.h 82 204)) → (¬ (barred s.h 82 136)) → (¬ (bad s.v 9 82)) → (¬ (bad s.v 9 204)) → (¬ (barred s.h 82 9)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have u14 : barred s.h 86 136 := Classical.byContradiction (fun w => deduce73 s u1 w u4 u5 u6 u7 u8 u2 u3 u0 u9 u10 u11 u12 u13)
  have u15 : ¬ (s.h 82) := fun w => u14.1 82 rfl w
  have u16 : ¬ (barred s.h 8 82) := fun w => u15 (w.2 82 rfl)
  have u17 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u18 : ¬ (bad s.v 82 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u17
  have u19 : ¬ (s.v 80 < s.v 204) := fun w => deduce58 s w u5 u11 u12
  have u20 : ¬ (bad s.v 82 204) := fun w => u19 (w.1 80 rfl)
  have u21 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u22 : ¬ (bad s.v 137 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u21
  have u23 : ¬ (bad s.v 137 82) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u1
  have u24 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u25 : ¬ (bad s.v 137 204) := fun w => u24 (w.1 136 rfl)
  have u26 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u27 : ¬ (bad s.v 204 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u26
  have u28 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u29 : s.v 82 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u1 u28))
  have u30 : ¬ (bad s.v 204 82) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u29
  exact discard (s.stay 0 2 1 4 rfl 0 (by decide)) u16 u2 u0 u18 u3 u20 u22 u23 u25 u27 u30 u8

theorem deduce77 (s : Obstruction) :
    (s.h 204) → (¬ (barred s.h 206 9)) → (¬ (bad s.v 9 206)) → (¬ (bad s.v 9 80)) → (¬ (bad s.v 80 206)) → (¬ (bad s.v 9 136)) → False := by
  intro u0 u1 u2 u3 u4 u5
  have u6 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u7 : ¬ (bad s.v 80 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u6
  have u8 : ¬ (bad s.v 80 136) := fun w => deduce12 s w
  have u9 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u10 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u9
  have u11 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u12 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u11
  have u13 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u14 : ¬ (bad s.v 136 206) := fun w => u13 (w.2 204 rfl)
  have u15 : ¬ (barred s.h 206 80) := fun w => w.1 204 rfl u0
  have u16 : ¬ (barred s.h 206 136) := fun w => w.1 204 rfl u0
  exact discard (s.stay 1 0 0 6 rfl 3 (by decide)) u3 u5 u2 u7 u8 u4 u10 u12 u14 u1 u15 u16

theorem deduce78 (s : Obstruction) :
    (s.v 80 < s.v 137) → (¬ (bad s.v 204 137)) → (¬ (barred s.h 80 8)) → (¬ (barred s.h 80 9)) → (¬ (barred s.h 80 136)) → (¬ (bad s.v 9 80)) → (¬ (barred s.h 84 9)) → (¬ (barred s.h 84 202)) → (¬ (barred s.h 84 136)) → (¬ (s.v 9 < s.v 136)) → (¬ (barred s.h 80 202)) → (¬ (barred s.h 80 141)) → (¬ (bad s.v 10 80)) → (¬ (barred s.h 80 10)) → (¬ (barred s.h 80 200)) → (¬ (barred s.h 80 137)) → (¬ (barred s.h 80 204)) → (¬ (bad s.v 10 137)) → (¬ (bad s.v 10 204)) → (¬ (barred s.h 84 10)) → (¬ (barred s.h 84 137)) → (¬ (barred s.h 84 200)) → (¬ (bad s.v 10 84)) → (¬ (barred s.h 80 206)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23
  have u24 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u25 : s.v 8 < s.v 137 := Classical.byContradiction (fun w => w (lt_trans u24 u0))
  have u26 : ¬ (bad s.v 137 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u25
  have u27 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u28 : ¬ (bad s.v 137 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u27
  have u29 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u30 : ¬ (bad s.v 137 204) := fun w => u29 (w.1 136 rfl)
  have u31 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u32 : ¬ (bad s.v 204 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u31
  have u33 : bad s.v 204 10 := Classical.byContradiction (fun w => discard (s.stay 2 0 1 4 rfl 1 (by decide)) u12 u17 u18 u13 u15 u16 u26 u28 u30 w u32 u1)
  have u34 : ¬ (s.v 10 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u33.1 200 rfl)) w
  have u35 : ¬ (bad s.v 10 200) := fun w => u34 (w.1 10 rfl)
  have u36 : ¬ (bad s.v 137 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u0
  have u37 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u38 : ¬ (bad s.v 200 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u37
  have u39 : ¬ (bad s.v 200 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u31
  have u40 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u41 : ¬ (bad s.v 200 137) := fun w => not_lt_of_ge (le_of_lt (w.2 136 rfl)) u40
  have u42 : bad s.v 137 200 := Classical.byContradiction (fun w => discard (s.stay 2 4 1 0 rfl 1 (by decide)) u22 u17 u35 u19 u20 u21 u26 u36 w u38 u39 u41)
  have u43 : s.v 137 < s.v 192 := Classical.byContradiction (fun w => w (u42.2 192 rfl))
  have u44 : ¬ (s.v 137 < s.v 200) := fun w => deduce62 s u0 u12 u23 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 w u43 u13 u14 u15 u16 u17 u18
  exact u44 (u42.1 137 rfl)

theorem deduce79 (s : Obstruction) :
    (¬ (s.v 80 < s.v 192)) → (¬ (bad s.v 10 200)) → (¬ (bad s.v 10 80)) → (¬ (bad s.v 10 141)) → (¬ (barred s.h 141 10)) → (s.h 137) → (¬ (bad s.v 200 141)) → (¬ (bad s.v 9 200)) → (¬ (barred s.h 82 140)) → (¬ (bad s.v 9 82)) → (¬ (bad s.v 9 140)) → (¬ (barred s.h 82 9)) → (¬ (barred s.h 82 200)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
  have u13 : ¬ (bad s.v 80 200) := fun w => u0 (w.2 192 rfl)
  have u14 : bad s.v 80 141 := Classical.byContradiction (fun w => deduce72 s u5 u1 u6 u2 u3 u4 u13 w)
  have u15 : ¬ (s.v 80 < s.v 140) := fun w => deduce70 s w u7 u12 u8 u9 u10 u11 u0
  exact u15 (u14.2 140 rfl)

theorem deduce80 (s : Obstruction) :
    (s.v 80 < s.v 192) → (¬ (bad s.v 204 137)) → (¬ (barred s.h 82 204)) → (¬ (barred s.h 82 137)) → (¬ (bad s.v 8 204)) → (s.v 82 < s.v 136) → (¬ (barred s.h 82 8)) → (¬ (s.v 80 < s.v 137)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7
  have u8 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u9 : s.v 8 < s.v 192 := Classical.byContradiction (fun w => w (lt_trans u8 u0))
  have u10 : ¬ (s.q = 0) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.1 w).2.2)) u9
  have u11 : ¬ (s.v 0 < s.v 80) := fun w => deduce2 s w u10
  have u12 : ¬ (s.v 0 < s.v 137) := fun w => not_lt_of_ge (le_trans (not_lt.mp u7) (not_lt.mp u11)) w
  have u13 : ¬ (bad s.v 8 137) := fun w => u12 (w.1 0 rfl)
  have u14 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u15 : ¬ (bad s.v 137 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u14
  have u16 : ¬ (bad s.v 137 82) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u5
  have u17 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u18 : ¬ (bad s.v 137 204) := fun w => u17 (w.1 136 rfl)
  have u19 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u20 : ¬ (bad s.v 204 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u19
  have u21 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u22 : s.v 82 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u5 u21))
  have u23 : ¬ (bad s.v 204 82) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u22
  have u24 : bad s.v 8 82 := Classical.byContradiction (fun w => discard (s.stay 0 2 1 4 rfl 1 (by decide)) w u13 u4 u6 u3 u2 u15 u16 u18 u20 u23 u1)
  have u25 : s.v 0 < s.v 82 := Classical.byContradiction (fun w => w (u24.1 0 rfl))
  have u26 : ¬ (s.q = 1) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.1 w).2.2)) u0
  have u27 : s.v 0 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u25 u22))
  have u28 : ¬ (s.q = 3) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.2 w).1)) u27
  have u29 : s.q = 2 := Classical.byContradiction (fun w => u28 (Or.resolve_left (Or.resolve_left (Or.resolve_left s.up.1 u10) u26) w))
  have u30 : ¬ (s.v 0 < s.v 136) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.1 u29).1)) w
  exact u30 (lt_trans u25 u5)

theorem deduce81 (s : Obstruction) :
    (¬ (bad s.v 204 137)) → (¬ (s.v 10 < s.v 136)) → (¬ (barred s.h 141 10)) → (¬ (bad s.v 9 200)) → (¬ (barred s.h 82 140)) → (¬ (barred s.h 82 9)) → (¬ (barred s.h 82 200)) → (¬ (barred s.h 82 204)) → (¬ (barred s.h 82 137)) → (s.v 82 < s.v 136) → (¬ (barred s.h 82 8)) → (¬ (barred s.h 8 204)) → (¬ (barred s.h 86 9)) → (¬ (bad s.v 136 200)) → (¬ (barred s.h 82 136)) → (¬ (barred s.h 80 8)) → (¬ (barred s.h 80 9)) → (¬ (barred s.h 80 136)) → (¬ (bad s.v 9 80)) → (¬ (barred s.h 84 9)) → (¬ (barred s.h 84 202)) → (¬ (barred s.h 84 136)) → (¬ (s.v 9 < s.v 136)) → (¬ (barred s.h 80 202)) → (¬ (barred s.h 80 141)) → (¬ (barred s.h 80 10)) → (¬ (barred s.h 80 200)) → (¬ (barred s.h 80 137)) → (¬ (barred s.h 80 204)) → (¬ (barred s.h 84 10)) → (¬ (barred s.h 84 137)) → (¬ (barred s.h 84 200)) → (¬ (barred s.h 80 206)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32
  have u33 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u34 : ¬ (s.v 9 < s.v 80) := fun w => u22 (lt_trans w u33)
  have u35 : ¬ (bad s.v 9 82) := fun w => u34 (w.2 80 rfl)
  have u36 : ¬ (bad s.v 9 136) := fun w => u22 (w.1 9 rfl)
  have u37 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u38 : ¬ (s.v 9 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u37) (not_lt.mp u22)) w
  have u39 : ¬ (bad s.v 9 204) := fun w => u38 (w.1 9 rfl)
  have u40 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u41 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u40
  have u42 : ¬ (bad s.v 136 82) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u33
  have u43 : ¬ (bad s.v 136 204) := fun w => u37 (w.1 136 rfl)
  have u44 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u45 : s.v 82 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u9 u44))
  have u46 : ¬ (bad s.v 204 82) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u45
  have u47 : ¬ (bad s.v 204 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u44
  have u48 : bad s.v 204 9 := Classical.byContradiction (fun w => discard (s.stay 1 2 0 4 rfl 1 (by decide)) u35 u36 u39 u5 u14 u7 u41 u42 u43 w u46 u47)
  have u49 : ¬ (s.v 8 < s.v 204) := fun w => not_lt_of_ge (le_of_lt (u48.2 8 rfl)) w
  have u50 : ¬ (bad s.v 8 204) := fun w => u49 (w.1 8 rfl)
  have u51 : ¬ (s.v 10 < s.v 80) := fun w => u1 (lt_trans w u33)
  have u52 : ¬ (bad s.v 10 80) := fun w => u51 (w.1 10 rfl)
  have u53 : ¬ (bad s.v 10 137) := fun w => u1 (w.2 136 rfl)
  have u54 : ¬ (s.v 10 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u37) (not_lt.mp u1)) w
  have u55 : ¬ (bad s.v 10 204) := fun w => u54 (w.1 10 rfl)
  have u56 : ¬ (bad s.v 10 84) := fun w => u51 (w.2 80 rfl)
  have u57 : ¬ (s.v 80 < s.v 137) := fun w => deduce78 s w u0 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u52 u25 u26 u27 u28 u53 u55 u29 u30 u31 u56 u32
  have u58 : ¬ (s.v 80 < s.v 192) := fun w => deduce80 s w u0 u7 u8 u50 u9 u10 u57
  have u59 : ¬ (s.v 10 < s.v 137) := fun w => not_lt_of_ge (le_trans (not_lt.mp u57) (not_lt.mp u51)) w
  have u60 : ¬ (bad s.v 10 141) := fun w => u59 (w.2 137 rfl)
  have u61 : ¬ (bad s.v 82 137) := fun w => u57 (w.1 80 rfl)
  have u62 : barred s.h 8 137 := Classical.byContradiction (fun w => deduce76 s u11 u9 w u61 u12 u36 u3 u13 u0 u7 u14 u35 u39 u5)
  have u63 : s.h 137 := Classical.byContradiction (fun w => w (u62.2 137 rfl))
  have u64 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u65 : s.v 137 < s.v 200 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u57)) u64)
  have u66 : ¬ (bad s.v 200 141) := fun w => not_lt_of_ge (le_of_lt (w.2 137 rfl)) u65
  have u67 : ¬ (bad s.v 9 140) := fun w => u22 (w.2 136 rfl)
  have u68 : bad s.v 10 200 := Classical.byContradiction (fun w => deduce79 s u58 w u52 u60 u2 u63 u66 u3 u4 u35 u67 u5 u6)
  have u69 : ¬ (s.v 136 < s.v 192) := fun w => u58 (lt_trans u33 w)
  have u70 : ¬ (s.v 10 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u69) (not_lt.mp u1)) w
  exact u70 (u68.2 192 rfl)

theorem deduce82 (s : Obstruction) :
    (s.v 81 < s.v 136) → (¬ (barred s.h 81 138)) → (¬ (bad s.v 204 138)) → (¬ (bad s.v 8 204)) → (¬ (barred s.h 81 204)) → (¬ (bad s.v 8 138)) → (¬ (barred s.h 81 8)) → (¬ (s.v 0 < s.v 136)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7
  have u8 : ¬ (s.v 0 < s.v 81) := fun w => u7 (lt_trans w u0)
  have u9 : ¬ (bad s.v 8 81) := fun w => u8 (w.1 0 rfl)
  have u10 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u11 : ¬ (bad s.v 138 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u10
  have u12 : ¬ (bad s.v 138 81) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u0
  have u13 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u14 : ¬ (bad s.v 138 204) := fun w => u13 (w.1 136 rfl)
  have u15 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u16 : ¬ (bad s.v 204 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u15
  have u17 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u18 : s.v 81 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u0 u17))
  have u19 : ¬ (bad s.v 204 81) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u18
  exact discard (s.stay 0 1 2 4 rfl 1 (by decide)) u9 u5 u3 u6 u1 u4 u11 u12 u14 u16 u19 u2

theorem deduce83 (s : Obstruction) :
    (bad s.v 136 14) → (¬ (bad s.v 137 200)) → (¬ (barred s.h 80 200)) → (¬ (bad s.v 200 14)) → (¬ (bad s.v 14 80)) → (¬ (bad s.v 137 14)) → (¬ (barred s.h 80 14)) → (¬ (barred s.h 80 137)) → (¬ (s.v 128 < s.v 200)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8
  have u9 : ¬ (s.v 14 < s.v 136) := fun w => not_lt_of_ge (le_of_lt (u0.1 136 rfl)) w
  have u10 : ¬ (bad s.v 14 137) := fun w => u9 (w.2 136 rfl)
  have u11 : ¬ (s.v 14 < s.v 128) := fun w => not_lt_of_ge (le_of_lt (u0.1 128 rfl)) w
  have u12 : ¬ (s.v 14 < s.v 200) := fun w => not_lt_of_ge (le_trans (not_lt.mp u8) (not_lt.mp u11)) w
  have u13 : ¬ (bad s.v 14 200) := fun w => u12 (w.1 14 rfl)
  have u14 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u15 : ¬ (bad s.v 137 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u14
  have u16 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u17 : ¬ (bad s.v 200 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u16
  have u18 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u19 : ¬ (bad s.v 200 137) := fun w => not_lt_of_ge (le_of_lt (w.2 136 rfl)) u18
  exact discard (s.stay 6 0 1 0 rfl 1 (by decide)) u4 u10 u13 u6 u7 u2 u5 u15 u1 u3 u17 u19

theorem deduce84 (s : Obstruction) :
    (s.h 80) → (¬ (bad s.v 136 200)) → (¬ (barred s.h 80 8)) → (¬ (barred s.h 80 10)) → (¬ (barred s.h 84 10)) → (¬ (barred s.h 141 10)) → (¬ (bad s.v 9 200)) → (¬ (barred s.h 82 9)) → (s.v 82 < s.v 136) → (¬ (barred s.h 82 8)) → (¬ (barred s.h 8 204)) → (¬ (barred s.h 86 9)) → (¬ (barred s.h 80 9)) → (¬ (bad s.v 9 80)) → (¬ (barred s.h 84 9)) → (¬ (s.v 9 < s.v 136)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
  have u16 : ¬ (barred s.h 84 11) := fun w => w.1 80 rfl u0
  have u17 : ¬ (bad s.v 11 136) := fun w => u15 (w.1 9 rfl)
  have u18 : ¬ (barred s.h 84 136) := fun w => w.1 80 rfl u0
  have u19 : ¬ (barred s.h 84 200) := fun w => w.1 80 rfl u0
  have u20 : ¬ (barred s.h 80 136) := fun w => w.1 80 rfl u0
  have u21 : ¬ (barred s.h 80 11) := fun w => w.1 80 rfl u0
  have u22 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u23 : ¬ (s.v 9 < s.v 80) := fun w => u15 (lt_trans w u22)
  have u24 : ¬ (bad s.v 11 80) := fun w => u23 (w.1 9 rfl)
  have u25 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u26 : ¬ (s.v 9 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u25) (not_lt.mp u15)) w
  have u27 : ¬ (bad s.v 11 204) := fun w => u26 (w.1 9 rfl)
  have u28 : ¬ (barred s.h 80 204) := fun w => w.1 80 rfl u0
  have u29 : ¬ (s.v 10 < s.v 136) := fun w => deduce41 s w u16 u17 u1 u18 u19 u20 u21 u24 u27 u28
  have u30 : ¬ (bad s.v 14 136) := fun w => u29 (w.1 10 rfl)
  have u31 : ¬ (s.v 10 < s.v 80) := fun w => u29 (lt_trans w u22)
  have u32 : ¬ (bad s.v 14 80) := fun w => u31 (w.1 10 rfl)
  have u33 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u34 : ¬ (barred s.h 82 140) := fun w => w.1 80 rfl u0
  have u35 : ¬ (barred s.h 82 200) := fun w => w.1 80 rfl u0
  have u36 : ¬ (barred s.h 82 204) := fun w => w.1 80 rfl u0
  have u37 : ¬ (barred s.h 82 137) := fun w => w.1 80 rfl u0
  have u38 : ¬ (barred s.h 82 136) := fun w => w.1 80 rfl u0
  have u39 : ¬ (barred s.h 84 202) := fun w => w.1 80 rfl u0
  have u40 : ¬ (barred s.h 80 202) := fun w => w.1 80 rfl u0
  have u41 : ¬ (barred s.h 80 141) := fun w => w.1 80 rfl u0
  have u42 : ¬ (barred s.h 80 200) := fun w => w.1 80 rfl u0
  have u43 : ¬ (barred s.h 80 137) := fun w => w.1 80 rfl u0
  have u44 : ¬ (barred s.h 84 137) := fun w => w.1 80 rfl u0
  have u45 : ¬ (barred s.h 80 206) := fun w => w.1 80 rfl u0
  have u46 : bad s.v 204 137 := Classical.byContradiction (fun w => deduce81 s w u29 u5 u6 u34 u7 u35 u36 u37 u8 u9 u10 u11 u1 u38 u2 u12 u20 u13 u14 u39 u18 u15 u40 u41 u3 u42 u43 u28 u4 u44 u19 u45)
  have u47 : ¬ (s.v 137 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u46.1 200 rfl)) w
  have u48 : ¬ (bad s.v 137 200) := fun w => u47 (w.1 137 rfl)
  have u49 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u50 : s.v 80 < s.v 137 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u47) (not_lt.mp w)) u49)
  have u51 : ¬ (bad s.v 137 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u50
  have u52 : s.v 8 < s.v 137 := Classical.byContradiction (fun w => w (lt_trans u33 u50))
  have u53 : ¬ (bad s.v 137 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u52
  have u54 : s.v 136 < s.v 192 := Classical.byContradiction (fun w => deduce40 s u29 u48 u51 u53 u19 u4 u44 w)
  have u55 : s.v 80 < s.v 192 := Classical.byContradiction (fun w => w (lt_trans u22 u54))
  have u56 : s.v 8 < s.v 192 := Classical.byContradiction (fun w => w (lt_trans u33 u55))
  have u57 : ¬ (s.q = 0) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.1 w).2.2)) u56
  have u58 : ¬ (s.v 0 < s.v 80) := fun w => deduce2 s w u57
  have u59 : ¬ (s.p = 2) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.2 w).2.1)) u8
  have u60 : s.p = 1 := Classical.byContradiction (fun w => u59 (Or.resolve_left s.down.1 w))
  have u61 : ¬ (s.v 80 < s.v 138) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 u60).2.1)) w
  have u62 : ¬ (s.v 0 < s.v 138) := fun w => not_lt_of_ge (le_trans (not_lt.mp u61) (not_lt.mp u58)) w
  have u63 : ¬ (bad s.v 8 138) := fun w => u62 (w.1 0 rfl)
  have u64 : ¬ (barred s.h 80 205) := fun w => w.1 80 rfl u0
  have u65 : ¬ (bad s.v 8 80) := fun w => u58 (w.1 0 rfl)
  have u66 : ¬ (bad s.v 9 82) := fun w => u23 (w.2 80 rfl)
  have u67 : ¬ (bad s.v 9 136) := fun w => u15 (w.1 9 rfl)
  have u68 : ¬ (bad s.v 9 204) := fun w => u26 (w.1 9 rfl)
  have u69 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u70 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u69
  have u71 : ¬ (bad s.v 136 82) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u22
  have u72 : ¬ (bad s.v 136 204) := fun w => u25 (w.1 136 rfl)
  have u73 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u74 : s.v 82 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u8 u73))
  have u75 : ¬ (bad s.v 204 82) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u74
  have u76 : ¬ (bad s.v 204 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u73
  have u77 : bad s.v 204 9 := Classical.byContradiction (fun w => discard (s.stay 1 2 0 4 rfl 1 (by decide)) u66 u67 u68 u7 u38 u36 u70 u71 u72 w u75 u76)
  have u78 : ¬ (s.v 8 < s.v 204) := fun w => not_lt_of_ge (le_of_lt (u77.2 8 rfl)) w
  have u79 : ¬ (bad s.v 8 205) := fun w => u78 (w.2 204 rfl)
  have u80 : ¬ (barred s.h 80 138) := fun w => w.1 80 rfl u0
  have u81 : ¬ (bad s.v 10 136) := fun w => u29 (w.1 10 rfl)
  have u82 : ¬ (bad s.v 10 80) := fun w => u31 (w.1 10 rfl)
  have u83 : ¬ (s.v 10 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u25) (not_lt.mp u29)) w
  have u84 : ¬ (bad s.v 10 205) := fun w => u83 (w.2 204 rfl)
  have u85 : ¬ (s.v 136 < s.v 201) := fun w => deduce68 s w u63 u64 u2 u65 u79 u80 u81 u82 u3 u20 u84 u61
  have u86 : ¬ (s.v 10 < s.v 201) := fun w => not_lt_of_ge (le_trans (not_lt.mp u85) (not_lt.mp u29)) w
  have u87 : ¬ (bad s.v 14 201) := fun w => u86 (w.1 10 rfl)
  have u88 : ¬ (barred s.h 80 14) := fun w => w.1 80 rfl u0
  have u89 : ¬ (barred s.h 80 201) := fun w => w.1 80 rfl u0
  have u90 : ¬ (bad s.v 10 84) := fun w => u31 (w.2 80 rfl)
  have u91 : ¬ (bad s.v 10 137) := fun w => u29 (w.2 136 rfl)
  have u92 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u93 : ¬ (bad s.v 200 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u92
  have u94 : ¬ (bad s.v 200 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u49
  have u95 : ¬ (bad s.v 200 137) := fun w => not_lt_of_ge (le_of_lt (w.2 136 rfl)) u73
  have u96 : bad s.v 10 200 := Classical.byContradiction (fun w => discard (s.stay 2 4 1 0 rfl 1 (by decide)) u90 u91 w u4 u44 u19 u53 u51 u48 u93 u94 u95)
  have u97 : s.v 10 < s.v 200 := Classical.byContradiction (fun w => w (u96.1 10 rfl))
  have u98 : ¬ (bad s.v 200 14) := fun w => not_lt_of_ge (le_of_lt (w.2 10 rfl)) u97
  have u99 : s.v 10 < s.v 137 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u47) (not_lt.mp w)) u97)
  have u100 : ¬ (bad s.v 137 14) := fun w => not_lt_of_ge (le_of_lt (w.2 10 rfl)) u99
  have u101 : s.q = 3 := Classical.byContradiction (fun w => deduce30 s u54 w)
  have u102 : ¬ (s.v 128 < s.v 200) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.2 u101).2.2)) w
  have u103 : ¬ (bad s.v 136 14) := fun w => deduce83 s w u48 u42 u98 u32 u100 u88 u43 u102
  have u104 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u22
  have u105 : ¬ (bad s.v 136 201) := fun w => u85 (w.1 136 rfl)
  have u106 : ¬ (bad s.v 201 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u49
  have u107 : ¬ (bad s.v 201 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u73
  have u108 : bad s.v 201 14 := Classical.byContradiction (fun w => discard (s.stay 6 0 0 1 rfl 1 (by decide)) u32 u30 u87 u88 u20 u89 u103 u104 u105 w u106 u107)
  have u109 : ¬ (s.v 14 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u108.1 200 rfl)) w
  have u110 : ¬ (bad s.v 14 200) := fun w => u109 (w.1 14 rfl)
  have u111 : ¬ (barred s.h 81 14) := fun w => w.1 80 rfl u0
  have u112 : ¬ (barred s.h 81 136) := fun w => w.1 80 rfl u0
  have u113 : ¬ (barred s.h 81 200) := fun w => w.1 80 rfl u0
  have u114 : ¬ (bad s.v 136 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u22
  have u115 : ¬ (bad s.v 200 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u49
  have u116 : ¬ (bad s.v 200 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u73
  have u117 : bad s.v 14 81 := Classical.byContradiction (fun w => discard (s.stay 6 1 0 0 rfl 1 (by decide)) w u30 u110 u111 u112 u113 u103 u114 u1 u98 u115 u116)
  have u118 : ¬ (s.v 14 < s.v 80) := fun w => u109 (lt_trans w u49)
  exact u118 (u117.2 80 rfl)

theorem deduce85 (s : Obstruction) :
    (s.h 138) → (¬ (bad s.v 80 200)) → (¬ (barred s.h 142 9)) → (¬ (bad s.v 9 80)) → (¬ (bad s.v 9 200)) → (¬ (bad s.v 200 142)) → (¬ (bad s.v 80 142)) → (¬ (bad s.v 9 142)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7
  have u8 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u9 : ¬ (bad s.v 80 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u8
  have u10 : ¬ (barred s.h 142 80) := fun w => w.1 138 rfl u0
  have u11 : ¬ (barred s.h 142 200) := fun w => w.1 138 rfl u0
  have u12 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u13 : ¬ (bad s.v 200 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u12
  have u14 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u15 : ¬ (bad s.v 200 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u14
  exact discard (s.stay 1 0 6 0 rfl 2 (by decide)) u3 u7 u4 u9 u6 u1 u2 u10 u11 u13 u15 u5

theorem deduce86 (s : Obstruction) :
    (s.q = 3) → (¬ (barred s.h 139 80)) → (¬ (bad s.v 80 204)) → (¬ (barred s.h 139 204)) → (¬ (bad s.v 8 204)) → (¬ (barred s.h 139 8)) → (¬ (barred s.h 204 80)) → (¬ (bad s.v 9 138)) → (¬ (barred s.h 204 9)) → (¬ (bad s.v 9 80)) → (¬ (bad s.v 9 204)) → (¬ (barred s.h 205 8)) → (¬ (bad s.v 80 205)) → (¬ (barred s.h 205 80)) → (¬ (bad s.v 8 205)) → (¬ (barred s.h 142 9)) → (¬ (bad s.v 9 200)) → (¬ (bad s.v 9 142)) → (¬ (s.v 80 < s.v 138)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
  have u19 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u20 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u21 : ¬ (s.v 0 < s.v 200) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.2 u0).1)) w
  have u22 : ¬ (s.v 0 < s.v 136) := fun w => u21 (lt_trans w u20)
  have u23 : ¬ (s.v 0 < s.v 80) := fun w => u22 (lt_trans w u19)
  have u24 : ¬ (bad s.v 8 80) := fun w => u23 (w.1 0 rfl)
  have u25 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u26 : ¬ (bad s.v 80 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u25
  have u27 : ¬ (bad s.v 80 138) := fun w => u18 (w.1 80 rfl)
  have u28 : ¬ (bad s.v 138 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u19
  have u29 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u30 : ¬ (bad s.v 138 204) := fun w => u29 (w.1 136 rfl)
  have u31 : ¬ (s.v 64 < s.v 200) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.2 u0).2.1)) w
  have u32 : ¬ (bad s.v 80 200) := fun w => u31 (w.1 64 rfl)
  have u33 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u34 : s.v 138 < s.v 200 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u18)) u33)
  have u35 : ¬ (bad s.v 200 142) := fun w => not_lt_of_ge (le_of_lt (w.2 138 rfl)) u34
  have u36 : ¬ (bad s.v 80 142) := fun w => u18 (w.2 138 rfl)
  have u37 : ¬ (s.h 138) := fun w => deduce85 s w u32 u15 u9 u16 u35 u36 u17
  have u38 : ¬ (barred s.h 204 138) := fun w => u37 (w.2 138 rfl)
  have u39 : bad s.v 138 9 := Classical.byContradiction (fun w => discard (s.stay 1 0 2 4 rfl 3 (by decide)) u9 u7 u10 u26 u27 u2 w u28 u30 u8 u6 u38)
  have u40 : ¬ (s.v 8 < s.v 138) := fun w => not_lt_of_ge (le_of_lt (u39.2 8 rfl)) w
  have u41 : ¬ (bad s.v 8 139) := fun w => u40 (w.2 138 rfl)
  have u42 : ¬ (bad s.v 80 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u25
  have u43 : ¬ (bad s.v 80 139) := fun w => u18 (w.2 138 rfl)
  have u44 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u45 : ¬ (bad s.v 204 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u44
  have u46 : ¬ (bad s.v 204 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u33
  have u47 : ¬ (s.v 0 < s.v 138) := fun w => not_lt_of_ge (le_trans (not_lt.mp u18) (not_lt.mp u23)) w
  have u48 : ¬ (bad s.v 8 138) := fun w => u47 (w.1 0 rfl)
  have u49 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u50 : ¬ (bad s.v 138 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u49
  have u51 : ¬ (barred s.h 205 138) := fun w => u37 (w.2 138 rfl)
  have u52 : bad s.v 138 205 := Classical.byContradiction (fun w => discard (s.stay 0 0 2 5 rfl 3 (by decide)) u24 u48 u14 u42 u27 u12 u50 u28 w u11 u13 u51)
  have u53 : s.v 138 < s.v 204 := Classical.byContradiction (fun w => w (u52.2 204 rfl))
  have u54 : ¬ (bad s.v 204 139) := fun w => not_lt_of_ge (le_of_lt (w.2 138 rfl)) u53
  exact discard (s.stay 0 0 3 4 rfl 2 (by decide)) u24 u41 u4 u42 u43 u2 u5 u1 u3 u45 u46 u54

theorem deduce87 (s : Obstruction) :
    (¬ (bad s.v 8 80)) → (¬ (bad s.v 8 139)) → (¬ (bad s.v 80 204)) → (¬ (barred s.h 139 80)) → (¬ (bad s.v 80 139)) → (¬ (bad s.v 8 204)) → (¬ (barred s.h 139 8)) → (¬ (barred s.h 139 204)) → (¬ (barred s.h 205 8)) → (¬ (bad s.v 80 205)) → (¬ (barred s.h 205 80)) → (¬ (barred s.h 205 138)) → (¬ (bad s.v 8 205)) → (¬ (bad s.v 80 138)) → (¬ (bad s.v 8 138)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
  have u15 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u16 : ¬ (bad s.v 80 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u15
  have u17 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u18 : ¬ (bad s.v 204 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u17
  have u19 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u20 : ¬ (bad s.v 204 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u19
  have u21 : bad s.v 204 139 := Classical.byContradiction (fun w => discard (s.stay 0 0 3 4 rfl 2 (by decide)) u0 u1 u5 u16 u4 u2 u6 u3 u7 u18 u20 w)
  have u22 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u23 : ¬ (bad s.v 138 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u22
  have u24 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u25 : ¬ (bad s.v 138 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u24
  have u26 : bad s.v 138 205 := Classical.byContradiction (fun w => discard (s.stay 0 0 2 5 rfl 3 (by decide)) u0 u14 u12 u16 u13 u9 u23 u25 w u8 u10 u11)
  have u27 : s.v 138 < s.v 204 := Classical.byContradiction (fun w => w (u26.2 204 rfl))
  exact not_lt_of_ge (le_of_lt (u21.2 138 rfl)) u27

theorem deduce88 (s : Obstruction) :
    (bad s.v 8 80) → False := by
  intro u0
  have u1 : s.v 0 < s.v 80 := Classical.byContradiction (fun w => w (u0.1 0 rfl))
  have u2 : s.q = 0 := Classical.byContradiction (fun w => deduce2 s u1 w)
  have u3 : s.v 8 < s.v 64 := Classical.byContradiction (fun w => w (u0.2 64 rfl))
  exact not_lt_of_ge (le_of_lt ((s.up.2.1 u2).1)) u3

theorem deduce89 (s : Obstruction) :
    (s.h 8) → (¬ (bad s.v 200 139)) → (¬ (bad s.v 139 12)) → (¬ (bad s.v 139 200)) → (¬ (bad s.v 80 139)) → (¬ (bad s.v 139 80)) → (¬ (bad s.v 80 200)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : ¬ (barred s.h 12 80) := fun w => w.1 8 rfl u0
  have u8 : ¬ (barred s.h 12 139) := fun w => w.1 8 rfl u0
  have u9 : ¬ (barred s.h 12 200) := fun w => w.1 8 rfl u0
  have u10 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u11 : ¬ (bad s.v 80 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u10
  have u12 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u13 : ¬ (bad s.v 200 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u12
  have u14 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u15 : ¬ (bad s.v 200 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u14
  exact discard (s.stay 4 0 3 0 rfl 0 (by decide)) u7 u8 u9 u11 u4 u6 u2 u5 u3 u13 u15 u1

theorem deduce90 (s : Obstruction) :
    (s.v 9 < s.v 204) → False := by
  intro u0
  have u1 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u2 : s.v 9 < s.v 136 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u1) (not_lt.mp w)) u0)
  have u3 : ¬ (s.p = 2) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.2 w).1)) u2
  have u4 : s.p = 1 := Classical.byContradiction (fun w => u3 (Or.resolve_left s.down.1 w))
  have u5 : ¬ (s.v 9 < s.v 80) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 u4).1)) w
  have u6 : ¬ (s.v 80 < s.v 204) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 u4).2.2)) w
  exact not_lt_of_ge (le_trans (not_lt.mp u6) (not_lt.mp u5)) u0

theorem deduce91 (s : Obstruction) :
    (s.h 8) → (¬ (bad s.v 138 9)) → (¬ (bad s.v 80 138)) → (¬ (bad s.v 204 138)) → (¬ (bad s.v 204 9)) → (¬ (bad s.v 80 204)) → False := by
  intro u0 u1 u2 u3 u4 u5
  have u6 : ¬ (barred s.h 9 80) := fun w => w.1 8 rfl u0
  have u7 : ¬ (barred s.h 9 138) := fun w => w.1 8 rfl u0
  have u8 : ¬ (barred s.h 9 204) := fun w => w.1 8 rfl u0
  have u9 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u10 : ¬ (bad s.v 138 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u9
  have u11 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u12 : ¬ (bad s.v 138 204) := fun w => u11 (w.1 136 rfl)
  have u13 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u14 : ¬ (bad s.v 204 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u13
  have u15 : bad s.v 80 9 := Classical.byContradiction (fun w => discard (s.stay 1 0 2 4 rfl 0 (by decide)) u6 u7 u8 w u2 u5 u1 u10 u12 u4 u14 u3)
  have u16 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  exact not_lt_of_ge (le_of_lt (u15.2 8 rfl)) u16

theorem deduce92 (s : Obstruction) :
    (s.v 9 < s.v 136) → (¬ (s.v 80 < s.v 138)) → False := by
  intro u0 u1
  have u2 : ¬ (s.p = 2) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.2 w).1)) u0
  have u3 : s.p = 1 := Classical.byContradiction (fun w => u2 (Or.resolve_left s.down.1 w))
  have u4 : ¬ (s.v 9 < s.v 80) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 u3).1)) w
  have u5 : ¬ (bad s.v 9 80) := fun w => u4 (w.1 9 rfl)
  have u6 : ¬ (s.v 9 < s.v 138) := fun w => not_lt_of_ge (le_trans (not_lt.mp u1) (not_lt.mp u4)) w
  have u7 : ¬ (bad s.v 9 138) := fun w => u6 (w.1 9 rfl)
  have u8 : ¬ (s.v 9 < s.v 204) := fun w => deduce90 s w
  have u9 : ¬ (bad s.v 9 204) := fun w => u8 (w.1 9 rfl)
  have u10 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u11 : ¬ (bad s.v 80 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u10
  have u12 : ¬ (bad s.v 80 138) := fun w => u1 (w.1 80 rfl)
  have u13 : ¬ (s.v 80 < s.v 204) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 u3).2.2)) w
  have u14 : ¬ (bad s.v 80 204) := fun w => u13 (w.1 80 rfl)
  have u15 : ¬ (bad s.v 138 9) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u0
  have u16 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u17 : ¬ (bad s.v 138 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u16
  have u18 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u19 : ¬ (bad s.v 138 204) := fun w => u18 (w.1 136 rfl)
  have u20 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u21 : s.v 138 < s.v 200 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u1)) u20)
  have u22 : ¬ (bad s.v 204 138) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u21
  have u23 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u24 : s.v 9 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u0 u23))
  have u25 : ¬ (bad s.v 204 9) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u24
  have u26 : ¬ (s.h 8) := fun w => deduce91 s w u15 u12 u22 u25 u14
  have u27 : ¬ (barred s.h 204 9) := fun w => u26 (w.2 8 rfl)
  have u28 : ¬ (barred s.h 80 9) := fun w => u26 (w.2 8 rfl)
  have u29 : ¬ (s.h 80) := fun w => deduce8 s w u15 u22 u7 u25 u5 u28 u9
  have u30 : ¬ (barred s.h 204 80) := fun w => u29 (w.2 80 rfl)
  have u31 : barred s.h 204 138 := Classical.byContradiction (fun w => discard (s.stay 1 0 2 4 rfl 3 (by decide)) u5 u7 u9 u11 u12 u14 u15 u17 u19 u27 u30 w)
  have u32 : ¬ (barred s.h 138 9) := fun w => u26 (w.2 8 rfl)
  have u33 : ¬ (barred s.h 138 80) := fun w => u29 (w.2 80 rfl)
  have u34 : ¬ (bad s.v 204 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u20
  have u35 : barred s.h 138 204 := Classical.byContradiction (fun w => discard (s.stay 1 0 2 4 rfl 2 (by decide)) u5 u7 u9 u11 u12 u14 u32 u33 w u25 u34 u22)
  have u36 : s.h 204 := Classical.byContradiction (fun w => w (u35.2 204 rfl))
  exact u31.1 204 rfl u36

theorem deduce93 (s : Obstruction) :
    (¬ (s.v 84 < s.v 136)) → (¬ (s.v 136 < s.v 192)) → (¬ (bad s.v 80 206)) → (¬ (bad s.v 9 84)) → (¬ (bad s.v 9 138)) → (¬ (s.h 80)) → (¬ (bad s.v 9 200)) → (¬ (barred s.h 206 9)) → (¬ (bad s.v 9 80)) → (¬ (barred s.h 138 9)) → (¬ (bad s.v 9 136)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
  have u11 : ¬ (s.v 84 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u1) (not_lt.mp u0)) w
  have u12 : ¬ (bad s.v 84 200) := fun w => u11 (w.2 192 rfl)
  have u13 : ¬ (bad s.v 84 138) := fun w => u0 (w.2 136 rfl)
  have u14 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u15 : s.v 8 < s.v 84 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp w)) u14)
  have u16 : ¬ (bad s.v 84 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u15
  have u17 : ¬ (s.v 9 < s.v 204) := fun w => deduce90 s w
  have u18 : ¬ (bad s.v 9 206) := fun w => u17 (w.2 204 rfl)
  exact deduce56 s u5 u9 u12 u13 u3 u4 u16 u6 u7 u18 u8 u2 u10

theorem deduce94 (s : Obstruction) :
    (¬ (s.v 80 < s.v 201)) → (¬ (bad s.v 8 138)) → (¬ (barred s.h 138 84)) → (¬ (barred s.h 138 8)) → (¬ (bad s.v 84 138)) → (¬ (bad s.v 201 84)) → (¬ (bad s.v 8 84)) → (¬ (bad s.v 201 138)) → (¬ (barred s.h 138 201)) → (¬ (s.v 0 < s.v 80)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
  have u10 : ¬ (s.v 0 < s.v 201) := fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp u9)) w
  have u11 : ¬ (bad s.v 8 201) := fun w => u10 (w.1 0 rfl)
  have u12 : ¬ (bad s.v 84 201) := fun w => u0 (w.1 80 rfl)
  have u13 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u14 : ¬ (bad s.v 201 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u13
  have u15 : bad s.v 84 8 := Classical.byContradiction (fun w => discard (s.stay 0 4 2 1 rfl 2 (by decide)) u6 u1 u11 w u4 u12 u3 u2 u8 u14 u5 u7)
  have u16 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  exact not_lt_of_ge (le_of_lt (u15.1 80 rfl)) u16

theorem deduce95 (s : Obstruction) :
    (s.v 80 < s.v 192) → (¬ (barred s.h 138 80)) → (¬ (barred s.h 138 8)) → (¬ (bad s.v 8 205)) → (¬ (barred s.h 138 205)) → (¬ (s.v 80 < s.v 138)) → (¬ (barred s.h 138 84)) → (¬ (barred s.h 138 201)) → (s.v 84 < s.v 136) → (¬ (s.q = 3)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
  have u10 : ¬ (bad s.v 8 80) := fun w => deduce88 s w
  have u11 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u12 : s.v 8 < s.v 192 := Classical.byContradiction (fun w => w (lt_trans u11 u0))
  have u13 : ¬ (s.q = 0) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.1 w).2.2)) u12
  have u14 : ¬ (s.v 0 < s.v 80) := fun w => deduce2 s w u13
  have u15 : ¬ (s.v 0 < s.v 138) := fun w => not_lt_of_ge (le_trans (not_lt.mp u5) (not_lt.mp u14)) w
  have u16 : ¬ (bad s.v 8 138) := fun w => u15 (w.1 0 rfl)
  have u17 : ¬ (bad s.v 80 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u11
  have u18 : ¬ (bad s.v 80 138) := fun w => u5 (w.1 80 rfl)
  have u19 : ¬ (s.v 9 < s.v 136) := fun w => deduce92 s w u5
  have u20 : ¬ (bad s.v 9 136) := fun w => u19 (w.1 9 rfl)
  have u21 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u22 : ¬ (s.v 9 < s.v 80) := fun w => u19 (lt_trans w u21)
  have u23 : ¬ (bad s.v 9 82) := fun w => u22 (w.2 80 rfl)
  have u24 : ¬ (s.v 9 < s.v 204) := fun w => deduce90 s w
  have u25 : ¬ (bad s.v 9 204) := fun w => u24 (w.1 9 rfl)
  have u26 : ¬ (s.v 80 < s.v 204) := fun w => deduce58 s w u20 u23 u25
  have u27 : ¬ (bad s.v 80 205) := fun w => u26 (w.2 204 rfl)
  have u28 : ¬ (bad s.v 84 138) := fun w => u5 (w.1 80 rfl)
  have u29 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u30 : s.v 84 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u8 u29))
  have u31 : ¬ (bad s.v 201 84) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u30
  have u32 : ¬ (s.q = 1) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.1 w).2.2)) u0
  have u33 : s.q = 2 := Classical.byContradiction (fun w => u9 (Or.resolve_left (Or.resolve_left (Or.resolve_left s.up.1 u13) u32) w))
  have u34 : ¬ (s.v 0 < s.v 136) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.1 u33).1)) w
  have u35 : ¬ (s.v 0 < s.v 84) := fun w => u34 (lt_trans w u8)
  have u36 : ¬ (bad s.v 8 84) := fun w => u35 (w.1 0 rfl)
  have u37 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u38 : s.v 138 < s.v 200 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u5)) u37)
  have u39 : ¬ (bad s.v 201 138) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u38
  have u40 : s.v 80 < s.v 201 := Classical.byContradiction (fun w => deduce94 s w u16 u6 u2 u28 u31 u36 u39 u7 u14)
  have u41 : ¬ (bad s.v 205 80) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u40
  have u42 : s.v 138 < s.v 201 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u5)) u40)
  have u43 : ¬ (bad s.v 205 138) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u42
  have u44 : bad s.v 205 8 := Classical.byContradiction (fun w => discard (s.stay 0 0 2 5 rfl 2 (by decide)) u10 u16 u3 u17 u18 u27 u2 u1 u4 w u41 u43)
  have u45 : s.v 8 < s.v 201 := Classical.byContradiction (fun w => w (lt_trans u11 u40))
  exact not_lt_of_ge (le_of_lt (u44.1 201 rfl)) u45

theorem deduce96 (s : Obstruction) :
    (¬ (s.h 80)) → (¬ (barred s.h 205 8)) → (¬ (barred s.h 139 8)) → (¬ (barred s.h 204 9)) → (¬ (barred s.h 142 9)) → (¬ (barred s.h 138 8)) → (¬ (s.v 80 < s.v 138)) → (¬ (barred s.h 206 9)) → (¬ (barred s.h 138 9)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8
  have u9 : ¬ (bad s.v 8 80) := fun w => deduce88 s w
  have u10 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u11 : ¬ (s.v 9 < s.v 136) := fun w => deduce92 s w u6
  have u12 : ¬ (s.v 9 < s.v 80) := fun w => u11 (lt_trans w u10)
  have u13 : ¬ (bad s.v 9 80) := fun w => u12 (w.1 9 rfl)
  have u14 : ¬ (bad s.v 9 138) := fun w => u11 (w.2 136 rfl)
  have u15 : ¬ (s.v 9 < s.v 204) := fun w => deduce90 s w
  have u16 : ¬ (bad s.v 9 204) := fun w => u15 (w.1 9 rfl)
  have u17 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u18 : ¬ (bad s.v 80 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u17
  have u19 : ¬ (bad s.v 80 138) := fun w => u6 (w.1 80 rfl)
  have u20 : ¬ (barred s.h 136 82) := fun w => u0 (w.2 80 rfl)
  have u21 : ¬ (bad s.v 9 136) := fun w => u11 (w.1 9 rfl)
  have u22 : ¬ (bad s.v 9 82) := fun w => u12 (w.2 80 rfl)
  have u23 : ¬ (barred s.h 204 82) := fun w => u0 (w.2 80 rfl)
  have u24 : ¬ (s.v 80 < s.v 204) := fun w => deduce20 s w u20 u16 u21 u22 u23
  have u25 : ¬ (bad s.v 80 204) := fun w => u24 (w.1 80 rfl)
  have u26 : ¬ (bad s.v 138 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u10
  have u27 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u28 : ¬ (bad s.v 138 204) := fun w => u27 (w.1 136 rfl)
  have u29 : ¬ (barred s.h 204 80) := fun w => u0 (w.2 80 rfl)
  have u30 : ¬ (barred s.h 138 80) := fun w => u0 (w.2 80 rfl)
  have u31 : ¬ (bad s.v 9 206) := fun w => u15 (w.2 204 rfl)
  have u32 : ¬ (bad s.v 80 206) := fun w => u24 (w.2 204 rfl)
  have u33 : ¬ (s.h 204) := fun w => deduce77 s w u7 u31 u13 u32 u21
  have u34 : ¬ (barred s.h 138 204) := fun w => u33 (w.2 204 rfl)
  have u35 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u36 : ¬ (bad s.v 204 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u35
  have u37 : s.v 138 < s.v 200 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u6)) u35)
  have u38 : ¬ (bad s.v 204 138) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u37
  have u39 : bad s.v 204 9 := Classical.byContradiction (fun w => discard (s.stay 1 0 2 4 rfl 2 (by decide)) u13 u14 u16 u18 u19 u25 u8 u30 u34 w u36 u38)
  have u40 : ¬ (s.v 8 < s.v 204) := fun w => not_lt_of_ge (le_of_lt (u39.2 8 rfl)) w
  have u41 : ¬ (bad s.v 8 205) := fun w => u40 (w.2 204 rfl)
  have u42 : ¬ (barred s.h 138 205) := fun w => u33 (w.2 204 rfl)
  have u43 : ¬ (barred s.h 138 84) := fun w => u0 (w.2 80 rfl)
  have u44 : ¬ (bad s.v 80 136) := fun w => deduce12 s w
  have u45 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u46 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u45
  have u47 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u10
  have u48 : ¬ (bad s.v 136 206) := fun w => u27 (w.2 204 rfl)
  have u49 : ¬ (barred s.h 206 80) := fun w => u0 (w.2 80 rfl)
  have u50 : barred s.h 206 136 := Classical.byContradiction (fun w => discard (s.stay 1 0 0 6 rfl 3 (by decide)) u13 u21 u31 u18 u44 u32 u46 u47 u48 u7 u49 w)
  have u51 : s.h 136 := Classical.byContradiction (fun w => w (u50.2 136 rfl))
  have u52 : ¬ (barred s.h 138 201) := fun w => w.1 136 rfl u51
  have u53 : ¬ (barred s.h 139 80) := fun w => u0 (w.2 80 rfl)
  have u54 : ¬ (barred s.h 139 204) := fun w => u33 (w.2 204 rfl)
  have u55 : ¬ (bad s.v 8 204) := fun w => u40 (w.1 8 rfl)
  have u56 : ¬ (bad s.v 80 205) := fun w => u24 (w.2 204 rfl)
  have u57 : ¬ (barred s.h 205 80) := fun w => u0 (w.2 80 rfl)
  have u58 : ¬ (s.v 9 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u39.1 200 rfl)) w
  have u59 : ¬ (bad s.v 9 200) := fun w => u58 (w.1 9 rfl)
  have u60 : ¬ (s.v 9 < s.v 138) := fun w => not_lt_of_ge (le_trans (not_lt.mp u6) (not_lt.mp u12)) w
  have u61 : ¬ (bad s.v 9 142) := fun w => u60 (w.2 138 rfl)
  have u62 : ¬ (s.q = 3) := fun w => deduce86 s w u53 u25 u54 u55 u2 u29 u14 u3 u13 u16 u1 u56 u57 u41 u4 u59 u61 u6
  have u63 : ¬ (s.v 136 < s.v 192) := fun w => deduce30 s w u62
  have u64 : ¬ (bad s.v 9 84) := fun w => u12 (w.2 80 rfl)
  have u65 : s.v 84 < s.v 136 := Classical.byContradiction (fun w => deduce93 s w u63 u32 u64 u14 u0 u59 u7 u13 u8 u21)
  have u66 : ¬ (s.v 80 < s.v 192) := fun w => deduce95 s w u30 u5 u41 u42 u6 u43 u52 u65 u62
  have u67 : ¬ (bad s.v 80 200) := fun w => u66 (w.2 192 rfl)
  have u68 : ¬ (bad s.v 200 142) := fun w => not_lt_of_ge (le_of_lt (w.2 138 rfl)) u37
  have u69 : ¬ (bad s.v 80 142) := fun w => u6 (w.2 138 rfl)
  have u70 : ¬ (s.h 138) := fun w => deduce85 s w u67 u4 u13 u59 u68 u69 u61
  have u71 : ¬ (barred s.h 204 138) := fun w => u70 (w.2 138 rfl)
  have u72 : bad s.v 138 9 := Classical.byContradiction (fun w => discard (s.stay 1 0 2 4 rfl 3 (by decide)) u13 u14 u16 u18 u19 u25 w u26 u28 u3 u29 u71)
  have u73 : ¬ (s.v 8 < s.v 138) := fun w => not_lt_of_ge (le_of_lt (u72.2 8 rfl)) w
  have u74 : ¬ (bad s.v 8 139) := fun w => u73 (w.2 138 rfl)
  have u75 : ¬ (bad s.v 80 139) := fun w => u6 (w.2 138 rfl)
  have u76 : ¬ (barred s.h 205 138) := fun w => u70 (w.2 138 rfl)
  have u77 : bad s.v 8 138 := Classical.byContradiction (fun w => deduce87 s u9 u74 u25 u53 u75 u55 u2 u54 u1 u56 u57 u76 u41 u19 w)
  exact u73 (u77.1 8 rfl)

theorem deduce97 (s : Obstruction) :
    (s.h 200) → (¬ (bad s.v 82 136)) → (¬ (barred s.h 204 9)) → (¬ (bad s.v 9 136)) → (¬ (bad s.v 82 9)) → (¬ (bad s.v 9 82)) → False := by
  intro u0 u1 u2 u3 u4 u5
  have u6 : ¬ (s.v 9 < s.v 204) := fun w => deduce90 s w
  have u7 : ¬ (bad s.v 9 204) := fun w => u6 (w.1 9 rfl)
  have u8 : ¬ (s.v 80 < s.v 204) := fun w => deduce58 s w u3 u5 u7
  have u9 : ¬ (bad s.v 82 204) := fun w => u8 (w.1 80 rfl)
  have u10 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u11 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u10
  have u12 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u13 : ¬ (bad s.v 136 82) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u12
  have u14 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u15 : ¬ (bad s.v 136 204) := fun w => u14 (w.1 136 rfl)
  have u16 : ¬ (barred s.h 204 82) := fun w => w.1 200 rfl u0
  have u17 : ¬ (barred s.h 204 136) := fun w => w.1 200 rfl u0
  exact discard (s.stay 1 2 0 4 rfl 3 (by decide)) u5 u3 u7 u4 u1 u9 u11 u13 u15 u2 u16 u17

theorem deduce98 (s : Obstruction) :
    (s.v 84 < s.v 136) → (¬ (bad s.v 136 200)) → (¬ (barred s.h 86 9)) → (¬ (bad s.v 9 200)) → (¬ (barred s.h 86 136)) → (¬ (barred s.h 86 200)) → (¬ (s.v 9 < s.v 136)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : ¬ (s.v 9 < s.v 84) := fun w => u6 (lt_trans w u0)
  have u8 : ¬ (bad s.v 9 86) := fun w => u7 (w.2 84 rfl)
  have u9 : ¬ (bad s.v 9 136) := fun w => u6 (w.1 9 rfl)
  have u10 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u11 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u10
  have u12 : ¬ (bad s.v 136 86) := fun w => not_lt_of_ge (le_of_lt (w.2 84 rfl)) u0
  have u13 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u14 : ¬ (bad s.v 200 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u13
  have u15 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u16 : s.v 84 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u0 u15))
  have u17 : ¬ (bad s.v 200 86) := fun w => not_lt_of_ge (le_of_lt (w.2 84 rfl)) u16
  have u18 : ¬ (bad s.v 200 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u15
  exact discard (s.stay 1 6 0 0 rfl 1 (by decide)) u8 u9 u3 u2 u4 u5 u11 u12 u1 u14 u17 u18

theorem deduce99 (s : Obstruction) :
    (s.v 136 < s.v 202) → (¬ (bad s.v 8 137)) → (¬ (barred s.h 80 137)) → (¬ (barred s.h 80 206)) → (¬ (barred s.h 80 8)) → (¬ (barred s.h 80 9)) → (¬ (barred s.h 80 136)) → (¬ (bad s.v 9 80)) → (¬ (bad s.v 9 136)) → (¬ (s.v 80 < s.v 137)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
  have u10 : ¬ (bad s.v 8 80) := fun w => deduce88 s w
  have u11 : ¬ (s.v 9 < s.v 204) := fun w => deduce90 s w
  have u12 : ¬ (bad s.v 9 206) := fun w => u11 (w.2 204 rfl)
  have u13 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u14 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u13
  have u15 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u16 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u15
  have u17 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u18 : ¬ (bad s.v 136 206) := fun w => u17 (w.2 204 rfl)
  have u19 : s.v 80 < s.v 202 := Classical.byContradiction (fun w => w (lt_trans u15 u0))
  have u20 : ¬ (bad s.v 206 80) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u19
  have u21 : ¬ (bad s.v 206 136) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u0
  have u22 : bad s.v 206 9 := Classical.byContradiction (fun w => discard (s.stay 1 0 0 6 rfl 1 (by decide)) u7 u8 u12 u5 u6 u3 u14 u16 u18 w u20 u21)
  have u23 : ¬ (s.v 8 < s.v 206) := fun w => not_lt_of_ge (le_of_lt (u22.2 8 rfl)) w
  have u24 : ¬ (bad s.v 8 206) := fun w => u23 (w.1 8 rfl)
  have u25 : ¬ (bad s.v 137 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u13
  have u26 : ¬ (bad s.v 137 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u15
  have u27 : ¬ (s.v 136 < s.v 206) := fun w => u23 (lt_trans u13 w)
  have u28 : ¬ (bad s.v 137 206) := fun w => u27 (w.1 136 rfl)
  have u29 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u30 : s.v 8 < s.v 202 := Classical.byContradiction (fun w => w (lt_trans u29 u19))
  have u31 : ¬ (bad s.v 206 8) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u30
  have u32 : s.v 137 < s.v 202 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u9)) u19)
  have u33 : ¬ (bad s.v 206 137) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u32
  exact discard (s.stay 0 0 1 6 rfl 1 (by decide)) u10 u1 u24 u4 u2 u3 u25 u26 u28 u31 u20 u33

theorem deduce100 (s : Obstruction) :
    (s.v 80 < s.v 137) → (¬ (bad s.v 10 137)) → (¬ (barred s.h 84 10)) → (¬ (barred s.h 84 200)) → (¬ (barred s.h 84 137)) → (¬ (bad s.v 10 200)) → (¬ (bad s.v 10 84)) → (¬ (barred s.h 80 9)) → (¬ (s.v 9 < s.v 136)) → (¬ (barred s.h 80 8)) → (¬ (barred s.h 84 9)) → (¬ (barred s.h 84 202)) → (¬ (barred s.h 84 136)) → (¬ (barred s.h 80 202)) → (¬ (barred s.h 80 136)) → (¬ (barred s.h 80 141)) → (¬ (bad s.v 10 80)) → (¬ (barred s.h 80 10)) → (¬ (barred s.h 80 200)) → (¬ (barred s.h 80 137)) → (¬ (barred s.h 80 204)) → (¬ (bad s.v 10 204)) → (¬ (barred s.h 80 206)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22
  have u23 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u24 : s.v 8 < s.v 137 := Classical.byContradiction (fun w => w (lt_trans u23 u0))
  have u25 : ¬ (bad s.v 137 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u24
  have u26 : ¬ (bad s.v 137 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u0
  have u27 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u28 : ¬ (bad s.v 200 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u27
  have u29 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u30 : ¬ (bad s.v 200 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u29
  have u31 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u32 : ¬ (bad s.v 200 137) := fun w => not_lt_of_ge (le_of_lt (w.2 136 rfl)) u31
  have u33 : bad s.v 137 200 := Classical.byContradiction (fun w => discard (s.stay 2 4 1 0 rfl 1 (by decide)) u6 u1 u5 u2 u4 u3 u25 u26 w u28 u30 u32)
  have u34 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u35 : ¬ (s.v 9 < s.v 80) := fun w => u8 (lt_trans w u34)
  have u36 : ¬ (bad s.v 9 80) := fun w => u35 (w.1 9 rfl)
  have u37 : bad s.v 204 137 := Classical.byContradiction (fun w => deduce78 s u0 w u9 u7 u14 u36 u10 u11 u12 u8 u13 u15 u16 u17 u18 u19 u20 u1 u21 u2 u4 u3 u6 u22)
  have u38 : ¬ (s.v 137 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u37.1 200 rfl)) w
  exact u38 (u33.1 137 rfl)

theorem deduce101 (s : Obstruction) :
    (s.v 80 < s.v 140) → (¬ (s.v 80 < s.v 202)) → (¬ (bad s.v 200 141)) → (¬ (barred s.h 80 10)) → (¬ (bad s.v 10 141)) → (¬ (bad s.v 10 80)) → (¬ (bad s.v 10 200)) → (¬ (barred s.h 80 200)) → (¬ (barred s.h 80 141)) → (¬ (barred s.h 80 8)) → (¬ (barred s.h 80 202)) → (¬ (s.v 136 < s.v 192)) → (¬ (barred s.h 82 9)) → (¬ (barred s.h 82 140)) → (¬ (bad s.v 9 200)) → (¬ (bad s.v 9 140)) → (¬ (bad s.v 9 82)) → (¬ (barred s.h 82 200)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17
  have u18 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u19 : s.v 80 < s.v 192 := Classical.byContradiction (fun w => deduce70 s u0 u14 u17 u13 u16 u15 u12 w)
  have u20 : s.v 8 < s.v 192 := Classical.byContradiction (fun w => w (lt_trans u18 u19))
  have u21 : ¬ (s.q = 0) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.1 w).2.2)) u20
  have u22 : ¬ (s.q = 1) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.1 w).2.2)) u19
  have u23 : ¬ (bad s.v 8 80) := fun w => deduce88 s w
  have u24 : ¬ (s.v 0 < s.v 80) := fun w => deduce2 s w u21
  have u25 : ¬ (s.v 0 < s.v 202) := fun w => not_lt_of_ge (le_trans (not_lt.mp u1) (not_lt.mp u24)) w
  have u26 : ¬ (bad s.v 8 202) := fun w => u25 (w.1 0 rfl)
  have u27 : s.v 8 < s.v 140 := Classical.byContradiction (fun w => w (lt_trans u18 u0))
  have u28 : ¬ (bad s.v 141 8) := fun w => not_lt_of_ge (le_of_lt (w.1 140 rfl)) u27
  have u29 : ¬ (bad s.v 141 80) := fun w => not_lt_of_ge (le_of_lt (w.1 140 rfl)) u0
  have u30 : ¬ (s.v 140 < s.v 202) := fun w => u1 (lt_trans u0 w)
  have u31 : ¬ (bad s.v 141 202) := fun w => u30 (w.1 140 rfl)
  have u32 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u33 : ¬ (bad s.v 202 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u32
  have u34 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u35 : ¬ (bad s.v 202 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u34
  have u36 : s.v 141 < s.v 200 := Classical.byContradiction (fun w => deduce43 s w u29 u3 u7 u6 u5 u2 u4 u8)
  have u37 : ¬ (bad s.v 202 141) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u36
  have u38 : bad s.v 8 141 := Classical.byContradiction (fun w => discard (s.stay 0 0 5 2 rfl 1 (by decide)) u23 w u26 u9 u8 u10 u28 u29 u31 u33 u35 u37)
  have u39 : s.v 0 < s.v 192 := Classical.byContradiction (fun w => deduce44 s u38 u29 u3 u7 u6 u5 u2 u4 u8 w)
  have u40 : s.v 0 < s.v 136 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u11) (not_lt.mp w)) u39)
  have u41 : ¬ (s.q = 2) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.1 w).1)) u40
  have u42 : s.v 0 < s.v 141 := Classical.byContradiction (fun w => w (u38.1 0 rfl))
  have u43 : s.v 0 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u42 u36))
  have u44 : ¬ (s.q = 3) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.2 w).1)) u43
  exact u44 (Or.resolve_left (Or.resolve_left (Or.resolve_left s.up.1 u21) u22) u41)

theorem deduce102 (s : Obstruction) :
    (s.v 80 < s.v 192) → (¬ (s.q = 2)) → (¬ (s.q = 3)) → False := by
  intro u0 u1 u2
  have u3 : ¬ (s.q = 1) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.1 w).2.2)) u0
  have u4 : s.q = 0 := Classical.byContradiction (fun w => u2 (Or.resolve_left (Or.resolve_left (Or.resolve_left s.up.1 w) u3) u1))
  have u5 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u6 : s.v 8 < s.v 192 := Classical.byContradiction (fun w => w (lt_trans u5 u0))
  exact not_lt_of_ge (le_of_lt ((s.up.2.1 u4).2.2)) u6

theorem deduce103 (s : Obstruction) :
    (s.v 8 < s.v 141) → (¬ (s.v 8 < s.v 192)) → (¬ (barred s.h 80 10)) → (¬ (barred s.h 80 200)) → (¬ (bad s.v 200 141)) → (¬ (bad s.v 10 80)) → (¬ (bad s.v 10 141)) → (¬ (barred s.h 80 141)) → (¬ (bad s.v 10 200)) → (¬ (s.v 8 < s.v 64)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
  have u10 : ¬ (bad s.v 141 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u0
  have u11 : s.v 64 < s.v 141 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u9)) u0)
  have u12 : ¬ (bad s.v 141 80) := fun w => not_lt_of_ge (le_of_lt (w.2 64 rfl)) u11
  have u13 : ¬ (s.v 141 < s.v 192) := fun w => u1 (lt_trans u0 w)
  have u14 : ¬ (bad s.v 141 200) := fun w => u13 (w.2 192 rfl)
  have u15 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u16 : ¬ (bad s.v 200 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u15
  have u17 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u18 : ¬ (bad s.v 200 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u17
  exact discard (s.stay 2 0 5 0 rfl 1 (by decide)) u5 u6 u8 u2 u7 u3 u10 u12 u14 u16 u18 u4

theorem deduce104 (s : Obstruction) :
    (¬ (s.v 136 < s.v 201)) → (s.v 80 < s.v 201) → (¬ (barred s.h 84 10)) → (¬ (barred s.h 84 201)) → (¬ (barred s.h 84 136)) → (¬ (s.v 10 < s.v 136)) → False := by
  intro u0 u1 u2 u3 u4 u5
  have u6 : ¬ (bad s.v 136 201) := fun w => u0 (w.1 136 rfl)
  have u7 : ¬ (bad s.v 10 136) := fun w => u5 (w.1 10 rfl)
  have u8 : ¬ (s.v 10 < s.v 201) := fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp u5)) w
  have u9 : ¬ (bad s.v 10 201) := fun w => u8 (w.1 10 rfl)
  have u10 : bad s.v 10 84 := Classical.byContradiction (fun w => deduce69 s u1 u6 u7 u4 u2 w u9 u3)
  have u11 : s.v 10 < s.v 80 := Classical.byContradiction (fun w => w (u10.2 80 rfl))
  have u12 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  exact u5 (lt_trans u11 u12)

theorem deduce105 (s : Obstruction) :
    (¬ (s.v 139 < s.v 200)) → (¬ (s.v 8 < s.v 64)) → (¬ (barred s.h 80 139)) → (¬ (barred s.h 80 12)) → (¬ (bad s.v 12 80)) → (¬ (bad s.v 12 139)) → (¬ (bad s.v 12 200)) → (¬ (barred s.h 80 200)) → (¬ (bad s.v 200 139)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8
  have u9 : bad s.v 139 80 := Classical.byContradiction (fun w => deduce36 s u0 u6 w u7 u2 u4 u5 u3 u8)
  have u10 : ¬ (s.v 64 < s.v 139) := fun w => not_lt_of_ge (le_of_lt (u9.2 64 rfl)) w
  have u11 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u12 : s.v 8 < s.v 139 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp w)) u11)
  exact not_lt_of_ge (le_trans (not_lt.mp u10) (not_lt.mp u1)) u12

theorem deduce106 (s : Obstruction) :
    (s.v 8 < s.v 216) → (¬ (barred s.h 64 139)) → (s.q = 0) → (¬ (bad s.v 9 138)) → (¬ (barred s.h 64 138)) → (¬ (barred s.h 64 9)) → (¬ (bad s.v 138 220)) → (s.v 8 < s.v 138) → (¬ (bad s.v 8 220)) → (¬ (barred s.h 64 220)) → (¬ (barred s.h 64 8)) → (¬ (s.v 8 < s.v 139)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
  have u12 : ¬ (s.v 8 < s.v 64) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.1 u2).1)) w
  have u13 : ¬ (bad s.v 9 64) := fun w => u12 (w.1 8 rfl)
  have u14 : ¬ (s.v 9 < s.v 204) := fun w => deduce90 s w
  have u15 : ¬ (bad s.v 9 220) := fun w => u14 (w.2 204 rfl)
  have u16 : ¬ (bad s.v 138 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u7
  have u17 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u18 : s.v 64 < s.v 136 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u12)) u17)
  have u19 : ¬ (bad s.v 138 64) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u18
  have u20 : ¬ (bad s.v 8 64) := fun w => u12 (w.1 8 rfl)
  have u21 : ¬ (bad s.v 8 139) := fun w => u11 (w.1 8 rfl)
  have u22 : ¬ (bad s.v 139 8) := fun w => not_lt_of_ge (le_of_lt (w.1 138 rfl)) u7
  have u23 : s.v 64 < s.v 138 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u12)) u7)
  have u24 : ¬ (bad s.v 139 64) := fun w => not_lt_of_ge (le_of_lt (w.1 138 rfl)) u23
  have u25 : ¬ (bad s.v 220 8) := fun w => not_lt_of_ge (le_of_lt (w.1 216 rfl)) u0
  have u26 : s.v 64 < s.v 216 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u12)) u0)
  have u27 : ¬ (bad s.v 220 64) := fun w => not_lt_of_ge (le_of_lt (w.1 216 rfl)) u26
  have u28 : s.v 139 < s.v 216 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u11)) u0)
  have u29 : ¬ (bad s.v 220 139) := fun w => not_lt_of_ge (le_of_lt (w.1 216 rfl)) u28
  have u30 : bad s.v 139 220 := Classical.byContradiction (fun w => discard (s.move u2 0 0 3 4 rfl 1 (by decide)) u20 u21 u8 u10 u1 u9 u22 u24 w u25 u27 u29)
  have u31 : s.v 138 < s.v 220 := Classical.byContradiction (fun w => w (u30.1 138 rfl))
  have u32 : s.v 8 < s.v 220 := Classical.byContradiction (fun w => w (lt_trans u7 u31))
  have u33 : ¬ (bad s.v 220 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u32
  have u34 : ¬ (bad s.v 220 138) := fun w => not_lt_of_ge (le_of_lt (w.1 220 rfl)) u31
  exact discard (s.move u2 1 0 2 4 rfl 1 (by decide)) u13 u3 u15 u5 u4 u9 u16 u19 u6 u33 u27 u34

theorem deduce107 (s : Obstruction) :
    (¬ (s.v 8 < s.v 142)) → (¬ (barred s.h 64 217)) → (¬ (bad s.v 142 8)) → (¬ (bad s.v 142 64)) → (¬ (barred s.h 64 8)) → (s.q = 0) → (¬ (barred s.h 64 142)) → (¬ (bad s.v 8 217)) → (¬ (bad s.v 142 217)) → (s.v 8 < s.v 201) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
  have u10 : ¬ (s.v 8 < s.v 64) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.1 u5).1)) w
  have u11 : ¬ (bad s.v 8 64) := fun w => u10 (w.1 8 rfl)
  have u12 : ¬ (bad s.v 8 142) := fun w => u0 (w.1 8 rfl)
  have u13 : ¬ (bad s.v 217 8) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u9
  have u14 : s.v 142 < s.v 201 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u0)) u9)
  have u15 : ¬ (bad s.v 217 142) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u14
  have u16 : bad s.v 217 64 := Classical.byContradiction (fun w => discard (s.move u5 0 0 6 1 rfl 1 (by decide)) u11 u12 u7 u4 u6 u1 u2 u3 u8 u13 w u15)
  have u17 : s.v 64 < s.v 201 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u10)) u9)
  exact not_lt_of_ge (le_of_lt (u16.1 201 rfl)) u17

theorem deduce108 (s : Obstruction) :
    (s.v 8 < s.v 142) → (¬ (s.v 8 < s.v 64)) → (¬ (bad s.v 9 142)) → (¬ (barred s.h 80 200)) → (¬ (bad s.v 200 142)) → (¬ (bad s.v 9 80)) → (¬ (barred s.h 80 9)) → (¬ (barred s.h 80 142)) → (¬ (bad s.v 9 200)) → (¬ (s.v 8 < s.v 192)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
  have u10 : ¬ (bad s.v 142 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u0
  have u11 : s.v 64 < s.v 142 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u1)) u0)
  have u12 : ¬ (bad s.v 142 80) := fun w => not_lt_of_ge (le_of_lt (w.2 64 rfl)) u11
  have u13 : ¬ (s.v 142 < s.v 192) := fun w => u9 (lt_trans u0 w)
  have u14 : ¬ (bad s.v 142 200) := fun w => u13 (w.2 192 rfl)
  have u15 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u16 : ¬ (bad s.v 200 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u15
  have u17 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u18 : ¬ (bad s.v 200 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u17
  exact discard (s.stay 1 0 6 0 rfl 1 (by decide)) u5 u2 u8 u6 u7 u3 u10 u12 u14 u16 u18 u4

theorem deduce109 (s : Obstruction) :
    (¬ (s.v 8 < s.v 139)) → (s.q = 0) → (¬ (barred s.h 64 12)) → (¬ (bad s.v 12 138)) → (¬ (barred s.h 64 138)) → (¬ (bad s.v 217 138)) → (s.v 8 < s.v 138) → (¬ (s.v 12 < s.v 80)) → (¬ (barred s.h 64 8)) → (¬ (s.v 8 < s.v 142)) → (s.v 8 < s.v 201) → (¬ (bad s.v 9 138)) → (¬ (barred s.h 64 9)) → (¬ (bad s.v 138 220)) → (¬ (bad s.v 8 220)) → (¬ (barred s.h 64 220)) → (¬ (bad s.v 80 204)) → (¬ (barred s.h 139 204)) → (¬ (bad s.v 80 139)) → (¬ (bad s.v 204 139)) → (¬ (barred s.h 139 8)) → (¬ (bad s.v 8 204)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21
  have u22 : ¬ (s.v 8 < s.v 64) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.1 u1).1)) w
  have u23 : ¬ (bad s.v 8 80) := fun w => u22 (w.2 64 rfl)
  have u24 : ¬ (bad s.v 8 139) := fun w => u0 (w.1 8 rfl)
  have u25 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u26 : ¬ (bad s.v 80 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u25
  have u27 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u28 : ¬ (bad s.v 204 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u27
  have u29 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u30 : ¬ (bad s.v 204 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u29
  have u31 : barred s.h 139 80 := Classical.byContradiction (fun w => discard (s.stay 0 0 3 4 rfl 2 (by decide)) u23 u24 u21 u26 u18 u16 u20 w u17 u28 u30 u19)
  have u32 : s.h 64 := Classical.byContradiction (fun w => w (u31.2 64 rfl))
  have u33 : ¬ (barred s.h 64 217) := fun w => w.1 64 rfl u32
  have u34 : ¬ (bad s.v 142 8) := fun w => not_lt_of_ge (le_of_lt (w.1 138 rfl)) u6
  have u35 : s.v 64 < s.v 138 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u22)) u6)
  have u36 : ¬ (bad s.v 142 64) := fun w => not_lt_of_ge (le_of_lt (w.1 138 rfl)) u35
  have u37 : ¬ (barred s.h 64 142) := fun w => w.1 64 rfl u32
  have u38 : ¬ (barred s.h 64 139) := fun w => w.1 64 rfl u32
  have u39 : ¬ (s.v 8 < s.v 216) := fun w => deduce106 s w u38 u1 u11 u4 u12 u13 u6 u14 u15 u8 u0
  have u40 : ¬ (bad s.v 8 217) := fun w => u39 (w.2 216 rfl)
  have u41 : bad s.v 142 217 := Classical.byContradiction (fun w => deduce107 s u9 u33 u34 u36 u8 u1 u37 u40 w u10)
  have u42 : s.v 138 < s.v 217 := Classical.byContradiction (fun w => w (u41.1 138 rfl))
  have u43 : ¬ (bad s.v 12 64) := fun w => u22 (w.1 8 rfl)
  have u44 : ¬ (s.v 80 < s.v 216) := fun w => u39 (lt_trans u25 w)
  have u45 : ¬ (s.v 12 < s.v 216) := fun w => not_lt_of_ge (le_trans (not_lt.mp u44) (not_lt.mp u7)) w
  have u46 : ¬ (bad s.v 12 217) := fun w => u45 (w.2 216 rfl)
  have u47 : ¬ (bad s.v 138 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u6
  have u48 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u49 : s.v 64 < s.v 136 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u22)) u48)
  have u50 : ¬ (bad s.v 138 64) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u49
  have u51 : ¬ (s.v 138 < s.v 216) := fun w => u39 (lt_trans u6 w)
  have u52 : ¬ (bad s.v 138 217) := fun w => u51 (w.2 216 rfl)
  have u53 : s.v 64 < s.v 201 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u22)) u10)
  have u54 : ¬ (bad s.v 217 64) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u53
  have u55 : bad s.v 217 12 := Classical.byContradiction (fun w => discard (s.move u1 4 0 2 1 rfl 1 (by decide)) u43 u3 u46 u2 u4 u33 u47 u50 u52 w u54 u5)
  have u56 : ¬ (s.v 8 < s.v 217) := fun w => not_lt_of_ge (le_of_lt (u55.2 8 rfl)) w
  exact u56 (lt_trans u6 u42)

theorem deduce110 (s : Obstruction) :
    (¬ (s.v 136 < s.v 202)) → (¬ (s.v 136 < s.v 192)) → (¬ (barred s.h 80 12)) → (¬ (barred s.h 64 12)) → (¬ (barred s.h 64 8)) → (¬ (barred s.h 64 9)) → (¬ (barred s.h 64 220)) → (¬ (barred s.h 139 204)) → (¬ (barred s.h 139 8)) → (¬ (barred s.h 80 9)) → (¬ (barred s.h 142 9)) → (s.h 80) → (¬ (s.v 80 < s.v 138)) → (¬ (barred s.h 80 8)) → (¬ (barred s.h 80 10)) → (¬ (barred s.h 84 10)) → (¬ (barred s.h 202 9)) → (¬ (barred s.h 85 10)) → (¬ (s.v 82 < s.v 136)) → (¬ (s.v 84 < s.v 136)) → (¬ (barred s.h 82 9)) → (¬ (barred s.h 84 9)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21
  have u22 : ¬ (bad s.v 136 200) := fun w => u1 (w.2 192 rfl)
  have u23 : ¬ (s.v 9 < s.v 136) := fun w => deduce92 s w u12
  have u24 : ¬ (bad s.v 13 136) := fun w => u23 (w.1 9 rfl)
  have u25 : ¬ (barred s.h 82 13) := fun w => w.1 80 rfl u11
  have u26 : ¬ (barred s.h 82 136) := fun w => w.1 80 rfl u11
  have u27 : ¬ (barred s.h 82 200) := fun w => w.1 80 rfl u11
  have u28 : ¬ (barred s.h 80 202) := fun w => w.1 80 rfl u11
  have u29 : ¬ (s.v 9 < s.v 202) := fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp u23)) w
  have u30 : ¬ (bad s.v 13 202) := fun w => u29 (w.1 9 rfl)
  have u31 : ¬ (bad s.v 136 202) := fun w => u0 (w.1 136 rfl)
  have u32 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u33 : ¬ (s.v 9 < s.v 80) := fun w => u23 (lt_trans w u32)
  have u34 : ¬ (bad s.v 13 80) := fun w => u33 (w.1 9 rfl)
  have u35 : ¬ (barred s.h 80 136) := fun w => w.1 80 rfl u11
  have u36 : ¬ (barred s.h 80 13) := fun w => w.1 80 rfl u11
  have u37 : ¬ (s.v 12 < s.v 136) := fun w => deduce67 s w u22 u24 u25 u26 u27 u28 u30 u31 u34 u35 u36
  have u38 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u39 : s.v 138 < s.v 200 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u12)) u38)
  have u40 : ¬ (bad s.v 200 139) := fun w => not_lt_of_ge (le_of_lt (w.2 138 rfl)) u39
  have u41 : ¬ (barred s.h 80 139) := fun w => w.1 80 rfl u11
  have u42 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u43 : s.v 8 < s.v 82 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u18) (not_lt.mp w)) u42)
  have u44 : ¬ (bad s.v 82 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u43
  have u45 : ¬ (bad s.v 9 202) := fun w => u29 (w.1 9 rfl)
  have u46 : ¬ (barred s.h 84 11) := fun w => w.1 80 rfl u11
  have u47 : ¬ (bad s.v 11 136) := fun w => u23 (w.1 9 rfl)
  have u48 : ¬ (barred s.h 84 136) := fun w => w.1 80 rfl u11
  have u49 : ¬ (barred s.h 84 200) := fun w => w.1 80 rfl u11
  have u50 : ¬ (barred s.h 80 11) := fun w => w.1 80 rfl u11
  have u51 : ¬ (bad s.v 11 80) := fun w => u33 (w.1 9 rfl)
  have u52 : ¬ (s.v 9 < s.v 204) := fun w => deduce90 s w
  have u53 : ¬ (bad s.v 11 204) := fun w => u52 (w.1 9 rfl)
  have u54 : ¬ (barred s.h 80 204) := fun w => w.1 80 rfl u11
  have u55 : ¬ (s.v 10 < s.v 136) := fun w => deduce41 s w u46 u47 u22 u48 u49 u35 u50 u51 u53 u54
  have u56 : ¬ (barred s.h 84 202) := fun w => w.1 80 rfl u11
  have u57 : ¬ (s.v 80 < s.v 202) := fun w => deduce65 s w u0 u56 u21 u48 u23
  have u58 : ¬ (bad s.v 10 137) := fun w => u55 (w.2 136 rfl)
  have u59 : ¬ (barred s.h 84 137) := fun w => w.1 80 rfl u11
  have u60 : ¬ (s.v 10 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u1) (not_lt.mp u55)) w
  have u61 : ¬ (bad s.v 10 200) := fun w => u60 (w.2 192 rfl)
  have u62 : ¬ (s.v 10 < s.v 80) := fun w => u55 (lt_trans w u32)
  have u63 : ¬ (bad s.v 10 84) := fun w => u62 (w.2 80 rfl)
  have u64 : ¬ (barred s.h 80 141) := fun w => w.1 80 rfl u11
  have u65 : ¬ (bad s.v 10 80) := fun w => u62 (w.1 10 rfl)
  have u66 : ¬ (barred s.h 80 200) := fun w => w.1 80 rfl u11
  have u67 : ¬ (barred s.h 80 137) := fun w => w.1 80 rfl u11
  have u68 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u69 : ¬ (s.v 10 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u68) (not_lt.mp u55)) w
  have u70 : ¬ (bad s.v 10 204) := fun w => u69 (w.1 10 rfl)
  have u71 : ¬ (barred s.h 80 206) := fun w => w.1 80 rfl u11
  have u72 : ¬ (s.v 80 < s.v 137) := fun w => deduce100 s w u58 u15 u49 u59 u61 u63 u9 u23 u13 u21 u56 u48 u28 u35 u64 u65 u14 u66 u67 u54 u70 u71
  have u73 : s.v 137 < s.v 200 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u72)) u38)
  have u74 : ¬ (bad s.v 200 141) := fun w => not_lt_of_ge (le_of_lt (w.2 137 rfl)) u73
  have u75 : ¬ (s.v 10 < s.v 137) := fun w => not_lt_of_ge (le_trans (not_lt.mp u72) (not_lt.mp u62)) w
  have u76 : ¬ (bad s.v 10 141) := fun w => u75 (w.2 137 rfl)
  have u77 : ¬ (barred s.h 82 140) := fun w => w.1 80 rfl u11
  have u78 : ¬ (s.v 9 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u1) (not_lt.mp u23)) w
  have u79 : ¬ (bad s.v 9 200) := fun w => u78 (w.2 192 rfl)
  have u80 : ¬ (bad s.v 9 140) := fun w => u23 (w.2 136 rfl)
  have u81 : ¬ (bad s.v 9 82) := fun w => u33 (w.2 80 rfl)
  have u82 : ¬ (s.v 80 < s.v 140) := fun w => deduce101 s w u57 u74 u14 u76 u65 u61 u66 u64 u13 u28 u1 u20 u77 u79 u80 u81 u27
  have u83 : s.v 80 < s.v 201 := Classical.byContradiction (fun w => deduce71 s u18 u44 u16 u45 u17 u31 u55 u23 u82 w u57 u72 u19 u12 u37 u1)
  have u84 : ¬ (barred s.h 84 201) := fun w => w.1 80 rfl u11
  have u85 : s.v 136 < s.v 201 := Classical.byContradiction (fun w => deduce104 s w u83 u15 u84 u48 u55)
  have u86 : ¬ (barred s.h 80 205) := fun w => w.1 80 rfl u11
  have u87 : ¬ (bad s.v 8 80) := fun w => deduce88 s w
  have u88 : ¬ (bad s.v 10 136) := fun w => u55 (w.1 10 rfl)
  have u89 : ¬ (bad s.v 10 205) := fun w => u69 (w.2 204 rfl)
  have u90 : ¬ (bad s.v 136 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u42
  have u91 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u32
  have u92 : ¬ (bad s.v 136 205) := fun w => u68 (w.2 204 rfl)
  have u93 : ¬ (bad s.v 205 80) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u83
  have u94 : ¬ (bad s.v 205 136) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u85
  have u95 : bad s.v 205 10 := Classical.byContradiction (fun w => discard (s.stay 2 0 0 5 rfl 1 (by decide)) u65 u88 u89 u14 u35 u86 u90 u91 u92 w u93 u94)
  have u96 : ¬ (s.v 8 < s.v 205) := fun w => not_lt_of_ge (le_of_lt (u95.2 8 rfl)) w
  have u97 : ¬ (bad s.v 8 205) := fun w => u96 (w.1 8 rfl)
  have u98 : ¬ (barred s.h 80 138) := fun w => w.1 80 rfl u11
  have u99 : bad s.v 8 138 := Classical.byContradiction (fun w => deduce68 s u85 w u86 u13 u87 u97 u98 u88 u65 u14 u35 u89 u12)
  have u100 : s.v 0 < s.v 138 := Classical.byContradiction (fun w => w (u99.1 0 rfl))
  have u101 : s.v 0 < s.v 80 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u12) (not_lt.mp w)) u100)
  have u102 : s.q = 0 := Classical.byContradiction (fun w => deduce2 s u101 w)
  have u103 : ¬ (bad s.v 12 138) := fun w => u37 (w.2 136 rfl)
  have u104 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u105 : ¬ (s.v 8 < s.v 192) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.1 u102).2.2)) w
  have u106 : ¬ (s.v 80 < s.v 192) := fun w => u105 (lt_trans u104 w)
  have u107 : ¬ (bad s.v 80 200) := fun w => u106 (w.2 192 rfl)
  have u108 : ¬ (bad s.v 9 80) := fun w => u33 (w.1 9 rfl)
  have u109 : ¬ (bad s.v 200 142) := fun w => not_lt_of_ge (le_of_lt (w.2 138 rfl)) u39
  have u110 : ¬ (bad s.v 80 142) := fun w => u12 (w.2 138 rfl)
  have u111 : ¬ (s.v 9 < s.v 138) := fun w => not_lt_of_ge (le_trans (not_lt.mp u12) (not_lt.mp u33)) w
  have u112 : ¬ (bad s.v 9 142) := fun w => u111 (w.2 138 rfl)
  have u113 : ¬ (s.h 138) := fun w => deduce85 s w u107 u10 u108 u79 u109 u110 u112
  have u114 : ¬ (barred s.h 64 138) := fun w => u113 (w.2 138 rfl)
  have u115 : s.v 138 < s.v 201 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u12)) u83)
  have u116 : ¬ (bad s.v 217 138) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u115
  have u117 : s.v 8 < s.v 138 := Classical.byContradiction (fun w => w (u99.1 8 rfl))
  have u118 : ¬ (s.v 12 < s.v 80) := fun w => u37 (lt_trans w u32)
  have u119 : ¬ (s.v 8 < s.v 64) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.1 u102).1)) w
  have u120 : ¬ (barred s.h 80 142) := fun w => w.1 80 rfl u11
  have u121 : ¬ (s.v 8 < s.v 142) := fun w => deduce108 s w u119 u112 u66 u109 u108 u9 u120 u79 u105
  have u122 : s.v 8 < s.v 201 := Classical.byContradiction (fun w => w (lt_trans u104 u83))
  have u123 : ¬ (bad s.v 9 138) := fun w => u23 (w.2 136 rfl)
  have u124 : ¬ (bad s.v 138 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u117
  have u125 : ¬ (bad s.v 204 138) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u39
  have u126 : ¬ (bad s.v 9 204) := fun w => u52 (w.1 9 rfl)
  have u127 : bad s.v 204 9 := Classical.byContradiction (fun w => deduce8 s u11 u124 u125 u123 w u108 u9 u126)
  have u128 : ¬ (s.v 8 < s.v 204) := fun w => not_lt_of_ge (le_of_lt (u127.2 8 rfl)) w
  have u129 : ¬ (s.v 138 < s.v 204) := fun w => u128 (lt_trans u117 w)
  have u130 : ¬ (bad s.v 138 220) := fun w => u129 (w.2 204 rfl)
  have u131 : ¬ (bad s.v 8 220) := fun w => u128 (w.2 204 rfl)
  have u132 : ¬ (bad s.v 9 136) := fun w => u23 (w.1 9 rfl)
  have u133 : ¬ (s.v 80 < s.v 204) := fun w => deduce58 s w u132 u81 u126
  have u134 : ¬ (bad s.v 80 204) := fun w => u133 (w.1 80 rfl)
  have u135 : ¬ (bad s.v 80 139) := fun w => u12 (w.2 138 rfl)
  have u136 : ¬ (bad s.v 12 80) := fun w => u118 (w.1 12 rfl)
  have u137 : ¬ (s.v 12 < s.v 137) := fun w => not_lt_of_ge (le_trans (not_lt.mp u72) (not_lt.mp u118)) w
  have u138 : ¬ (bad s.v 12 139) := fun w => u137 (w.2 137 rfl)
  have u139 : ¬ (s.v 12 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u1) (not_lt.mp u37)) w
  have u140 : ¬ (bad s.v 12 200) := fun w => u139 (w.2 192 rfl)
  have u141 : s.v 139 < s.v 200 := Classical.byContradiction (fun w => deduce105 s w u119 u41 u2 u136 u138 u140 u66 u40)
  have u142 : ¬ (bad s.v 204 139) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u141
  have u143 : ¬ (bad s.v 8 204) := fun w => u128 (w.1 8 rfl)
  have u144 : s.v 8 < s.v 139 := Classical.byContradiction (fun w => deduce109 s w u102 u3 u103 u114 u116 u117 u118 u4 u121 u122 u123 u5 u130 u131 u6 u134 u7 u135 u142 u8 u143)
  have u145 : ¬ (bad s.v 139 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u144
  have u146 : ¬ (s.v 139 < s.v 192) := fun w => u105 (lt_trans u144 w)
  have u147 : ¬ (bad s.v 139 200) := fun w => u146 (w.2 192 rfl)
  have u148 : bad s.v 139 80 := Classical.byContradiction (fun w => deduce66 s u37 u40 w u41 u145 u147 u66 u2 u72 u1)
  have u149 : s.v 64 < s.v 139 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u119)) u144)
  exact not_lt_of_ge (le_of_lt (u148.2 64 rfl)) u149

theorem deduce111 (s : Obstruction) :
    (s.v 12 < s.v 136) → (¬ (bad s.v 136 200)) → (¬ (barred s.h 81 136)) → (¬ (barred s.h 81 200)) → (¬ (bad s.v 14 136)) → (¬ (bad s.v 14 200)) → (¬ (barred s.h 81 14)) → (¬ (barred s.h 80 137)) → (¬ (barred s.h 80 200)) → (¬ (bad s.v 14 137)) → (¬ (bad s.v 137 200)) → (¬ (bad s.v 14 80)) → (¬ (barred s.h 80 14)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
  have u13 : ¬ (bad s.v 136 14) := fun w => not_lt_of_ge (le_of_lt (w.2 12 rfl)) u0
  have u14 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u15 : ¬ (bad s.v 136 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u14
  have u16 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u17 : s.v 12 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u0 u16))
  have u18 : ¬ (bad s.v 200 14) := fun w => not_lt_of_ge (le_of_lt (w.2 12 rfl)) u17
  have u19 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u20 : ¬ (bad s.v 200 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u19
  have u21 : ¬ (bad s.v 200 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u16
  have u22 : bad s.v 14 81 := Classical.byContradiction (fun w => discard (s.stay 6 1 0 0 rfl 1 (by decide)) w u4 u5 u6 u2 u3 u13 u15 u1 u18 u20 u21)
  have u23 : s.v 14 < s.v 80 := Classical.byContradiction (fun w => w (u22.2 80 rfl))
  have u24 : ¬ (bad s.v 137 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u14
  have u25 : ¬ (bad s.v 200 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u19
  have u26 : ¬ (bad s.v 200 137) := fun w => not_lt_of_ge (le_of_lt (w.2 136 rfl)) u16
  have u27 : bad s.v 137 14 := Classical.byContradiction (fun w => discard (s.stay 6 0 1 0 rfl 1 (by decide)) u11 u9 u5 u12 u7 u8 w u24 u10 u18 u25 u26)
  have u28 : ¬ (s.v 14 < s.v 136) := fun w => not_lt_of_ge (le_of_lt (u27.1 136 rfl)) w
  exact u28 (lt_trans u23 u14)

theorem deduce112 (s : Obstruction) :
    (s.v 8 < s.v 139) → (¬ (s.v 80 < s.v 137)) → (¬ (barred s.h 80 139)) → (¬ (s.v 12 < s.v 136)) → (¬ (bad s.v 200 139)) → (¬ (barred s.h 80 200)) → (¬ (barred s.h 80 12)) → (¬ (s.v 136 < s.v 192)) → (¬ (s.v 8 < s.v 192)) → (¬ (s.v 8 < s.v 64)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
  have u10 : ¬ (bad s.v 139 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u0
  have u11 : ¬ (s.v 139 < s.v 192) := fun w => u8 (lt_trans u0 w)
  have u12 : ¬ (bad s.v 139 200) := fun w => u11 (w.2 192 rfl)
  have u13 : bad s.v 139 80 := Classical.byContradiction (fun w => deduce66 s u3 u4 w u2 u10 u12 u5 u6 u1 u7)
  have u14 : s.v 64 < s.v 139 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u9)) u0)
  exact not_lt_of_ge (le_of_lt (u13.2 64 rfl)) u14

theorem deduce113 (s : Obstruction) :
    (¬ (s.v 8 < s.v 216)) → (s.q = 0) → (¬ (bad s.v 9 136)) → (¬ (barred s.h 68 9)) → (¬ (bad s.v 9 68)) → (¬ (barred s.h 68 136)) → (¬ (bad s.v 9 218)) → (¬ (barred s.h 68 218)) → (s.v 8 < s.v 137) → (¬ (bad s.v 218 64)) → (¬ (bad s.v 8 141)) → (¬ (bad s.v 218 8)) → (¬ (barred s.h 64 141)) → (¬ (barred s.h 64 8)) → (¬ (barred s.h 64 218)) → (¬ (bad s.v 218 141)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
  have u16 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u17 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u16
  have u18 : ¬ (s.v 8 < s.v 64) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.1 u1).1)) w
  have u19 : s.v 64 < s.v 136 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u18)) u16)
  have u20 : ¬ (bad s.v 136 68) := fun w => not_lt_of_ge (le_of_lt (w.2 64 rfl)) u19
  have u21 : ¬ (s.v 136 < s.v 216) := fun w => u0 (lt_trans u16 w)
  have u22 : ¬ (bad s.v 136 218) := fun w => u21 (w.2 216 rfl)
  have u23 : ¬ (bad s.v 8 64) := fun w => u18 (w.1 8 rfl)
  have u24 : ¬ (bad s.v 8 218) := fun w => u0 (w.2 216 rfl)
  have u25 : ¬ (bad s.v 141 8) := fun w => not_lt_of_ge (le_of_lt (w.1 137 rfl)) u8
  have u26 : s.v 64 < s.v 137 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u18)) u8)
  have u27 : ¬ (bad s.v 141 64) := fun w => not_lt_of_ge (le_of_lt (w.1 137 rfl)) u26
  have u28 : bad s.v 141 218 := Classical.byContradiction (fun w => discard (s.move u1 0 0 5 2 rfl 1 (by decide)) u23 u10 u24 u13 u12 u14 u25 u27 w u11 u9 u15)
  have u29 : s.v 137 < s.v 218 := Classical.byContradiction (fun w => w (u28.1 137 rfl))
  have u30 : s.v 8 < s.v 218 := Classical.byContradiction (fun w => w (lt_trans u8 u29))
  have u31 : ¬ (bad s.v 218 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u30
  have u32 : s.v 64 < s.v 218 := Classical.byContradiction (fun w => w (lt_trans u26 u29))
  have u33 : ¬ (bad s.v 218 68) := fun w => not_lt_of_ge (le_of_lt (w.2 64 rfl)) u32
  have u34 : ¬ (s.v 8 < s.v 128) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.1 u1).2.1)) w
  have u35 : s.v 128 < s.v 218 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u34)) u30)
  have u36 : ¬ (bad s.v 218 136) := fun w => not_lt_of_ge (le_of_lt (w.2 128 rfl)) u35
  exact discard (s.move u1 1 4 0 2 rfl 1 (by decide)) u4 u2 u6 u3 u5 u7 u17 u20 u22 u31 u33 u36

theorem deduce114 (s : Obstruction) :
    (¬ (s.v 136 < s.v 192)) → (¬ (barred s.h 64 220)) → (¬ (barred s.h 64 10)) → (¬ (barred s.h 64 8)) → (¬ (barred s.h 68 9)) → (¬ (barred s.h 139 204)) → (¬ (barred s.h 139 8)) → (¬ (barred s.h 80 12)) → (¬ (barred s.h 141 10)) → (¬ (barred s.h 82 9)) → (¬ (barred s.h 80 10)) → (¬ (barred s.h 80 8)) → (¬ (barred s.h 80 9)) → (¬ (barred s.h 64 12)) → (¬ (barred s.h 64 9)) → (¬ (barred s.h 142 9)) → (s.h 80) → (¬ (s.v 80 < s.v 138)) → (¬ (barred s.h 84 10)) → (¬ (barred s.h 202 9)) → (¬ (barred s.h 85 10)) → (¬ (barred s.h 84 9)) → (¬ (barred s.h 86 9)) → (¬ (barred s.h 204 9)) → (¬ (barred s.h 8 204)) → (¬ (barred s.h 82 8)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25
  have u26 : ¬ (barred s.h 84 11) := fun w => w.1 80 rfl u16
  have u27 : ¬ (s.v 9 < s.v 136) := fun w => deduce92 s w u17
  have u28 : ¬ (bad s.v 11 136) := fun w => u27 (w.1 9 rfl)
  have u29 : ¬ (bad s.v 136 200) := fun w => u0 (w.2 192 rfl)
  have u30 : ¬ (barred s.h 84 136) := fun w => w.1 80 rfl u16
  have u31 : ¬ (barred s.h 84 200) := fun w => w.1 80 rfl u16
  have u32 : ¬ (barred s.h 80 136) := fun w => w.1 80 rfl u16
  have u33 : ¬ (barred s.h 80 11) := fun w => w.1 80 rfl u16
  have u34 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u35 : ¬ (s.v 9 < s.v 80) := fun w => u27 (lt_trans w u34)
  have u36 : ¬ (bad s.v 11 80) := fun w => u35 (w.1 9 rfl)
  have u37 : ¬ (s.v 9 < s.v 204) := fun w => deduce90 s w
  have u38 : ¬ (bad s.v 11 204) := fun w => u37 (w.1 9 rfl)
  have u39 : ¬ (barred s.h 80 204) := fun w => w.1 80 rfl u16
  have u40 : ¬ (s.v 10 < s.v 136) := fun w => deduce41 s w u26 u28 u29 u30 u31 u32 u33 u36 u38 u39
  have u41 : ¬ (bad s.v 10 137) := fun w => u40 (w.2 136 rfl)
  have u42 : ¬ (barred s.h 84 137) := fun w => w.1 80 rfl u16
  have u43 : ¬ (s.v 10 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp u40)) w
  have u44 : ¬ (bad s.v 10 200) := fun w => u43 (w.2 192 rfl)
  have u45 : ¬ (s.v 10 < s.v 80) := fun w => u40 (lt_trans w u34)
  have u46 : ¬ (bad s.v 10 84) := fun w => u45 (w.2 80 rfl)
  have u47 : ¬ (barred s.h 84 202) := fun w => w.1 80 rfl u16
  have u48 : ¬ (barred s.h 80 202) := fun w => w.1 80 rfl u16
  have u49 : ¬ (barred s.h 80 141) := fun w => w.1 80 rfl u16
  have u50 : ¬ (bad s.v 10 80) := fun w => u45 (w.1 10 rfl)
  have u51 : ¬ (barred s.h 80 200) := fun w => w.1 80 rfl u16
  have u52 : ¬ (barred s.h 80 137) := fun w => w.1 80 rfl u16
  have u53 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u54 : ¬ (s.v 10 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u53) (not_lt.mp u40)) w
  have u55 : ¬ (bad s.v 10 204) := fun w => u54 (w.1 10 rfl)
  have u56 : ¬ (barred s.h 80 206) := fun w => w.1 80 rfl u16
  have u57 : ¬ (s.v 80 < s.v 137) := fun w => deduce100 s w u41 u18 u31 u42 u44 u46 u12 u27 u11 u21 u47 u30 u48 u32 u49 u50 u10 u51 u52 u39 u55 u56
  have u58 : ¬ (s.v 9 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp u27)) w
  have u59 : ¬ (bad s.v 9 200) := fun w => u58 (w.2 192 rfl)
  have u60 : ¬ (bad s.v 9 80) := fun w => u35 (w.1 9 rfl)
  have u61 : ¬ (s.v 82 < s.v 136) := fun w => deduce84 s u16 u29 u11 u10 u18 u8 u59 u9 w u25 u24 u22 u12 u60 u21 u27
  have u62 : ¬ (bad s.v 9 82) := fun w => u35 (w.2 80 rfl)
  have u63 : ¬ (bad s.v 9 140) := fun w => u27 (w.2 136 rfl)
  have u64 : ¬ (s.h 136) := fun w => deduce75 s u61 w u62 u63 u59 u0
  have u65 : ¬ (barred s.h 86 136) := fun w => u64 (w.2 136 rfl)
  have u66 : ¬ (bad s.v 82 136) := fun w => u61 (w.1 82 rfl)
  have u67 : ¬ (bad s.v 9 136) := fun w => u27 (w.1 9 rfl)
  have u68 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u69 : s.v 8 < s.v 82 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u61) (not_lt.mp w)) u68)
  have u70 : ¬ (bad s.v 82 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u69
  have u71 : ¬ (s.h 200) := fun w => deduce97 s w u66 u23 u67 u70 u62
  have u72 : ¬ (barred s.h 86 200) := fun w => u71 (w.2 200 rfl)
  have u73 : ¬ (s.v 84 < s.v 136) := fun w => deduce98 s w u29 u22 u59 u65 u72 u27
  have u74 : s.v 136 < s.v 202 := Classical.byContradiction (fun w => deduce110 s w u0 u7 u13 u3 u14 u1 u5 u6 u12 u15 u16 u17 u11 u10 u18 u19 u20 u61 u73 u9 u21)
  have u75 : bad s.v 8 137 := Classical.byContradiction (fun w => deduce99 s u74 w u52 u56 u11 u12 u32 u60 u67 u57)
  have u76 : s.v 0 < s.v 137 := Classical.byContradiction (fun w => w (u75.1 0 rfl))
  have u77 : s.v 0 < s.v 80 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u57) (not_lt.mp w)) u76)
  have u78 : s.q = 0 := Classical.byContradiction (fun w => deduce2 s u77 w)
  have u79 : ¬ (s.v 8 < s.v 64) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.1 u78).1)) w
  have u80 : ¬ (bad s.v 10 64) := fun w => u79 (w.1 8 rfl)
  have u81 : ¬ (bad s.v 10 220) := fun w => u54 (w.2 204 rfl)
  have u82 : ¬ (barred s.h 64 137) := fun w => u64 (w.2 136 rfl)
  have u83 : s.v 8 < s.v 137 := Classical.byContradiction (fun w => w (u75.1 8 rfl))
  have u84 : ¬ (bad s.v 137 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u83
  have u85 : s.v 8 < s.v 129 := Classical.byContradiction (fun w => w (u75.2 129 rfl))
  have u86 : s.v 64 < s.v 129 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u79)) u85)
  have u87 : ¬ (bad s.v 137 64) := fun w => not_lt_of_ge (le_of_lt (w.1 129 rfl)) u86
  have u88 : ¬ (bad s.v 137 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u34
  have u89 : ¬ (bad s.v 137 204) := fun w => u53 (w.1 136 rfl)
  have u90 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u91 : ¬ (bad s.v 204 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u90
  have u92 : s.v 137 < s.v 200 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u57)) u90)
  have u93 : ¬ (bad s.v 204 137) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u92
  have u94 : bad s.v 204 10 := Classical.byContradiction (fun w => discard (s.stay 2 0 1 4 rfl 1 (by decide)) u50 u41 u55 u10 u52 u39 u84 u88 u89 w u91 u93)
  have u95 : ¬ (s.v 8 < s.v 204) := fun w => not_lt_of_ge (le_of_lt (u94.2 8 rfl)) w
  have u96 : ¬ (s.v 137 < s.v 204) := fun w => u95 (lt_trans u83 w)
  have u97 : ¬ (bad s.v 137 220) := fun w => u96 (w.2 204 rfl)
  have u98 : ¬ (bad s.v 8 64) := fun w => u79 (w.1 8 rfl)
  have u99 : ¬ (barred s.h 80 139) := fun w => w.1 80 rfl u16
  have u100 : ¬ (barred s.h 81 136) := fun w => w.1 80 rfl u16
  have u101 : ¬ (barred s.h 81 200) := fun w => w.1 80 rfl u16
  have u102 : ¬ (bad s.v 14 136) := fun w => u40 (w.1 10 rfl)
  have u103 : ¬ (s.v 10 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u94.1 200 rfl)) w
  have u104 : ¬ (bad s.v 14 200) := fun w => u103 (w.1 10 rfl)
  have u105 : ¬ (barred s.h 81 14) := fun w => w.1 80 rfl u16
  have u106 : ¬ (s.v 10 < s.v 137) := fun w => not_lt_of_ge (le_trans (not_lt.mp u57) (not_lt.mp u45)) w
  have u107 : ¬ (bad s.v 14 137) := fun w => u106 (w.1 10 rfl)
  have u108 : ¬ (bad s.v 9 206) := fun w => u37 (w.2 204 rfl)
  have u109 : ¬ (s.v 137 < s.v 192) := fun w => deduce64 s u74 u57 u56 u11 w u52 u12 u32 u60 u108 u67
  have u110 : ¬ (bad s.v 137 200) := fun w => u109 (w.2 192 rfl)
  have u111 : ¬ (bad s.v 14 80) := fun w => u45 (w.1 10 rfl)
  have u112 : ¬ (barred s.h 80 14) := fun w => w.1 80 rfl u16
  have u113 : ¬ (s.v 12 < s.v 136) := fun w => deduce111 s w u29 u100 u101 u102 u104 u105 u52 u51 u107 u110 u111 u112
  have u114 : s.v 138 < s.v 200 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u17)) u90)
  have u115 : ¬ (bad s.v 200 139) := fun w => not_lt_of_ge (le_of_lt (w.2 138 rfl)) u114
  have u116 : ¬ (s.v 8 < s.v 192) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.1 u78).2.2)) w
  have u117 : ¬ (s.v 8 < s.v 139) := fun w => deduce112 s w u57 u99 u113 u115 u51 u7 u0 u116 u79
  have u118 : ¬ (bad s.v 8 139) := fun w => u117 (w.1 8 rfl)
  have u119 : ¬ (bad s.v 8 220) := fun w => u95 (w.2 204 rfl)
  have u120 : ¬ (bad s.v 8 80) := fun w => deduce88 s w
  have u121 : ¬ (bad s.v 8 204) := fun w => u95 (w.1 8 rfl)
  have u122 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u123 : ¬ (bad s.v 80 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u122
  have u124 : ¬ (bad s.v 80 139) := fun w => u17 (w.2 138 rfl)
  have u125 : ¬ (bad s.v 9 204) := fun w => u37 (w.1 9 rfl)
  have u126 : ¬ (s.v 80 < s.v 204) := fun w => deduce58 s w u67 u62 u125
  have u127 : ¬ (bad s.v 80 204) := fun w => u126 (w.1 80 rfl)
  have u128 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u129 : ¬ (bad s.v 204 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u128
  have u130 : s.v 139 < s.v 200 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u117)) u128)
  have u131 : ¬ (bad s.v 204 139) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u130
  have u132 : barred s.h 139 80 := Classical.byContradiction (fun w => discard (s.stay 0 0 3 4 rfl 2 (by decide)) u120 u118 u121 u123 u124 u127 u6 w u5 u129 u91 u131)
  have u133 : s.h 64 := Classical.byContradiction (fun w => w (u132.2 64 rfl))
  have u134 : ¬ (barred s.h 64 139) := fun w => w.1 64 rfl u133
  have u135 : ¬ (bad s.v 139 8) := fun w => not_lt_of_ge (le_of_lt (w.1 137 rfl)) u83
  have u136 : s.v 64 < s.v 137 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u79)) u83)
  have u137 : ¬ (bad s.v 139 64) := fun w => not_lt_of_ge (le_of_lt (w.1 137 rfl)) u136
  have u138 : s.v 80 < s.v 202 := Classical.byContradiction (fun w => w (lt_trans u34 u74))
  have u139 : s.v 8 < s.v 202 := Classical.byContradiction (fun w => w (lt_trans u122 u138))
  have u140 : s.v 64 < s.v 202 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u79)) u139)
  have u141 : ¬ (bad s.v 9 138) := fun w => u27 (w.2 136 rfl)
  have u142 : ¬ (bad s.v 204 138) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u114
  have u143 : ¬ (s.v 9 < s.v 202) := fun w => deduce11 s u16 w u60 u108 u12 u141 u142 u125
  have u144 : ¬ (s.v 9 < s.v 64) := fun w => u143 (lt_trans w u140)
  have u145 : ¬ (bad s.v 9 68) := fun w => u144 (w.2 64 rfl)
  have u146 : ¬ (barred s.h 68 136) := fun w => u64 (w.2 136 rfl)
  have u147 : ¬ (bad s.v 9 218) := fun w => u143 (w.2 202 rfl)
  have u148 : ¬ (barred s.h 68 218) := fun w => w.1 64 rfl u133
  have u149 : ¬ (bad s.v 218 64) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u140
  have u150 : ¬ (bad s.v 200 141) := fun w => not_lt_of_ge (le_of_lt (w.2 137 rfl)) u92
  have u151 : ¬ (bad s.v 10 141) := fun w => u106 (w.2 137 rfl)
  have u152 : ¬ (s.v 8 < s.v 141) := fun w => deduce103 s w u116 u10 u51 u150 u50 u151 u49 u44 u79
  have u153 : ¬ (bad s.v 8 141) := fun w => u152 (w.1 8 rfl)
  have u154 : ¬ (bad s.v 218 8) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u139
  have u155 : ¬ (s.v 80 < s.v 192) := fun w => u116 (lt_trans u122 w)
  have u156 : ¬ (barred s.h 82 140) := fun w => w.1 80 rfl u16
  have u157 : ¬ (barred s.h 82 200) := fun w => w.1 80 rfl u16
  have u158 : ¬ (s.h 137) := fun w => deduce79 s u155 u44 u50 u151 u8 w u150 u59 u156 u62 u63 u9 u157
  have u159 : ¬ (barred s.h 64 141) := fun w => u158 (w.2 137 rfl)
  have u160 : ¬ (barred s.h 64 218) := fun w => w.1 64 rfl u133
  have u161 : s.v 141 < s.v 202 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u152)) u139)
  have u162 : ¬ (bad s.v 218 141) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u161
  have u163 : s.v 8 < s.v 216 := Classical.byContradiction (fun w => deduce113 s w u78 u67 u4 u145 u146 u147 u148 u83 u149 u153 u154 u159 u3 u160 u162)
  have u164 : ¬ (bad s.v 220 8) := fun w => not_lt_of_ge (le_of_lt (w.1 216 rfl)) u163
  have u165 : s.v 64 < s.v 216 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u79)) u163)
  have u166 : ¬ (bad s.v 220 64) := fun w => not_lt_of_ge (le_of_lt (w.1 216 rfl)) u165
  have u167 : s.v 139 < s.v 216 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u117)) u163)
  have u168 : ¬ (bad s.v 220 139) := fun w => not_lt_of_ge (le_of_lt (w.1 216 rfl)) u167
  have u169 : bad s.v 139 220 := Classical.byContradiction (fun w => discard (s.move u78 0 0 3 4 rfl 1 (by decide)) u98 u118 u119 u3 u134 u1 u135 u137 w u164 u166 u168)
  have u170 : s.v 137 < s.v 220 := Classical.byContradiction (fun w => w (u169.1 137 rfl))
  have u171 : s.v 8 < s.v 220 := Classical.byContradiction (fun w => w (lt_trans u83 u170))
  have u172 : ¬ (bad s.v 220 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u171
  have u173 : ¬ (bad s.v 220 137) := fun w => not_lt_of_ge (le_of_lt (w.1 220 rfl)) u170
  exact discard (s.move u78 2 0 1 4 rfl 1 (by decide)) u80 u41 u81 u2 u82 u1 u84 u87 u97 u172 u166 u173

theorem deduce115 (s : Obstruction) :
    (s.v 80 < s.v 140) → (¬ (bad s.v 141 8)) → (¬ (bad s.v 8 141)) → (¬ (bad s.v 202 141)) → (¬ (bad s.v 8 202)) → (¬ (barred s.h 80 8)) → (¬ (barred s.h 80 202)) → (¬ (barred s.h 80 141)) → (¬ (s.v 80 < s.v 202)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8
  have u9 : ¬ (bad s.v 8 80) := fun w => deduce88 s w
  have u10 : ¬ (bad s.v 141 80) := fun w => not_lt_of_ge (le_of_lt (w.1 140 rfl)) u0
  have u11 : ¬ (s.v 140 < s.v 202) := fun w => u8 (lt_trans u0 w)
  have u12 : ¬ (bad s.v 141 202) := fun w => u11 (w.1 140 rfl)
  have u13 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u14 : ¬ (bad s.v 202 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u13
  have u15 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u16 : ¬ (bad s.v 202 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u15
  exact discard (s.stay 0 0 5 2 rfl 1 (by decide)) u9 u2 u4 u5 u7 u6 u1 u10 u12 u14 u16 u3

theorem deduce116 (s : Obstruction) :
    (s.v 84 < s.v 136) → (¬ (bad s.v 202 137)) → (¬ (barred s.h 84 202)) → (¬ (barred s.h 84 137)) → (¬ (bad s.v 8 137)) → (¬ (bad s.v 8 202)) → (¬ (barred s.h 84 8)) → (¬ (bad s.v 137 202)) → (¬ (s.v 0 < s.v 136)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8
  have u9 : ¬ (s.v 0 < s.v 84) := fun w => u8 (lt_trans w u0)
  have u10 : ¬ (bad s.v 8 84) := fun w => u9 (w.1 0 rfl)
  have u11 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u12 : ¬ (bad s.v 137 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u11
  have u13 : ¬ (bad s.v 137 84) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u0
  have u14 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u15 : ¬ (bad s.v 202 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u14
  have u16 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u17 : s.v 84 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u0 u16))
  have u18 : ¬ (bad s.v 202 84) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u17
  exact discard (s.stay 0 4 1 2 rfl 1 (by decide)) u10 u4 u5 u6 u3 u2 u12 u13 u7 u15 u18 u1

theorem deduce117 (s : Obstruction) :
    (s.v 80 < s.v 201) → (¬ (barred s.h 80 10)) → (¬ (barred s.h 80 136)) → (¬ (barred s.h 80 205)) → (¬ (bad s.v 8 138)) → (¬ (barred s.h 80 138)) → (¬ (barred s.h 80 8)) → (¬ (s.v 80 < s.v 138)) → (¬ (barred s.h 84 10)) → (¬ (barred s.h 84 201)) → (¬ (barred s.h 84 136)) → (¬ (s.v 10 < s.v 136)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
  have u12 : s.v 136 < s.v 201 := Classical.byContradiction (fun w => deduce104 s w u0 u8 u9 u10 u11)
  have u13 : ¬ (bad s.v 8 80) := fun w => deduce88 s w
  have u14 : ¬ (bad s.v 10 136) := fun w => u11 (w.1 10 rfl)
  have u15 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u16 : ¬ (s.v 10 < s.v 80) := fun w => u11 (lt_trans w u15)
  have u17 : ¬ (bad s.v 10 80) := fun w => u16 (w.1 10 rfl)
  have u18 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u19 : ¬ (s.v 10 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u18) (not_lt.mp u11)) w
  have u20 : ¬ (bad s.v 10 205) := fun w => u19 (w.2 204 rfl)
  have u21 : bad s.v 8 205 := Classical.byContradiction (fun w => deduce68 s u12 u4 u3 u6 u13 w u5 u14 u17 u1 u2 u20 u7)
  have u22 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u23 : ¬ (bad s.v 136 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u22
  have u24 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u15
  have u25 : ¬ (bad s.v 136 205) := fun w => u18 (w.2 204 rfl)
  have u26 : ¬ (bad s.v 205 80) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u0
  have u27 : ¬ (bad s.v 205 136) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u12
  have u28 : bad s.v 205 10 := Classical.byContradiction (fun w => discard (s.stay 2 0 0 5 rfl 1 (by decide)) u17 u14 u20 u1 u2 u3 u23 u24 u25 w u26 u27)
  have u29 : ¬ (s.v 8 < s.v 205) := fun w => not_lt_of_ge (le_of_lt (u28.2 8 rfl)) w
  exact u29 (u21.1 8 rfl)

theorem deduce118 (s : Obstruction) :
    (¬ (bad s.v 136 14)) → (¬ (bad s.v 14 200)) → (¬ (barred s.h 81 136)) → (¬ (barred s.h 81 200)) → (¬ (bad s.v 200 14)) → (¬ (bad s.v 136 200)) → (¬ (barred s.h 81 14)) → (¬ (barred s.h 80 136)) → (¬ (barred s.h 80 14)) → (¬ (s.v 10 < s.v 136)) → (¬ (barred s.h 80 201)) → (¬ (s.v 136 < s.v 201)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
  have u12 : ¬ (bad s.v 14 136) := fun w => u9 (w.1 10 rfl)
  have u13 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u14 : ¬ (bad s.v 136 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u13
  have u15 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u16 : ¬ (bad s.v 200 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u15
  have u17 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u18 : ¬ (bad s.v 200 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u17
  have u19 : bad s.v 14 81 := Classical.byContradiction (fun w => discard (s.stay 6 1 0 0 rfl 1 (by decide)) w u12 u1 u6 u2 u3 u0 u14 u5 u4 u16 u18)
  have u20 : s.v 14 < s.v 80 := Classical.byContradiction (fun w => w (u19.2 80 rfl))
  have u21 : bad s.v 201 14 := Classical.byContradiction (fun w => deduce42 s u11 u0 u7 u8 w u10 u9)
  have u22 : ¬ (s.v 14 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u21.1 200 rfl)) w
  exact u22 (lt_trans u20 u15)

theorem deduce119 (s : Obstruction) :
    (s.v 13 < s.v 200) → (¬ (bad s.v 136 202)) → (¬ (barred s.h 80 202)) → (¬ (bad s.v 13 202)) → (¬ (bad s.v 13 136)) → (¬ (bad s.v 13 80)) → (¬ (barred s.h 80 136)) → (¬ (barred s.h 80 13)) → (¬ (s.v 128 < s.v 200)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8
  have u9 : s.v 13 < s.v 128 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u8) (not_lt.mp w)) u0)
  have u10 : ¬ (bad s.v 136 13) := fun w => not_lt_of_ge (le_of_lt (w.1 128 rfl)) u9
  have u11 : ¬ (bad s.v 202 13) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u0
  have u12 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u13 : ¬ (bad s.v 202 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u12
  have u14 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u15 : ¬ (bad s.v 202 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u14
  have u16 : bad s.v 136 80 := Classical.byContradiction (fun w => discard (s.stay 5 0 0 2 rfl 1 (by decide)) u5 u4 u3 u7 u6 u2 u10 w u1 u11 u13 u15)
  have u17 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  exact not_lt_of_ge (le_of_lt (u16.1 136 rfl)) u17

theorem deduce120 (s : Obstruction) :
    (¬ (s.v 11 < s.v 200)) → (¬ (bad s.v 200 11)) → (¬ (barred s.h 80 200)) → (¬ (bad s.v 140 200)) → (¬ (bad s.v 11 80)) → (¬ (bad s.v 140 11)) → (¬ (barred s.h 80 11)) → (¬ (barred s.h 80 140)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7
  have u8 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u9 : ¬ (s.v 11 < s.v 136) := fun w => u0 (lt_trans w u8)
  have u10 : ¬ (bad s.v 11 140) := fun w => u9 (w.2 136 rfl)
  have u11 : ¬ (bad s.v 11 200) := fun w => u0 (w.1 11 rfl)
  have u12 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u13 : ¬ (bad s.v 140 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u12
  have u14 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u15 : ¬ (bad s.v 200 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u14
  have u16 : ¬ (bad s.v 200 140) := fun w => not_lt_of_ge (le_of_lt (w.2 136 rfl)) u8
  exact discard (s.stay 3 0 4 0 rfl 1 (by decide)) u4 u10 u11 u6 u7 u2 u5 u13 u3 u1 u15 u16

theorem deduce121 (s : Obstruction) :
    (s.v 11 < s.v 200) → (¬ (barred s.h 80 136)) → (¬ (bad s.v 11 80)) → (¬ (barred s.h 80 11)) → (¬ (bad s.v 11 136)) → (¬ (barred s.h 80 204)) → (¬ (s.v 128 < s.v 200)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : ¬ (s.v 9 < s.v 204) := fun w => deduce90 s w
  have u8 : ¬ (bad s.v 11 204) := fun w => u7 (w.1 9 rfl)
  have u9 : s.v 11 < s.v 128 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u6) (not_lt.mp w)) u0)
  have u10 : ¬ (bad s.v 136 11) := fun w => not_lt_of_ge (le_of_lt (w.1 128 rfl)) u9
  have u11 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u12 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u11
  have u13 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u14 : ¬ (bad s.v 136 204) := fun w => u13 (w.1 136 rfl)
  have u15 : ¬ (bad s.v 204 11) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u0
  have u16 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u17 : ¬ (bad s.v 204 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u16
  have u18 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u19 : ¬ (bad s.v 204 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u18
  exact discard (s.stay 3 0 0 4 rfl 1 (by decide)) u2 u4 u8 u3 u1 u5 u10 u12 u14 u15 u17 u19

theorem deduce122 (s : Obstruction) :
    (s.v 80 < s.v 137) → (¬ (bad s.v 14 200)) → (¬ (barred s.h 80 200)) → (¬ (barred s.h 80 14)) → (¬ (barred s.h 80 137)) → (¬ (barred s.h 81 136)) → (¬ (barred s.h 81 200)) → (¬ (s.v 128 < s.v 200)) → (¬ (barred s.h 81 14)) → (¬ (barred s.h 80 136)) → (¬ (s.v 10 < s.v 136)) → (¬ (barred s.h 80 201)) → (¬ (s.v 136 < s.v 201)) → (¬ (barred s.h 84 10)) → (¬ (barred s.h 84 200)) → (¬ (barred s.h 84 137)) → (¬ (barred s.h 80 9)) → (¬ (s.v 9 < s.v 136)) → (¬ (barred s.h 80 8)) → (¬ (barred s.h 84 9)) → (¬ (barred s.h 84 202)) → (¬ (barred s.h 84 136)) → (¬ (barred s.h 80 202)) → (¬ (barred s.h 80 141)) → (¬ (barred s.h 80 10)) → (¬ (barred s.h 80 204)) → (¬ (barred s.h 80 206)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26
  have u27 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u28 : ¬ (s.v 9 < s.v 80) := fun w => u17 (lt_trans w u27)
  have u29 : ¬ (bad s.v 9 80) := fun w => u28 (w.1 9 rfl)
  have u30 : ¬ (s.v 10 < s.v 80) := fun w => u10 (lt_trans w u27)
  have u31 : ¬ (bad s.v 10 80) := fun w => u30 (w.1 10 rfl)
  have u32 : ¬ (bad s.v 10 137) := fun w => u10 (w.2 136 rfl)
  have u33 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u34 : ¬ (s.v 10 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u33) (not_lt.mp u10)) w
  have u35 : ¬ (bad s.v 10 204) := fun w => u34 (w.1 10 rfl)
  have u36 : ¬ (bad s.v 10 84) := fun w => u30 (w.2 80 rfl)
  have u37 : bad s.v 204 137 := Classical.byContradiction (fun w => deduce78 s u0 w u18 u16 u9 u29 u19 u20 u21 u17 u22 u23 u31 u24 u2 u4 u25 u32 u35 u13 u15 u14 u36 u26)
  have u38 : ¬ (s.v 137 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u37.1 200 rfl)) w
  have u39 : ¬ (bad s.v 137 200) := fun w => u38 (w.1 137 rfl)
  have u40 : bad s.v 10 200 := Classical.byContradiction (fun w => deduce100 s u0 u32 u13 u14 u15 w u36 u16 u17 u18 u19 u20 u21 u22 u9 u23 u31 u24 u2 u4 u25 u35 u26)
  have u41 : s.v 10 < s.v 200 := Classical.byContradiction (fun w => w (u40.1 10 rfl))
  have u42 : ¬ (bad s.v 200 14) := fun w => not_lt_of_ge (le_of_lt (w.2 10 rfl)) u41
  have u43 : ¬ (bad s.v 14 80) := fun w => u30 (w.1 10 rfl)
  have u44 : s.v 10 < s.v 137 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u38) (not_lt.mp w)) u41)
  have u45 : ¬ (bad s.v 137 14) := fun w => not_lt_of_ge (le_of_lt (w.2 10 rfl)) u44
  have u46 : ¬ (bad s.v 136 14) := fun w => deduce83 s w u39 u2 u42 u43 u45 u3 u4 u7
  have u47 : ¬ (bad s.v 136 200) := fun w => u7 (w.1 128 rfl)
  exact deduce118 s u46 u1 u5 u6 u42 u47 u8 u9 u3 u10 u11 u12

theorem deduce123 (s : Obstruction) :
    (s.v 10 < s.v 200) → (¬ (bad s.v 140 10)) → (¬ (s.v 11 < s.v 200)) → (¬ (bad s.v 11 80)) → (¬ (barred s.h 80 11)) → (¬ (barred s.h 80 140)) → (¬ (bad s.v 10 140)) → (¬ (barred s.h 80 10)) → (¬ (bad s.v 10 80)) → (¬ (barred s.h 80 201)) → (¬ (bad s.v 10 201)) → (¬ (barred s.h 80 200)) → (¬ (bad s.v 140 201)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
  have u13 : ¬ (bad s.v 200 11) := fun w => not_lt_of_ge (le_of_lt (w.2 10 rfl)) u0
  have u14 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u15 : ¬ (bad s.v 140 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u14
  have u16 : ¬ (bad s.v 201 10) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u0
  have u17 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u18 : ¬ (bad s.v 201 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u17
  have u19 : bad s.v 201 140 := Classical.byContradiction (fun w => discard (s.stay 2 0 4 1 rfl 1 (by decide)) u8 u6 u10 u7 u5 u9 u1 u15 u12 u16 u18 w)
  have u20 : ¬ (s.v 140 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u19.1 200 rfl)) w
  have u21 : ¬ (bad s.v 140 200) := fun w => u20 (w.1 140 rfl)
  have u22 : bad s.v 140 11 := Classical.byContradiction (fun w => deduce120 s u2 u13 u11 u21 u3 w u4 u5)
  have u23 : ¬ (s.v 10 < s.v 140) := fun w => not_lt_of_ge (le_of_lt (u22.2 10 rfl)) w
  exact not_lt_of_ge (le_trans (not_lt.mp u20) (not_lt.mp u23)) u0

theorem deduce124 (s : Obstruction) :
    (¬ (s.v 80 < s.v 137)) → (¬ (barred s.h 80 8)) → (¬ (barred s.h 80 202)) → (¬ (barred s.h 80 141)) → (¬ (s.v 0 < s.v 200)) → (¬ (barred s.h 80 10)) → (¬ (barred s.h 80 200)) → (¬ (s.v 11 < s.v 200)) → (¬ (barred s.h 80 11)) → (¬ (barred s.h 80 140)) → (¬ (barred s.h 80 201)) → (¬ (s.v 80 < s.v 201)) → (¬ (s.v 10 < s.v 136)) → (¬ (s.v 80 < s.v 138)) → (¬ (s.v 81 < s.v 136)) → (¬ (barred s.h 84 202)) → (¬ (barred s.h 84 137)) → (¬ (barred s.h 84 8)) → (¬ (bad s.v 136 200)) → (¬ (barred s.h 82 136)) → (¬ (barred s.h 82 200)) → (¬ (barred s.h 82 13)) → (¬ (bad s.v 13 202)) → (¬ (barred s.h 80 136)) → (¬ (barred s.h 80 13)) → (¬ (barred s.h 84 9)) → (¬ (barred s.h 84 136)) → (¬ (barred s.h 80 137)) → (¬ (barred s.h 80 206)) → (¬ (barred s.h 80 9)) → (¬ (barred s.h 82 204)) → (¬ (barred s.h 82 137)) → (s.v 80 < s.v 192) → (¬ (barred s.h 82 8)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33
  have u34 : ¬ (s.v 9 < s.v 136) := fun w => deduce92 s w u13
  have u35 : ¬ (bad s.v 13 136) := fun w => u34 (w.1 9 rfl)
  have u36 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u37 : s.v 137 < s.v 200 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u0)) u36)
  have u38 : ¬ (s.v 0 < s.v 137) := fun w => u4 (lt_trans w u37)
  have u39 : ¬ (bad s.v 8 137) := fun w => u38 (w.1 0 rfl)
  have u40 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u41 : ¬ (s.v 9 < s.v 80) := fun w => u34 (lt_trans w u40)
  have u42 : ¬ (bad s.v 9 80) := fun w => u41 (w.1 9 rfl)
  have u43 : ¬ (bad s.v 9 136) := fun w => u34 (w.1 9 rfl)
  have u44 : ¬ (s.v 136 < s.v 202) := fun w => deduce99 s w u39 u27 u28 u1 u29 u23 u42 u43 u0
  have u45 : ¬ (bad s.v 136 202) := fun w => u44 (w.1 136 rfl)
  have u46 : ¬ (bad s.v 13 80) := fun w => u41 (w.1 9 rfl)
  have u47 : ¬ (s.v 12 < s.v 136) := fun w => deduce67 s w u18 u35 u21 u19 u20 u2 u22 u45 u46 u23 u24
  have u48 : ¬ (bad s.v 204 137) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u37
  have u49 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u50 : ¬ (s.v 0 < s.v 136) := fun w => u4 (lt_trans w u49)
  have u51 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u52 : ¬ (s.v 0 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u51) (not_lt.mp u50)) w
  have u53 : ¬ (bad s.v 8 204) := fun w => u52 (w.1 0 rfl)
  have u54 : ¬ (s.v 82 < s.v 136) := fun w => deduce80 s u32 u48 u30 u31 u53 w u33 u0
  have u55 : ¬ (bad s.v 202 137) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u37
  have u56 : ¬ (s.v 0 < s.v 80) := fun w => u50 (lt_trans w u40)
  have u57 : ¬ (s.v 80 < s.v 202) := fun w => deduce65 s w u44 u15 u25 u26 u34
  have u58 : ¬ (s.v 0 < s.v 202) := fun w => not_lt_of_ge (le_trans (not_lt.mp u57) (not_lt.mp u56)) w
  have u59 : ¬ (bad s.v 8 202) := fun w => u58 (w.1 0 rfl)
  have u60 : ¬ (bad s.v 137 202) := fun w => u44 (w.1 136 rfl)
  have u61 : ¬ (s.v 84 < s.v 136) := fun w => deduce116 s w u55 u15 u16 u39 u59 u17 u60 u50
  have u62 : ¬ (bad s.v 9 82) := fun w => u41 (w.2 80 rfl)
  have u63 : ¬ (s.v 9 < s.v 204) := fun w => deduce90 s w
  have u64 : ¬ (bad s.v 9 204) := fun w => u63 (w.1 9 rfl)
  have u65 : ¬ (s.v 80 < s.v 204) := fun w => deduce58 s w u43 u62 u64
  have u66 : s.v 80 < s.v 140 := Classical.byContradiction (fun w => s.complete u34 u12 u47 u14 u54 u61 u0 u13 w u11 u57 u65)
  have u67 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u68 : s.v 8 < s.v 140 := Classical.byContradiction (fun w => w (lt_trans u67 u66))
  have u69 : ¬ (bad s.v 141 8) := fun w => not_lt_of_ge (le_of_lt (w.1 140 rfl)) u68
  have u70 : ¬ (bad s.v 141 80) := fun w => not_lt_of_ge (le_of_lt (w.1 140 rfl)) u66
  have u71 : ¬ (bad s.v 140 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u68
  have u72 : ¬ (bad s.v 11 80) := fun w => u41 (w.1 9 rfl)
  have u73 : ¬ (bad s.v 10 140) := fun w => u12 (w.2 136 rfl)
  have u74 : ¬ (s.v 10 < s.v 80) := fun w => u12 (lt_trans w u40)
  have u75 : ¬ (bad s.v 10 80) := fun w => u74 (w.1 10 rfl)
  have u76 : ¬ (s.v 136 < s.v 201) := fun w => u11 (lt_trans u40 w)
  have u77 : ¬ (s.v 10 < s.v 201) := fun w => not_lt_of_ge (le_trans (not_lt.mp u76) (not_lt.mp u12)) w
  have u78 : ¬ (bad s.v 10 201) := fun w => u77 (w.1 10 rfl)
  have u79 : ¬ (s.v 140 < s.v 201) := fun w => u11 (lt_trans u66 w)
  have u80 : ¬ (bad s.v 140 201) := fun w => u79 (w.1 140 rfl)
  have u81 : ¬ (s.v 10 < s.v 200) := fun w => deduce123 s w u71 u7 u72 u8 u9 u73 u5 u75 u10 u78 u6 u80
  have u82 : ¬ (bad s.v 10 200) := fun w => u81 (w.1 10 rfl)
  have u83 : ¬ (bad s.v 200 141) := fun w => not_lt_of_ge (le_of_lt (w.2 137 rfl)) u37
  have u84 : ¬ (s.v 10 < s.v 137) := fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp u74)) w
  have u85 : ¬ (bad s.v 10 141) := fun w => u84 (w.2 137 rfl)
  have u86 : s.v 141 < s.v 200 := Classical.byContradiction (fun w => deduce43 s w u70 u5 u6 u82 u75 u83 u85 u3)
  have u87 : ¬ (s.v 0 < s.v 141) := fun w => u4 (lt_trans w u86)
  have u88 : ¬ (bad s.v 8 141) := fun w => u87 (w.1 0 rfl)
  have u89 : ¬ (bad s.v 202 141) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u86
  exact deduce115 s u66 u69 u88 u89 u59 u1 u2 u3 u57

theorem deduce125 (s : Obstruction) :
    (¬ (s.h 8)) → (¬ (s.v 80 < s.v 138)) → False := by
  intro u0 u1
  have u2 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u3 : ¬ (barred s.h 205 8) := fun w => u0 (w.2 8 rfl)
  have u4 : ¬ (barred s.h 139 8) := fun w => u0 (w.2 8 rfl)
  have u5 : ¬ (barred s.h 204 9) := fun w => u0 (w.2 8 rfl)
  have u6 : ¬ (barred s.h 142 9) := fun w => u0 (w.2 8 rfl)
  have u7 : ¬ (barred s.h 138 8) := fun w => u0 (w.2 8 rfl)
  have u8 : ¬ (barred s.h 206 9) := fun w => u0 (w.2 8 rfl)
  have u9 : ¬ (barred s.h 138 9) := fun w => u0 (w.2 8 rfl)
  have u10 : s.h 80 := Classical.byContradiction (fun w => deduce96 s w u3 u4 u5 u6 u7 u1 u8 u9)
  have u11 : ¬ (barred s.h 84 11) := fun w => w.1 80 rfl u10
  have u12 : ¬ (s.v 9 < s.v 136) := fun w => deduce92 s w u1
  have u13 : ¬ (bad s.v 11 136) := fun w => u12 (w.1 9 rfl)
  have u14 : ¬ (s.v 9 < s.v 204) := fun w => deduce90 s w
  have u15 : ¬ (bad s.v 9 206) := fun w => u14 (w.2 204 rfl)
  have u16 : ¬ (s.v 9 < s.v 80) := fun w => u12 (lt_trans w u2)
  have u17 : ¬ (bad s.v 9 80) := fun w => u16 (w.1 9 rfl)
  have u18 : ¬ (bad s.v 9 136) := fun w => u12 (w.1 9 rfl)
  have u19 : ¬ (bad s.v 9 82) := fun w => u16 (w.2 80 rfl)
  have u20 : ¬ (bad s.v 9 204) := fun w => u14 (w.1 9 rfl)
  have u21 : ¬ (s.v 80 < s.v 204) := fun w => deduce58 s w u18 u19 u20
  have u22 : ¬ (bad s.v 80 206) := fun w => u21 (w.2 204 rfl)
  have u23 : ¬ (s.h 204) := fun w => deduce77 s w u8 u15 u17 u22 u18
  have u24 : ¬ (barred s.h 64 220) := fun w => u23 (w.2 204 rfl)
  have u25 : ¬ (barred s.h 64 10) := fun w => u0 (w.2 8 rfl)
  have u26 : ¬ (barred s.h 64 8) := fun w => u0 (w.2 8 rfl)
  have u27 : ¬ (barred s.h 68 9) := fun w => u0 (w.2 8 rfl)
  have u28 : ¬ (barred s.h 139 204) := fun w => u23 (w.2 204 rfl)
  have u29 : ¬ (barred s.h 80 12) := fun w => u0 (w.2 8 rfl)
  have u30 : ¬ (barred s.h 141 10) := fun w => u0 (w.2 8 rfl)
  have u31 : ¬ (barred s.h 82 9) := fun w => u0 (w.2 8 rfl)
  have u32 : ¬ (barred s.h 80 10) := fun w => u0 (w.2 8 rfl)
  have u33 : ¬ (barred s.h 80 8) := fun w => u0 (w.2 8 rfl)
  have u34 : ¬ (barred s.h 80 9) := fun w => u0 (w.2 8 rfl)
  have u35 : ¬ (barred s.h 64 12) := fun w => u0 (w.2 8 rfl)
  have u36 : ¬ (barred s.h 64 9) := fun w => u0 (w.2 8 rfl)
  have u37 : ¬ (barred s.h 84 10) := fun w => u0 (w.2 8 rfl)
  have u38 : ¬ (barred s.h 202 9) := fun w => u0 (w.2 8 rfl)
  have u39 : ¬ (barred s.h 85 10) := fun w => u0 (w.2 8 rfl)
  have u40 : ¬ (barred s.h 84 9) := fun w => u0 (w.2 8 rfl)
  have u41 : ¬ (barred s.h 86 9) := fun w => u0 (w.2 8 rfl)
  have u42 : ¬ (barred s.h 8 204) := fun w => u23 (w.2 204 rfl)
  have u43 : ¬ (barred s.h 82 8) := fun w => u0 (w.2 8 rfl)
  have u44 : s.v 136 < s.v 192 := Classical.byContradiction (fun w => deduce114 s w u24 u25 u26 u27 u28 u4 u29 u30 u31 u32 u33 u34 u35 u36 u6 u10 u1 u37 u38 u39 u40 u41 u5 u42 u43)
  have u45 : s.q = 3 := Classical.byContradiction (fun w => deduce30 s u44 w)
  have u46 : ¬ (s.v 128 < s.v 200) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.2 u45).2.2)) w
  have u47 : ¬ (bad s.v 136 200) := fun w => u46 (w.1 128 rfl)
  have u48 : ¬ (barred s.h 84 136) := fun w => w.1 80 rfl u10
  have u49 : ¬ (barred s.h 84 200) := fun w => w.1 80 rfl u10
  have u50 : ¬ (barred s.h 80 136) := fun w => w.1 80 rfl u10
  have u51 : ¬ (barred s.h 80 11) := fun w => w.1 80 rfl u10
  have u52 : ¬ (bad s.v 11 80) := fun w => u16 (w.1 9 rfl)
  have u53 : ¬ (bad s.v 11 204) := fun w => u14 (w.1 9 rfl)
  have u54 : ¬ (barred s.h 80 204) := fun w => w.1 80 rfl u10
  have u55 : ¬ (s.v 10 < s.v 136) := fun w => deduce41 s w u11 u13 u47 u48 u49 u50 u51 u52 u53 u54
  have u56 : ¬ (s.v 10 < s.v 80) := fun w => u55 (lt_trans w u2)
  have u57 : ¬ (bad s.v 14 80) := fun w => u56 (w.1 10 rfl)
  have u58 : ¬ (bad s.v 14 136) := fun w => u55 (w.1 10 rfl)
  have u59 : ¬ (barred s.h 80 205) := fun w => w.1 80 rfl u10
  have u60 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u61 : s.v 80 < s.v 192 := Classical.byContradiction (fun w => w (lt_trans u2 u44))
  have u62 : s.v 8 < s.v 192 := Classical.byContradiction (fun w => w (lt_trans u60 u61))
  have u63 : ¬ (s.q = 0) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.1 w).2.2)) u62
  have u64 : ¬ (s.v 0 < s.v 80) := fun w => deduce2 s w u63
  have u65 : ¬ (s.v 0 < s.v 138) := fun w => not_lt_of_ge (le_trans (not_lt.mp u1) (not_lt.mp u64)) w
  have u66 : ¬ (bad s.v 8 138) := fun w => u65 (w.1 0 rfl)
  have u67 : ¬ (barred s.h 80 138) := fun w => w.1 80 rfl u10
  have u68 : ¬ (barred s.h 84 201) := fun w => w.1 80 rfl u10
  have u69 : ¬ (s.v 80 < s.v 201) := fun w => deduce117 s w u32 u50 u59 u66 u67 u33 u1 u37 u68 u48 u55
  have u70 : ¬ (s.v 136 < s.v 201) := fun w => u69 (lt_trans u2 w)
  have u71 : ¬ (s.v 10 < s.v 201) := fun w => not_lt_of_ge (le_trans (not_lt.mp u70) (not_lt.mp u55)) w
  have u72 : ¬ (bad s.v 14 201) := fun w => u71 (w.1 10 rfl)
  have u73 : ¬ (barred s.h 80 14) := fun w => w.1 80 rfl u10
  have u74 : ¬ (barred s.h 80 201) := fun w => w.1 80 rfl u10
  have u75 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u2
  have u76 : ¬ (bad s.v 136 201) := fun w => u70 (w.1 136 rfl)
  have u77 : ¬ (barred s.h 80 202) := fun w => w.1 80 rfl u10
  have u78 : ¬ (barred s.h 80 141) := fun w => w.1 80 rfl u10
  have u79 : ¬ (s.v 0 < s.v 200) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.2 u45).1)) w
  have u80 : ¬ (barred s.h 80 200) := fun w => w.1 80 rfl u10
  have u81 : ¬ (s.v 11 < s.v 200) := fun w => deduce121 s w u50 u52 u51 u13 u54 u46
  have u82 : ¬ (barred s.h 80 140) := fun w => w.1 80 rfl u10
  have u83 : ¬ (barred s.h 81 138) := fun w => w.1 80 rfl u10
  have u84 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u85 : s.v 138 < s.v 200 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u1)) u84)
  have u86 : ¬ (bad s.v 204 138) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u85
  have u87 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u88 : ¬ (s.v 0 < s.v 136) := fun w => u79 (lt_trans w u87)
  have u89 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u90 : ¬ (s.v 0 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u89) (not_lt.mp u88)) w
  have u91 : ¬ (bad s.v 8 204) := fun w => u90 (w.1 0 rfl)
  have u92 : ¬ (barred s.h 81 204) := fun w => w.1 80 rfl u10
  have u93 : ¬ (barred s.h 81 8) := fun w => w.1 80 rfl u10
  have u94 : ¬ (s.v 81 < s.v 136) := fun w => deduce82 s w u83 u86 u91 u92 u66 u93 u88
  have u95 : ¬ (barred s.h 84 202) := fun w => w.1 80 rfl u10
  have u96 : ¬ (barred s.h 84 137) := fun w => w.1 80 rfl u10
  have u97 : ¬ (barred s.h 84 8) := fun w => w.1 80 rfl u10
  have u98 : ¬ (barred s.h 82 136) := fun w => w.1 80 rfl u10
  have u99 : ¬ (barred s.h 82 200) := fun w => w.1 80 rfl u10
  have u100 : ¬ (barred s.h 82 13) := fun w => w.1 80 rfl u10
  have u101 : ¬ (bad s.v 9 138) := fun w => u12 (w.2 136 rfl)
  have u102 : ¬ (s.v 9 < s.v 202) := fun w => deduce11 s u10 w u17 u15 u34 u101 u86 u20
  have u103 : ¬ (bad s.v 13 202) := fun w => u102 (w.1 9 rfl)
  have u104 : ¬ (barred s.h 80 13) := fun w => w.1 80 rfl u10
  have u105 : ¬ (barred s.h 80 137) := fun w => w.1 80 rfl u10
  have u106 : ¬ (barred s.h 80 206) := fun w => w.1 80 rfl u10
  have u107 : ¬ (barred s.h 82 204) := fun w => w.1 80 rfl u10
  have u108 : ¬ (barred s.h 82 137) := fun w => w.1 80 rfl u10
  have u109 : s.v 80 < s.v 137 := Classical.byContradiction (fun w => deduce124 s w u33 u77 u78 u79 u32 u80 u81 u51 u82 u74 u69 u55 u1 u94 u95 u96 u97 u47 u98 u99 u100 u103 u50 u104 u40 u48 u105 u106 u34 u107 u108 u61 u43)
  have u110 : ¬ (barred s.h 81 136) := fun w => w.1 80 rfl u10
  have u111 : ¬ (barred s.h 81 200) := fun w => w.1 80 rfl u10
  have u112 : ¬ (barred s.h 81 14) := fun w => w.1 80 rfl u10
  have u113 : bad s.v 14 200 := Classical.byContradiction (fun w => deduce122 s u109 w u80 u73 u105 u110 u111 u46 u112 u50 u55 u74 u70 u37 u49 u96 u34 u12 u33 u40 u95 u48 u77 u78 u32 u54 u106)
  have u114 : s.v 14 < s.v 200 := Classical.byContradiction (fun w => w (u113.1 14 rfl))
  have u115 : ¬ (bad s.v 201 14) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u114
  have u116 : ¬ (bad s.v 201 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u84
  have u117 : ¬ (bad s.v 201 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u87
  have u118 : bad s.v 136 14 := Classical.byContradiction (fun w => discard (s.stay 6 0 0 1 rfl 1 (by decide)) u57 u58 u72 u73 u50 u74 w u75 u76 u115 u116 u117)
  have u119 : s.v 14 < s.v 128 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u46) (not_lt.mp w)) u114)
  exact not_lt_of_ge (le_of_lt (u118.1 128 rfl)) u119

theorem deduce126 (s : Obstruction) :
    (s.v 80 < s.v 137) → (¬ (s.v 80 < s.v 138)) → False := by
  intro u0 u1
  have u2 : s.h 8 := Classical.byContradiction (fun w => deduce125 s w u1)
  have u3 : ¬ (bad s.v 80 139) := fun w => u1 (w.2 138 rfl)
  have u4 : ¬ (s.v 80 < s.v 204) := fun w => deduce57 s u2 w
  have u5 : ¬ (s.v 137 < s.v 204) := fun w => u4 (lt_trans u0 w)
  have u6 : ¬ (bad s.v 139 204) := fun w => u5 (w.1 137 rfl)
  have u7 : ¬ (bad s.v 80 204) := fun w => u4 (w.1 80 rfl)
  have u8 : ¬ (bad s.v 139 80) := fun w => not_lt_of_ge (le_of_lt (w.1 137 rfl)) u0
  have u9 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u10 : s.v 8 < s.v 137 := Classical.byContradiction (fun w => w (lt_trans u9 u0))
  have u11 : ¬ (bad s.v 139 8) := fun w => not_lt_of_ge (le_of_lt (w.1 137 rfl)) u10
  have u12 : bad s.v 204 139 := Classical.byContradiction (fun w => deduce54 s u2 w u3 u6 u7 u8 u11)
  have u13 : ¬ (s.v 139 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u12.1 200 rfl)) w
  have u14 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u15 : s.v 138 < s.v 200 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u1)) u14)
  have u16 : ¬ (bad s.v 200 139) := fun w => not_lt_of_ge (le_of_lt (w.2 138 rfl)) u15
  have u17 : ¬ (barred s.h 8 84) := fun w => w.1 8 rfl u2
  have u18 : ¬ (barred s.h 8 139) := fun w => w.1 8 rfl u2
  have u19 : ¬ (bad s.v 84 138) := fun w => u1 (w.1 80 rfl)
  have u20 : ¬ (barred s.h 8 80) := fun w => w.1 8 rfl u2
  have u21 : ¬ (barred s.h 8 138) := fun w => w.1 8 rfl u2
  have u22 : ¬ (bad s.v 80 205) := fun w => u4 (w.2 204 rfl)
  have u23 : ¬ (barred s.h 8 205) := fun w => w.1 8 rfl u2
  have u24 : ¬ (s.v 138 < s.v 204) := fun w => not_lt_of_ge (le_of_lt (u12.2 138 rfl)) w
  have u25 : ¬ (bad s.v 138 205) := fun w => u24 (w.2 204 rfl)
  have u26 : ¬ (s.v 80 < s.v 201) := fun w => deduce19 s w u20 u21 u22 u23 u25 u1
  have u27 : ¬ (barred s.h 8 201) := fun w => w.1 8 rfl u2
  have u28 : ¬ (bad s.v 201 138) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u15
  have u29 : ¬ (s.v 84 < s.v 136) := fun w => deduce27 s w u19 u26 u17 u27 u21 u28
  have u30 : ¬ (barred s.h 12 139) := fun w => w.1 8 rfl u2
  have u31 : ¬ (barred s.h 12 200) := fun w => w.1 8 rfl u2
  have u32 : ¬ (barred s.h 8 204) := fun w => w.1 8 rfl u2
  have u33 : ¬ (barred s.h 12 80) := fun w => w.1 8 rfl u2
  have u34 : bad s.v 80 200 := Classical.byContradiction (fun w => deduce14 s u1 u7 u30 u31 w u8 u18 u32 u11 u33 u20 u6)
  have u35 : s.v 64 < s.v 200 := Classical.byContradiction (fun w => w (u34.1 64 rfl))
  have u36 : ¬ (s.q = 3) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.2 w).2.1)) u35
  have u37 : ¬ (s.v 136 < s.v 192) := fun w => deduce30 s w u36
  have u38 : ¬ (s.v 84 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u37) (not_lt.mp u29)) w
  have u39 : ¬ (bad s.v 84 200) := fun w => u38 (w.2 192 rfl)
  have u40 : ¬ (barred s.h 8 200) := fun w => w.1 8 rfl u2
  have u41 : bad s.v 84 139 := Classical.byContradiction (fun w => deduce21 s u13 u11 u16 u17 u18 u39 w u40)
  have u42 : ¬ (barred s.h 12 82) := fun w => w.1 8 rfl u2
  have u43 : ¬ (barred s.h 12 137) := fun w => w.1 8 rfl u2
  have u44 : s.v 80 < s.v 192 := Classical.byContradiction (fun w => deduce16 s w u30 u31 u18 u32 u33 u20 u0 u42 u43)
  have u45 : s.v 138 < s.v 192 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u1)) u44)
  have u46 : ¬ (s.v 84 < s.v 138) := fun w => u38 (lt_trans w u45)
  exact u46 (u41.2 138 rfl)

theorem deduce127 (s : Obstruction) :
    (s.v 82 < s.v 136) → (¬ (bad s.v 82 204)) → (¬ (barred s.h 8 204)) → (¬ (barred s.h 8 82)) → (¬ (bad s.v 82 137)) → (¬ (barred s.h 8 137)) → (¬ (bad s.v 204 137)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u8 : ¬ (bad s.v 82 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u7
  have u9 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u10 : ¬ (bad s.v 137 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u9
  have u11 : ¬ (bad s.v 137 82) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u0
  have u12 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u13 : ¬ (bad s.v 137 204) := fun w => u12 (w.1 136 rfl)
  have u14 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u15 : ¬ (bad s.v 204 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u14
  have u16 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u17 : s.v 82 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u0 u16))
  have u18 : ¬ (bad s.v 204 82) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u17
  exact discard (s.stay 0 2 1 4 rfl 0 (by decide)) u3 u5 u2 u8 u4 u1 u10 u11 u13 u15 u18 u6

theorem deduce128 (s : Obstruction) :
    (¬ (s.v 81 < s.v 136)) → (¬ (s.v 12 < s.v 136)) → (¬ (s.v 80 < s.v 201)) → (¬ (s.v 80 < s.v 138)) → False := by
  intro u0 u1 u2 u3
  have u4 : s.h 8 := Classical.byContradiction (fun w => deduce125 s w u3)
  have u5 : ¬ (barred s.h 9 80) := fun w => w.1 8 rfl u4
  have u6 : ¬ (barred s.h 9 142) := fun w => w.1 8 rfl u4
  have u7 : ¬ (barred s.h 9 200) := fun w => w.1 8 rfl u4
  have u8 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u9 : ¬ (bad s.v 80 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u8
  have u10 : ¬ (bad s.v 80 142) := fun w => u3 (w.2 138 rfl)
  have u11 : ¬ (barred s.h 12 81) := fun w => w.1 8 rfl u4
  have u12 : ¬ (barred s.h 12 202) := fun w => w.1 8 rfl u4
  have u13 : ¬ (barred s.h 12 136) := fun w => w.1 8 rfl u4
  have u14 : ¬ (s.v 80 < s.v 204) := fun w => deduce57 s u4 w
  have u15 : ¬ (bad s.v 80 206) := fun w => u14 (w.2 204 rfl)
  have u16 : ¬ (barred s.h 9 136) := fun w => w.1 8 rfl u4
  have u17 : ¬ (barred s.h 9 206) := fun w => w.1 8 rfl u4
  have u18 : ¬ (barred s.h 8 80) := fun w => w.1 8 rfl u4
  have u19 : ¬ (barred s.h 8 206) := fun w => w.1 8 rfl u4
  have u20 : ¬ (barred s.h 8 137) := fun w => w.1 8 rfl u4
  have u21 : ¬ (s.v 80 < s.v 137) := fun w => deduce126 s w u3
  have u22 : ¬ (s.v 80 < s.v 202) := fun w => deduce29 s w u0 u11 u12 u13 u15 u16 u17 u5 u18 u19 u20 u21
  have u23 : ¬ (barred s.h 10 81) := fun w => w.1 8 rfl u4
  have u24 : ¬ (barred s.h 10 140) := fun w => w.1 8 rfl u4
  have u25 : ¬ (bad s.v 82 204) := fun w => u14 (w.1 80 rfl)
  have u26 : ¬ (barred s.h 8 204) := fun w => w.1 8 rfl u4
  have u27 : ¬ (barred s.h 8 82) := fun w => w.1 8 rfl u4
  have u28 : ¬ (bad s.v 82 137) := fun w => u21 (w.1 80 rfl)
  have u29 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u30 : s.v 137 < s.v 200 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u21)) u29)
  have u31 : ¬ (bad s.v 204 137) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u30
  have u32 : ¬ (s.v 82 < s.v 136) := fun w => deduce127 s w u25 u26 u27 u28 u20 u31
  have u33 : ¬ (s.v 9 < s.v 136) := fun w => deduce92 s w u3
  have u34 : ¬ (barred s.h 10 204) := fun w => w.1 8 rfl u4
  have u35 : ¬ (barred s.h 10 137) := fun w => w.1 8 rfl u4
  have u36 : ¬ (bad s.v 80 204) := fun w => u14 (w.1 80 rfl)
  have u37 : ¬ (barred s.h 10 80) := fun w => w.1 8 rfl u4
  have u38 : ¬ (bad s.v 80 137) := fun w => u21 (w.1 80 rfl)
  have u39 : ¬ (s.v 10 < s.v 136) := fun w => deduce25 s w u31 u34 u35 u36 u37 u38
  have u40 : ¬ (bad s.v 84 138) := fun w => u3 (w.1 80 rfl)
  have u41 : ¬ (barred s.h 8 84) := fun w => w.1 8 rfl u4
  have u42 : ¬ (barred s.h 8 201) := fun w => w.1 8 rfl u4
  have u43 : ¬ (barred s.h 8 138) := fun w => w.1 8 rfl u4
  have u44 : s.v 138 < s.v 200 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u3)) u29)
  have u45 : ¬ (bad s.v 201 138) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u44
  have u46 : ¬ (s.v 84 < s.v 136) := fun w => deduce27 s w u40 u2 u41 u42 u43 u45
  have u47 : ¬ (barred s.h 10 200) := fun w => w.1 8 rfl u4
  have u48 : ¬ (barred s.h 8 81) := fun w => w.1 8 rfl u4
  have u49 : ¬ (barred s.h 8 142) := fun w => w.1 8 rfl u4
  have u50 : ¬ (barred s.h 8 200) := fun w => w.1 8 rfl u4
  have u51 : s.v 136 < s.v 192 := Classical.byContradiction (fun w => deduce28 s u22 u1 u23 u24 u3 u32 u33 u14 u39 u0 u21 u46 u2 u47 u48 u49 u18 u42 u50 w)
  have u52 : s.q = 3 := Classical.byContradiction (fun w => deduce30 s u51 w)
  have u53 : ¬ (s.v 64 < s.v 200) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.2 u52).2.1)) w
  have u54 : ¬ (bad s.v 80 200) := fun w => u53 (w.1 64 rfl)
  have u55 : s.v 80 < s.v 140 := Classical.byContradiction (fun w => s.complete u33 u39 u1 u0 u32 u46 u21 u3 w u2 u22 u14)
  have u56 : ¬ (bad s.v 142 80) := fun w => not_lt_of_ge (le_of_lt (w.1 140 rfl)) u55
  have u57 : ¬ (bad s.v 80 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u8
  have u58 : ¬ (bad s.v 80 201) := fun w => u2 (w.1 80 rfl)
  have u59 : s.v 8 < s.v 140 := Classical.byContradiction (fun w => w (lt_trans u8 u55))
  have u60 : ¬ (bad s.v 142 8) := fun w => not_lt_of_ge (le_of_lt (w.1 140 rfl)) u59
  have u61 : ¬ (s.v 140 < s.v 201) := fun w => u2 (lt_trans u55 w)
  have u62 : ¬ (bad s.v 142 201) := fun w => u61 (w.1 140 rfl)
  have u63 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u64 : ¬ (bad s.v 201 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u63
  have u65 : ¬ (bad s.v 201 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u29
  have u66 : bad s.v 201 142 := Classical.byContradiction (fun w => discard (s.stay 0 0 6 1 rfl 0 (by decide)) u18 u49 u42 u57 u10 u58 u60 u56 u62 u64 u65 w)
  have u67 : ¬ (s.v 142 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u66.1 200 rfl)) w
  have u68 : ¬ (bad s.v 142 200) := fun w => u67 (w.1 142 rfl)
  have u69 : ¬ (bad s.v 200 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u63
  have u70 : ¬ (bad s.v 200 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u29
  have u71 : ¬ (bad s.v 200 142) := fun w => not_lt_of_ge (le_of_lt (w.2 138 rfl)) u44
  have u72 : bad s.v 142 9 := Classical.byContradiction (fun w => discard (s.stay 1 0 6 0 rfl 0 (by decide)) u5 u6 u7 u9 u10 u54 w u56 u68 u69 u70 u71)
  have u73 : s.v 8 < s.v 142 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u67) (not_lt.mp w)) u63)
  exact not_lt_of_ge (le_of_lt (u72.2 8 rfl)) u73

theorem deduce129 (s : Obstruction) :
    (bad s.v 136 200) → False := by
  intro u0
  have u1 : s.v 136 < s.v 192 := Classical.byContradiction (fun w => w (u0.2 192 rfl))
  have u2 : s.v 128 < s.v 200 := Classical.byContradiction (fun w => w (u0.1 128 rfl))
  have u3 : ¬ (s.q = 3) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.2 w).2.2)) u2
  exact deduce30 s u1 u3

theorem deduce130 (s : Obstruction) :
    (s.h 8) → (¬ (bad s.v 83 136)) → (s.v 81 < s.v 136) → (¬ (bad s.v 83 8)) → (¬ (bad s.v 83 204)) → False := by
  intro u0 u1 u2 u3 u4
  have u5 : ¬ (barred s.h 12 83) := fun w => w.1 8 rfl u0
  have u6 : ¬ (barred s.h 12 200) := fun w => w.1 8 rfl u0
  have u7 : ¬ (barred s.h 12 136) := fun w => w.1 8 rfl u0
  have u8 : ¬ (barred s.h 8 83) := fun w => w.1 8 rfl u0
  have u9 : ¬ (barred s.h 8 204) := fun w => w.1 8 rfl u0
  have u10 : ¬ (barred s.h 8 136) := fun w => w.1 8 rfl u0
  have u11 : bad s.v 136 200 := Classical.byContradiction (fun w => deduce24 s u2 w u5 u6 u1 u7 u8 u3 u9 u4 u10)
  exact deduce129 s u11

theorem deduce131 (s : Obstruction) :
    (¬ (s.v 82 < s.v 136)) → (s.v 81 < s.v 136) → (¬ (s.q = 3)) → False := by
  intro u0 u1 u2
  have u3 : ¬ (bad s.v 83 136) := fun w => u0 (w.1 82 rfl)
  have u4 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u5 : s.v 8 < s.v 82 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp w)) u4)
  have u6 : ¬ (bad s.v 83 8) := fun w => not_lt_of_ge (le_of_lt (w.1 82 rfl)) u5
  have u7 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u8 : ¬ (s.v 82 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u7) (not_lt.mp u0)) w
  have u9 : ¬ (bad s.v 83 204) := fun w => u8 (w.1 82 rfl)
  have u10 : ¬ (s.h 8) := fun w => deduce130 s w u3 u1 u6 u9
  have u11 : s.v 80 < s.v 138 := Classical.byContradiction (fun w => deduce125 s u10 w)
  have u12 : ¬ (s.v 136 < s.v 192) := fun w => deduce30 s w u2
  have u13 : ¬ (s.v 82 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u12) (not_lt.mp u0)) w
  have u14 : ¬ (bad s.v 82 200) := fun w => u13 (w.2 192 rfl)
  have u15 : ¬ (s.p = 1) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 w).2.1)) u11
  have u16 : s.p = 2 := Classical.byContradiction (fun w => w (Or.resolve_left s.down.1 u15))
  have u17 : ¬ (s.v 9 < s.v 136) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.2 u16).1)) w
  have u18 : ¬ (s.v 9 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u12) (not_lt.mp u17)) w
  have u19 : ¬ (bad s.v 9 200) := fun w => u18 (w.2 192 rfl)
  have u20 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u21 : ¬ (s.v 9 < s.v 80) := fun w => u17 (lt_trans w u20)
  have u22 : ¬ (bad s.v 9 82) := fun w => u21 (w.2 80 rfl)
  have u23 : ¬ (bad s.v 9 140) := fun w => u17 (w.2 136 rfl)
  have u24 : ¬ (bad s.v 82 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u5
  have u25 : ¬ (bad s.v 82 140) := fun w => u0 (w.2 136 rfl)
  have u26 : ¬ (s.h 136) := fun w => deduce31 s w u14 u19 u22 u23 u24 u25
  have u27 : ¬ (barred s.h 206 136) := fun w => u26 (w.2 136 rfl)
  have u28 : ¬ (bad s.v 9 84) := fun w => u21 (w.2 80 rfl)
  have u29 : ¬ (bad s.v 9 138) := fun w => u17 (w.2 136 rfl)
  have u30 : ¬ (bad s.v 9 136) := fun w => u17 (w.1 9 rfl)
  have u31 : ¬ (s.v 9 < s.v 204) := fun w => deduce90 s w
  have u32 : ¬ (bad s.v 9 204) := fun w => u31 (w.1 9 rfl)
  have u33 : ¬ (s.v 80 < s.v 204) := fun w => deduce58 s w u30 u22 u32
  have u34 : ¬ (bad s.v 80 206) := fun w => u33 (w.2 204 rfl)
  have u35 : ¬ (bad s.v 9 206) := fun w => u31 (w.2 204 rfl)
  have u36 : ¬ (bad s.v 9 80) := fun w => u21 (w.1 9 rfl)
  have u37 : s.v 80 < s.v 192 := Classical.byContradiction (fun w => deduce74 s u11 u27 u28 u29 u10 u34 u35 u36 u19 u30 w)
  have u38 : s.q = 2 := Classical.byContradiction (fun w => deduce102 s u37 w u2)
  have u39 : ¬ (s.v 0 < s.v 136) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.1 u38).1)) w
  have u40 : ¬ (s.v 0 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u12) (not_lt.mp u39)) w
  have u41 : ¬ (bad s.v 11 136) := fun w => u17 (w.1 9 rfl)
  have u42 : ¬ (bad s.v 11 80) := fun w => u21 (w.1 9 rfl)
  have u43 : ¬ (bad s.v 11 204) := fun w => u31 (w.1 9 rfl)
  have u44 : ¬ (bad s.v 13 136) := fun w => u17 (w.1 9 rfl)
  have u45 : ¬ (bad s.v 13 80) := fun w => u21 (w.1 9 rfl)
  have u46 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u47 : s.v 8 < s.v 138 := Classical.byContradiction (fun w => w (lt_trans u46 u11))
  have u48 : ¬ (bad s.v 138 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u47
  have u49 : ¬ (bad s.v 138 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u11
  have u50 : bad s.v 138 200 := Classical.byContradiction (fun w => deduce32 s u10 u34 u48 u49 u28 u29 w u27 u35 u36 u19 u30)
  have u51 : s.v 138 < s.v 200 := Classical.byContradiction (fun w => w (u50.1 138 rfl))
  have u52 : ¬ (bad s.v 200 139) := fun w => not_lt_of_ge (le_of_lt (w.2 138 rfl)) u51
  have u53 : ¬ (s.v 0 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u7) (not_lt.mp u39)) w
  have u54 : ¬ (bad s.v 8 204) := fun w => u53 (w.1 0 rfl)
  have u55 : s.v 8 < s.v 192 := Classical.byContradiction (fun w => w (lt_trans u46 u37))
  have u56 : ¬ (s.q = 0) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.1 w).2.2)) u55
  have u57 : ¬ (s.v 0 < s.v 80) := fun w => deduce2 s w u56
  have u58 : ¬ (bad s.v 204 138) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u51
  exact deduce46 s u10 u40 u35 u30 u28 u36 u12 u41 u42 u43 u44 u45 u52 u54 u57 u29 u58 u32 u27 u11 u22

theorem deduce132 (s : Obstruction) :
    (s.v 82 < s.v 136) → (¬ (bad s.v 82 137)) → (¬ (bad s.v 204 137)) → False := by
  intro u0 u1 u2
  have u3 : ¬ (s.p = 2) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.2 w).2.1)) u0
  have u4 : s.p = 1 := Classical.byContradiction (fun w => u3 (Or.resolve_left s.down.1 w))
  have u5 : ¬ (s.v 80 < s.v 204) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 u4).2.2)) w
  have u6 : ¬ (bad s.v 82 204) := fun w => u5 (w.1 80 rfl)
  have u7 : ¬ (s.v 80 < s.v 138) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 u4).2.1)) w
  have u8 : s.h 8 := Classical.byContradiction (fun w => deduce125 s w u7)
  have u9 : ¬ (barred s.h 8 204) := fun w => w.1 8 rfl u8
  have u10 : ¬ (barred s.h 8 82) := fun w => w.1 8 rfl u8
  have u11 : ¬ (barred s.h 8 137) := fun w => w.1 8 rfl u8
  exact deduce127 s u0 u6 u9 u10 u1 u11 u2

theorem deduce133 (s : Obstruction) :
    (¬ (s.v 80 < s.v 138)) → (¬ (s.v 81 < s.v 136)) → False := by
  intro u0 u1
  have u2 : s.h 8 := Classical.byContradiction (fun w => deduce125 s w u0)
  have u3 : ¬ (barred s.h 10 80) := fun w => w.1 8 rfl u2
  have u4 : ¬ (barred s.h 10 136) := fun w => w.1 8 rfl u2
  have u5 : ¬ (barred s.h 10 205) := fun w => w.1 8 rfl u2
  have u6 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u7 : ¬ (bad s.v 80 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u6
  have u8 : ¬ (bad s.v 80 136) := fun w => deduce12 s w
  have u9 : ¬ (s.v 80 < s.v 204) := fun w => deduce57 s u2 w
  have u10 : ¬ (bad s.v 80 205) := fun w => u9 (w.2 204 rfl)
  have u11 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u12 : ¬ (bad s.v 136 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u11
  have u13 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u14 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u13
  have u15 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u16 : ¬ (bad s.v 136 205) := fun w => u15 (w.2 204 rfl)
  have u17 : ¬ (barred s.h 12 81) := fun w => w.1 8 rfl u2
  have u18 : ¬ (barred s.h 12 202) := fun w => w.1 8 rfl u2
  have u19 : ¬ (barred s.h 12 136) := fun w => w.1 8 rfl u2
  have u20 : ¬ (bad s.v 80 206) := fun w => u9 (w.2 204 rfl)
  have u21 : ¬ (barred s.h 9 136) := fun w => w.1 8 rfl u2
  have u22 : ¬ (barred s.h 9 206) := fun w => w.1 8 rfl u2
  have u23 : ¬ (barred s.h 9 80) := fun w => w.1 8 rfl u2
  have u24 : ¬ (barred s.h 8 80) := fun w => w.1 8 rfl u2
  have u25 : ¬ (barred s.h 8 206) := fun w => w.1 8 rfl u2
  have u26 : ¬ (barred s.h 8 137) := fun w => w.1 8 rfl u2
  have u27 : ¬ (s.v 80 < s.v 137) := fun w => deduce126 s w u0
  have u28 : ¬ (s.v 80 < s.v 202) := fun w => deduce29 s w u1 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27
  have u29 : ¬ (s.v 136 < s.v 202) := fun w => u28 (lt_trans u13 w)
  have u30 : ¬ (bad s.v 137 202) := fun w => u29 (w.1 136 rfl)
  have u31 : ¬ (barred s.h 12 137) := fun w => w.1 8 rfl u2
  have u32 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u33 : s.v 137 < s.v 200 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u27)) u32)
  have u34 : ¬ (bad s.v 202 137) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u33
  have u35 : ¬ (barred s.h 12 80) := fun w => w.1 8 rfl u2
  have u36 : ¬ (bad s.v 80 137) := fun w => u27 (w.1 80 rfl)
  have u37 : ¬ (bad s.v 80 202) := fun w => u28 (w.1 80 rfl)
  have u38 : ¬ (s.v 12 < s.v 136) := fun w => deduce26 s w u30 u18 u31 u34 u35 u36 u37
  have u39 : s.v 80 < s.v 201 := Classical.byContradiction (fun w => deduce128 s u1 u38 w u0)
  have u40 : ¬ (barred s.h 8 138) := fun w => w.1 8 rfl u2
  have u41 : ¬ (barred s.h 8 205) := fun w => w.1 8 rfl u2
  have u42 : bad s.v 138 205 := Classical.byContradiction (fun w => deduce19 s u39 u24 u40 u10 u41 w u0)
  have u43 : s.v 136 < s.v 205 := Classical.byContradiction (fun w => w (u42.1 136 rfl))
  have u44 : s.v 8 < s.v 205 := Classical.byContradiction (fun w => w (lt_trans u11 u43))
  have u45 : ¬ (bad s.v 205 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u44
  have u46 : ¬ (bad s.v 205 80) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u39
  have u47 : ¬ (bad s.v 205 136) := fun w => not_lt_of_ge (le_of_lt (w.1 205 rfl)) u43
  exact discard (s.stay 2 0 0 5 rfl 0 (by decide)) u3 u4 u5 u7 u8 u10 u12 u14 u16 u45 u46 u47

theorem deduce134 (s : Obstruction) :
    (¬ (s.v 81 < s.v 136)) → (¬ (s.q = 3)) → False := by
  intro u0 u1
  have u2 : s.v 80 < s.v 138 := Classical.byContradiction (fun w => deduce133 s w u0)
  have u3 : ¬ (s.v 9 < s.v 204) := fun w => deduce90 s w
  have u4 : ¬ (bad s.v 9 206) := fun w => u3 (w.2 204 rfl)
  have u5 : ¬ (s.p = 1) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 w).2.1)) u2
  have u6 : s.p = 2 := Classical.byContradiction (fun w => w (Or.resolve_left s.down.1 u5))
  have u7 : ¬ (s.v 9 < s.v 136) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.2 u6).1)) w
  have u8 : ¬ (bad s.v 9 136) := fun w => u7 (w.1 9 rfl)
  have u9 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u10 : ¬ (s.v 9 < s.v 80) := fun w => u7 (lt_trans w u9)
  have u11 : ¬ (bad s.v 9 84) := fun w => u10 (w.2 80 rfl)
  have u12 : ¬ (bad s.v 9 80) := fun w => u10 (w.1 9 rfl)
  have u13 : ¬ (bad s.v 11 136) := fun w => u7 (w.1 9 rfl)
  have u14 : ¬ (bad s.v 11 80) := fun w => u10 (w.1 9 rfl)
  have u15 : ¬ (bad s.v 11 204) := fun w => u3 (w.1 9 rfl)
  have u16 : ¬ (bad s.v 13 136) := fun w => u7 (w.1 9 rfl)
  have u17 : ¬ (bad s.v 13 80) := fun w => u10 (w.1 9 rfl)
  have u18 : ¬ (bad s.v 9 138) := fun w => u7 (w.2 136 rfl)
  have u19 : ¬ (bad s.v 9 204) := fun w => u3 (w.1 9 rfl)
  have u20 : ¬ (bad s.v 9 82) := fun w => u10 (w.2 80 rfl)
  have u21 : ¬ (s.v 136 < s.v 192) := fun w => deduce30 s w u1
  have u22 : ¬ (s.v 9 < s.v 192) := fun w => not_lt_of_ge (le_trans (not_lt.mp u21) (not_lt.mp u7)) w
  have u23 : ¬ (bad s.v 9 200) := fun w => u22 (w.2 192 rfl)
  have u24 : ¬ (bad s.v 9 140) := fun w => u7 (w.2 136 rfl)
  exact deduce53 s u2 u0 u1 u4 u8 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u23 u24

theorem deduce135 (s : Obstruction) :
    (s.v 82 < s.v 136) → False := by
  intro u0
  have u1 : ¬ (s.p = 2) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.2 w).2.1)) u0
  have u2 : s.p = 1 := Classical.byContradiction (fun w => u1 (Or.resolve_left s.down.1 w))
  have u3 : ¬ (s.v 80 < s.v 204) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 u2).2.2)) w
  have u4 : ¬ (bad s.v 82 204) := fun w => u3 (w.1 80 rfl)
  have u5 : ¬ (s.v 80 < s.v 138) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 u2).2.1)) w
  have u6 : s.h 8 := Classical.byContradiction (fun w => deduce125 s w u5)
  have u7 : ¬ (barred s.h 8 204) := fun w => w.1 8 rfl u6
  have u8 : ¬ (barred s.h 8 82) := fun w => w.1 8 rfl u6
  have u9 : ¬ (s.v 80 < s.v 137) := fun w => deduce126 s w u5
  have u10 : ¬ (bad s.v 82 137) := fun w => u9 (w.1 80 rfl)
  have u11 : ¬ (barred s.h 8 137) := fun w => w.1 8 rfl u6
  have u12 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u13 : s.v 137 < s.v 200 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u9)) u12)
  have u14 : ¬ (bad s.v 204 137) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u13
  exact deduce127 s u0 u4 u7 u8 u10 u11 u14

theorem deduce136 (s : Obstruction) :
    (¬ (s.v 80 < s.v 138)) → False := by
  intro u0
  have u1 : s.v 81 < s.v 136 := Classical.byContradiction (fun w => deduce133 s u0 w)
  have u2 : ¬ (bad s.v 136 200) := fun w => deduce129 s w
  have u3 : s.h 8 := Classical.byContradiction (fun w => deduce125 s w u0)
  have u4 : ¬ (barred s.h 12 83) := fun w => w.1 8 rfl u3
  have u5 : ¬ (barred s.h 12 200) := fun w => w.1 8 rfl u3
  have u6 : ¬ (s.v 82 < s.v 136) := fun w => deduce135 s w
  have u7 : ¬ (bad s.v 83 136) := fun w => u6 (w.1 82 rfl)
  have u8 : ¬ (barred s.h 12 136) := fun w => w.1 8 rfl u3
  have u9 : ¬ (barred s.h 8 83) := fun w => w.1 8 rfl u3
  have u10 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u11 : s.v 8 < s.v 82 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u6) (not_lt.mp w)) u10)
  have u12 : ¬ (bad s.v 83 8) := fun w => not_lt_of_ge (le_of_lt (w.1 82 rfl)) u11
  have u13 : ¬ (barred s.h 8 204) := fun w => w.1 8 rfl u3
  have u14 : ¬ (barred s.h 8 136) := fun w => w.1 8 rfl u3
  have u15 : bad s.v 83 204 := Classical.byContradiction (fun w => deduce24 s u1 u2 u4 u5 u7 u8 u9 u12 u13 w u14)
  have u16 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u17 : ¬ (s.v 82 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u16) (not_lt.mp u6)) w
  exact u17 (u15.1 82 rfl)

theorem deduce137 (s : Obstruction) :
    (¬ (s.v 80 < s.v 137)) → (s.h 8) → False := by
  intro u0 u1
  have u2 : ¬ (barred s.h 8 85) := fun w => w.1 8 rfl u1
  have u3 : ¬ (barred s.h 8 138) := fun w => w.1 8 rfl u1
  have u4 : ¬ (barred s.h 8 200) := fun w => w.1 8 rfl u1
  have u5 : ¬ (bad s.v 136 200) := fun w => deduce129 s w
  have u6 : ¬ (barred s.h 12 83) := fun w => w.1 8 rfl u1
  have u7 : ¬ (barred s.h 12 200) := fun w => w.1 8 rfl u1
  have u8 : ¬ (bad s.v 82 137) := fun w => u0 (w.1 80 rfl)
  have u9 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u10 : s.v 137 < s.v 200 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u0)) u9)
  have u11 : ¬ (bad s.v 204 137) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u10
  have u12 : ¬ (s.v 82 < s.v 136) := fun w => deduce132 s w u8 u11
  have u13 : ¬ (bad s.v 83 136) := fun w => u12 (w.1 82 rfl)
  have u14 : ¬ (barred s.h 12 136) := fun w => w.1 8 rfl u1
  have u15 : ¬ (barred s.h 8 83) := fun w => w.1 8 rfl u1
  have u16 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u17 : s.v 8 < s.v 82 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u12) (not_lt.mp w)) u16)
  have u18 : ¬ (bad s.v 83 8) := fun w => not_lt_of_ge (le_of_lt (w.1 82 rfl)) u17
  have u19 : ¬ (barred s.h 8 204) := fun w => w.1 8 rfl u1
  have u20 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u21 : ¬ (s.v 82 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u20) (not_lt.mp u12)) w
  have u22 : ¬ (bad s.v 83 204) := fun w => u21 (w.1 82 rfl)
  have u23 : ¬ (barred s.h 8 136) := fun w => w.1 8 rfl u1
  have u24 : ¬ (s.v 81 < s.v 136) := fun w => deduce24 s w u5 u6 u7 u13 u14 u15 u18 u19 u22 u23
  have u25 : s.v 8 < s.v 81 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u24) (not_lt.mp w)) u16)
  have u26 : ¬ (bad s.v 85 8) := fun w => not_lt_of_ge (le_of_lt (w.1 81 rfl)) u25
  have u27 : ¬ (bad s.v 80 139) := fun w => u0 (w.2 137 rfl)
  have u28 : s.v 80 < s.v 138 := Classical.byContradiction (fun w => deduce136 s w)
  have u29 : ¬ (s.v 80 < s.v 204) := fun w => deduce57 s u1 w
  have u30 : ¬ (s.v 138 < s.v 204) := fun w => u29 (lt_trans u28 w)
  have u31 : ¬ (bad s.v 139 204) := fun w => u30 (w.1 138 rfl)
  have u32 : ¬ (bad s.v 80 204) := fun w => u29 (w.1 80 rfl)
  have u33 : ¬ (bad s.v 139 80) := fun w => not_lt_of_ge (le_of_lt (w.1 138 rfl)) u28
  have u34 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u35 : s.v 8 < s.v 138 := Classical.byContradiction (fun w => w (lt_trans u34 u28))
  have u36 : ¬ (bad s.v 139 8) := fun w => not_lt_of_ge (le_of_lt (w.1 138 rfl)) u35
  have u37 : bad s.v 204 139 := Classical.byContradiction (fun w => deduce54 s u1 w u27 u31 u32 u33 u36)
  have u38 : ¬ (s.v 139 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u37.1 200 rfl)) w
  have u39 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u40 : s.v 8 < s.v 139 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u38) (not_lt.mp w)) u39)
  have u41 : ¬ (bad s.v 139 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u40
  have u42 : ¬ (bad s.v 139 200) := fun w => u38 (w.1 139 rfl)
  have u43 : s.q = 3 := Classical.byContradiction (fun w => deduce134 s u24 w)
  have u44 : ¬ (s.v 64 < s.v 200) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.2 u43).2.1)) w
  have u45 : ¬ (bad s.v 80 200) := fun w => u44 (w.1 64 rfl)
  have u46 : bad s.v 200 139 := Classical.byContradiction (fun w => deduce89 s u1 w u41 u42 u27 u33 u45)
  have u47 : ¬ (s.v 138 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u46.2 138 rfl)) w
  have u48 : ¬ (bad s.v 138 200) := fun w => u47 (w.1 138 rfl)
  have u49 : ¬ (bad s.v 138 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u35
  have u50 : ¬ (bad s.v 138 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u28
  have u51 : ¬ (bad s.v 81 138) := fun w => u24 (w.2 136 rfl)
  have u52 : ¬ (bad s.v 81 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u25
  have u53 : bad s.v 81 200 := Classical.byContradiction (fun w => deduce33 s u1 u48 u49 u50 w u51 u52)
  have u54 : s.v 81 < s.v 200 := Classical.byContradiction (fun w => w (u53.1 81 rfl))
  have u55 : ¬ (bad s.v 200 85) := fun w => not_lt_of_ge (le_of_lt (w.2 81 rfl)) u54
  have u56 : ¬ (barred s.h 10 200) := fun w => w.1 8 rfl u1
  have u57 : ¬ (barred s.h 10 85) := fun w => w.1 8 rfl u1
  have u58 : ¬ (barred s.h 10 136) := fun w => w.1 8 rfl u1
  have u59 : ¬ (barred s.h 8 202) := fun w => w.1 8 rfl u1
  have u60 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u61 : ¬ (barred s.h 12 81) := fun w => w.1 8 rfl u1
  have u62 : ¬ (barred s.h 12 202) := fun w => w.1 8 rfl u1
  have u63 : ¬ (bad s.v 80 206) := fun w => u29 (w.2 204 rfl)
  have u64 : ¬ (barred s.h 9 136) := fun w => w.1 8 rfl u1
  have u65 : ¬ (barred s.h 9 206) := fun w => w.1 8 rfl u1
  have u66 : ¬ (barred s.h 9 80) := fun w => w.1 8 rfl u1
  have u67 : ¬ (barred s.h 8 80) := fun w => w.1 8 rfl u1
  have u68 : ¬ (barred s.h 8 206) := fun w => w.1 8 rfl u1
  have u69 : ¬ (barred s.h 8 137) := fun w => w.1 8 rfl u1
  have u70 : ¬ (s.v 80 < s.v 202) := fun w => deduce29 s w u24 u61 u62 u14 u63 u64 u65 u66 u67 u68 u69 u0
  have u71 : ¬ (s.v 136 < s.v 202) := fun w => u70 (lt_trans u60 w)
  have u72 : bad s.v 136 85 := Classical.byContradiction (fun w => deduce49 s w u55 u56 u57 u5 u58 u2 u24 u59 u71 u23)
  have u73 : ¬ (s.v 85 < s.v 136) := fun w => not_lt_of_ge (le_of_lt (u72.1 136 rfl)) w
  have u74 : ¬ (bad s.v 85 138) := fun w => u73 (w.2 136 rfl)
  have u75 : ¬ (s.v 85 < s.v 128) := fun w => not_lt_of_ge (le_of_lt (u72.1 128 rfl)) w
  have u76 : ¬ (s.v 128 < s.v 200) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.2 u43).2.2)) w
  have u77 : ¬ (s.v 85 < s.v 200) := fun w => not_lt_of_ge (le_trans (not_lt.mp u76) (not_lt.mp u75)) w
  have u78 : ¬ (bad s.v 85 200) := fun w => u77 (w.1 85 rfl)
  have u79 : ¬ (bad s.v 138 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u16
  have u80 : s.v 81 < s.v 138 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u47) (not_lt.mp w)) u54)
  have u81 : ¬ (bad s.v 138 85) := fun w => not_lt_of_ge (le_of_lt (w.2 81 rfl)) u80
  have u82 : ¬ (bad s.v 200 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u39
  have u83 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u84 : ¬ (bad s.v 200 138) := fun w => not_lt_of_ge (le_of_lt (w.2 136 rfl)) u83
  exact discard (s.stay 0 5 2 0 rfl 0 (by decide)) u2 u3 u4 u26 u74 u78 u79 u81 u48 u82 u55 u84

theorem deduce138 (s : Obstruction) :
    (¬ (bad s.v 138 200)) → (¬ (s.v 136 < s.v 202)) → (s.h 8) → False := by
  intro u0 u1 u2
  have u3 : ¬ (barred s.h 8 85) := fun w => w.1 8 rfl u2
  have u4 : ¬ (barred s.h 8 138) := fun w => w.1 8 rfl u2
  have u5 : ¬ (barred s.h 8 200) := fun w => w.1 8 rfl u2
  have u6 : ¬ (bad s.v 136 200) := fun w => deduce129 s w
  have u7 : ¬ (barred s.h 12 83) := fun w => w.1 8 rfl u2
  have u8 : ¬ (barred s.h 12 200) := fun w => w.1 8 rfl u2
  have u9 : ¬ (s.v 82 < s.v 136) := fun w => deduce135 s w
  have u10 : ¬ (bad s.v 83 136) := fun w => u9 (w.1 82 rfl)
  have u11 : ¬ (barred s.h 12 136) := fun w => w.1 8 rfl u2
  have u12 : ¬ (barred s.h 8 83) := fun w => w.1 8 rfl u2
  have u13 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u14 : s.v 8 < s.v 82 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u9) (not_lt.mp w)) u13)
  have u15 : ¬ (bad s.v 83 8) := fun w => not_lt_of_ge (le_of_lt (w.1 82 rfl)) u14
  have u16 : ¬ (barred s.h 8 204) := fun w => w.1 8 rfl u2
  have u17 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u18 : ¬ (s.v 82 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u17) (not_lt.mp u9)) w
  have u19 : ¬ (bad s.v 83 204) := fun w => u18 (w.1 82 rfl)
  have u20 : ¬ (barred s.h 8 136) := fun w => w.1 8 rfl u2
  have u21 : ¬ (s.v 81 < s.v 136) := fun w => deduce24 s w u6 u7 u8 u10 u11 u12 u15 u16 u19 u20
  have u22 : s.v 8 < s.v 81 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u21) (not_lt.mp w)) u13)
  have u23 : ¬ (bad s.v 85 8) := fun w => not_lt_of_ge (le_of_lt (w.1 81 rfl)) u22
  have u24 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u25 : s.v 80 < s.v 138 := Classical.byContradiction (fun w => deduce136 s w)
  have u26 : s.v 8 < s.v 138 := Classical.byContradiction (fun w => w (lt_trans u24 u25))
  have u27 : ¬ (bad s.v 138 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u26
  have u28 : ¬ (bad s.v 138 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u25
  have u29 : ¬ (bad s.v 81 138) := fun w => u21 (w.2 136 rfl)
  have u30 : ¬ (bad s.v 81 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u22
  have u31 : bad s.v 81 200 := Classical.byContradiction (fun w => deduce33 s u2 u0 u27 u28 w u29 u30)
  have u32 : s.v 81 < s.v 200 := Classical.byContradiction (fun w => w (u31.1 81 rfl))
  have u33 : ¬ (bad s.v 200 85) := fun w => not_lt_of_ge (le_of_lt (w.2 81 rfl)) u32
  have u34 : ¬ (barred s.h 10 200) := fun w => w.1 8 rfl u2
  have u35 : ¬ (barred s.h 10 85) := fun w => w.1 8 rfl u2
  have u36 : ¬ (barred s.h 10 136) := fun w => w.1 8 rfl u2
  have u37 : ¬ (barred s.h 8 202) := fun w => w.1 8 rfl u2
  have u38 : bad s.v 136 85 := Classical.byContradiction (fun w => deduce49 s w u33 u34 u35 u6 u36 u3 u21 u37 u1 u20)
  have u39 : ¬ (s.v 85 < s.v 136) := fun w => not_lt_of_ge (le_of_lt (u38.1 136 rfl)) w
  have u40 : ¬ (bad s.v 85 138) := fun w => u39 (w.2 136 rfl)
  have u41 : ¬ (s.v 85 < s.v 128) := fun w => not_lt_of_ge (le_of_lt (u38.1 128 rfl)) w
  have u42 : s.q = 3 := Classical.byContradiction (fun w => deduce134 s u21 w)
  have u43 : ¬ (s.v 128 < s.v 200) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.2 u42).2.2)) w
  have u44 : ¬ (s.v 85 < s.v 200) := fun w => not_lt_of_ge (le_trans (not_lt.mp u43) (not_lt.mp u41)) w
  have u45 : ¬ (bad s.v 85 200) := fun w => u44 (w.1 85 rfl)
  have u46 : ¬ (bad s.v 138 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u13
  have u47 : ¬ (barred s.h 8 81) := fun w => w.1 8 rfl u2
  have u48 : ¬ (bad s.v 81 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u24
  have u49 : ¬ (s.v 80 < s.v 204) := fun w => deduce57 s u2 w
  have u50 : ¬ (bad s.v 81 204) := fun w => u49 (w.1 80 rfl)
  have u51 : ¬ (bad s.v 138 204) := fun w => u17 (w.1 136 rfl)
  have u52 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u53 : ¬ (bad s.v 204 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u52
  have u54 : ¬ (bad s.v 204 81) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u32
  have u55 : bad s.v 204 138 := Classical.byContradiction (fun w => discard (s.stay 0 1 2 4 rfl 0 (by decide)) u47 u4 u16 u48 u29 u50 u46 u28 u51 u53 u54 w)
  have u56 : ¬ (s.v 138 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u55.1 200 rfl)) w
  have u57 : s.v 81 < s.v 138 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u56) (not_lt.mp w)) u32)
  have u58 : ¬ (bad s.v 138 85) := fun w => not_lt_of_ge (le_of_lt (w.2 81 rfl)) u57
  have u59 : ¬ (bad s.v 200 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u52
  have u60 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u61 : ¬ (bad s.v 200 138) := fun w => not_lt_of_ge (le_of_lt (w.2 136 rfl)) u60
  exact discard (s.stay 0 5 2 0 rfl 0 (by decide)) u3 u4 u5 u23 u40 u45 u46 u58 u0 u59 u33 u61

theorem deduce139 (s : Obstruction) :
    (s.v 139 < s.v 200) → (s.h 8) → False := by
  intro u0 u1
  have u2 : ¬ (bad s.v 136 200) := fun w => deduce129 s w
  have u3 : ¬ (barred s.h 12 83) := fun w => w.1 8 rfl u1
  have u4 : ¬ (barred s.h 12 200) := fun w => w.1 8 rfl u1
  have u5 : ¬ (s.v 82 < s.v 136) := fun w => deduce135 s w
  have u6 : ¬ (bad s.v 83 136) := fun w => u5 (w.1 82 rfl)
  have u7 : ¬ (barred s.h 12 136) := fun w => w.1 8 rfl u1
  have u8 : ¬ (barred s.h 8 83) := fun w => w.1 8 rfl u1
  have u9 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u10 : s.v 8 < s.v 82 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u5) (not_lt.mp w)) u9)
  have u11 : ¬ (bad s.v 83 8) := fun w => not_lt_of_ge (le_of_lt (w.1 82 rfl)) u10
  have u12 : ¬ (barred s.h 8 204) := fun w => w.1 8 rfl u1
  have u13 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u14 : ¬ (s.v 82 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u13) (not_lt.mp u5)) w
  have u15 : ¬ (bad s.v 83 204) := fun w => u14 (w.1 82 rfl)
  have u16 : ¬ (barred s.h 8 136) := fun w => w.1 8 rfl u1
  have u17 : ¬ (s.v 81 < s.v 136) := fun w => deduce24 s w u2 u3 u4 u6 u7 u8 u11 u12 u15 u16
  have u18 : s.q = 3 := Classical.byContradiction (fun w => deduce134 s u17 w)
  have u19 : ¬ (bad s.v 204 139) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u0
  have u20 : s.v 80 < s.v 138 := Classical.byContradiction (fun w => deduce136 s w)
  have u21 : ¬ (s.v 80 < s.v 204) := fun w => deduce57 s u1 w
  have u22 : ¬ (s.v 138 < s.v 204) := fun w => u21 (lt_trans u20 w)
  have u23 : ¬ (bad s.v 139 204) := fun w => u22 (w.1 138 rfl)
  have u24 : ¬ (bad s.v 80 204) := fun w => u21 (w.1 80 rfl)
  have u25 : s.v 80 < s.v 137 := Classical.byContradiction (fun w => deduce137 s w u1)
  have u26 : ¬ (bad s.v 139 80) := fun w => not_lt_of_ge (le_of_lt (w.1 137 rfl)) u25
  have u27 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u28 : s.v 8 < s.v 138 := Classical.byContradiction (fun w => w (lt_trans u27 u20))
  have u29 : ¬ (bad s.v 139 8) := fun w => not_lt_of_ge (le_of_lt (w.1 138 rfl)) u28
  have u30 : bad s.v 80 139 := Classical.byContradiction (fun w => deduce54 s u1 u19 w u23 u24 u26 u29)
  have u31 : s.v 64 < s.v 139 := Classical.byContradiction (fun w => w (u30.1 64 rfl))
  have u32 : s.v 64 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans u31 u0))
  exact not_lt_of_ge (le_of_lt ((s.up.2.2.2.2 u18).2.1)) u32

theorem deduce140 (s : Obstruction) :
    (¬ (s.v 80 < s.v 140)) → (¬ (bad s.v 141 200)) → (¬ (barred s.h 9 200)) → (¬ (barred s.h 9 80)) → (¬ (bad s.v 80 200)) → (¬ (bad s.v 200 142)) → (¬ (bad s.v 143 200)) → (¬ (barred s.h 8 80)) → (¬ (bad s.v 143 80)) → (¬ (barred s.h 8 143)) → (¬ (bad s.v 143 8)) → (¬ (barred s.h 8 200)) → (¬ (barred s.h 10 141)) → (¬ (barred s.h 10 80)) → (¬ (barred s.h 10 200)) → (¬ (bad s.v 141 80)) → (¬ (barred s.h 9 142)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
  have u17 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u18 : ¬ (bad s.v 80 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u17
  have u19 : ¬ (bad s.v 80 142) := fun w => u0 (w.2 140 rfl)
  have u20 : s.v 80 < s.v 138 := Classical.byContradiction (fun w => deduce136 s w)
  have u21 : ¬ (bad s.v 142 80) := fun w => not_lt_of_ge (le_of_lt (w.1 138 rfl)) u20
  have u22 : ¬ (bad s.v 80 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u17
  have u23 : ¬ (bad s.v 80 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u17
  have u24 : ¬ (bad s.v 80 141) := fun w => u0 (w.2 140 rfl)
  have u25 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u26 : ¬ (bad s.v 200 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u25
  have u27 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u28 : ¬ (bad s.v 200 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u27
  have u29 : s.v 140 < s.v 200 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u0)) u27)
  have u30 : ¬ (bad s.v 200 141) := fun w => not_lt_of_ge (le_of_lt (w.2 140 rfl)) u29
  have u31 : bad s.v 141 10 := Classical.byContradiction (fun w => discard (s.stay 2 0 5 0 rfl 0 (by decide)) u13 u12 u14 u23 u24 u4 w u15 u1 u26 u28 u30)
  have u32 : ¬ (s.v 8 < s.v 141) := fun w => not_lt_of_ge (le_of_lt (u31.2 8 rfl)) w
  have u33 : ¬ (s.v 80 < s.v 141) := fun w => u32 (lt_trans u17 w)
  have u34 : ¬ (bad s.v 80 143) := fun w => u33 (w.2 141 rfl)
  have u35 : ¬ (bad s.v 200 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u25
  have u36 : bad s.v 200 143 := Classical.byContradiction (fun w => discard (s.stay 0 0 7 0 rfl 0 (by decide)) u7 u9 u11 u22 u34 u4 u10 u8 u6 u35 u28 w)
  have u37 : ¬ (s.v 142 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u36.2 142 rfl)) w
  have u38 : ¬ (bad s.v 142 200) := fun w => u37 (w.1 142 rfl)
  have u39 : ¬ (bad s.v 200 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u25
  have u40 : bad s.v 142 9 := Classical.byContradiction (fun w => discard (s.stay 1 0 6 0 rfl 0 (by decide)) u3 u16 u2 u18 u19 u4 w u21 u38 u39 u28 u5)
  have u41 : s.v 8 < s.v 142 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u37) (not_lt.mp w)) u25)
  exact not_lt_of_ge (le_of_lt (u40.2 8 rfl)) u41

theorem deduce141 (s : Obstruction) :
    (¬ (s.v 80 < s.v 202)) → (¬ (bad s.v 201 10)) → (¬ (barred s.h 10 140)) → (¬ (barred s.h 10 80)) → (¬ (barred s.h 10 201)) → (¬ (barred s.h 8 140)) → (¬ (barred s.h 8 80)) → (¬ (barred s.h 8 203)) → (¬ (bad s.v 203 8)) → (¬ (bad s.v 203 80)) → (¬ (bad s.v 81 200)) → (¬ (barred s.h 10 200)) → (¬ (barred s.h 10 81)) → (¬ (barred s.h 9 200)) → (¬ (barred s.h 9 80)) → (¬ (bad s.v 200 142)) → (¬ (bad s.v 143 200)) → (¬ (bad s.v 143 80)) → (¬ (barred s.h 8 143)) → (¬ (bad s.v 143 8)) → (¬ (barred s.h 8 200)) → (¬ (barred s.h 10 141)) → (¬ (bad s.v 141 80)) → (¬ (barred s.h 9 142)) → (¬ (barred s.h 8 202)) → (¬ (barred s.h 8 137)) → (¬ (bad s.v 137 84)) → (s.v 84 < s.v 200) → (¬ (barred s.h 8 84)) → (¬ (barred s.h 10 85)) → (¬ (barred s.h 10 136)) → (¬ (barred s.h 8 85)) → (¬ (s.v 81 < s.v 136)) → (¬ (s.v 136 < s.v 202)) → (¬ (barred s.h 8 136)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34
  have u35 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u36 : s.v 8 < s.v 81 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u32) (not_lt.mp w)) u35)
  have u37 : ¬ (bad s.v 81 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u36
  have u38 : ¬ (bad s.v 81 140) := fun w => u32 (w.2 136 rfl)
  have u39 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u40 : ¬ (bad s.v 84 202) := fun w => u0 (w.1 80 rfl)
  have u41 : ¬ (bad s.v 137 202) := fun w => u33 (w.1 136 rfl)
  have u42 : ¬ (bad s.v 136 200) := fun w => deduce129 s w
  have u43 : bad s.v 202 137 := Classical.byContradiction (fun w => deduce52 s u27 u24 u26 u40 u25 u28 u41 w u11 u29 u42 u30 u31 u32 u33 u34)
  have u44 : ¬ (s.v 137 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u43.1 200 rfl)) w
  have u45 : ¬ (bad s.v 141 200) := fun w => u44 (w.1 137 rfl)
  have u46 : s.q = 3 := Classical.byContradiction (fun w => deduce134 s u32 w)
  have u47 : ¬ (s.v 64 < s.v 200) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.2 u46).2.1)) w
  have u48 : ¬ (bad s.v 80 200) := fun w => u47 (w.1 64 rfl)
  have u49 : s.v 80 < s.v 140 := Classical.byContradiction (fun w => deduce140 s w u45 u13 u14 u48 u15 u16 u6 u17 u18 u19 u20 u21 u3 u11 u22 u23)
  have u50 : s.v 8 < s.v 140 := Classical.byContradiction (fun w => w (lt_trans u39 u49))
  have u51 : ¬ (bad s.v 140 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u50
  have u52 : ¬ (bad s.v 140 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u49
  have u53 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u54 : ¬ (bad s.v 200 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u53
  have u55 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u56 : ¬ (bad s.v 200 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u55
  have u57 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u58 : ¬ (bad s.v 200 140) := fun w => not_lt_of_ge (le_of_lt (w.2 136 rfl)) u57
  have u59 : bad s.v 140 200 := Classical.byContradiction (fun w => discard (s.stay 2 1 4 0 rfl 0 (by decide)) u12 u2 u11 u37 u38 u10 u51 u52 w u54 u56 u58)
  have u60 : s.v 140 < s.v 200 := Classical.byContradiction (fun w => w (u59.1 140 rfl))
  have u61 : ¬ (s.v 64 < s.v 140) := fun w => u47 (lt_trans w u60)
  have u62 : ¬ (bad s.v 80 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u39
  have u63 : ¬ (bad s.v 80 140) := fun w => u61 (w.1 64 rfl)
  have u64 : ¬ (bad s.v 80 203) := fun w => u0 (w.2 202 rfl)
  have u65 : ¬ (bad s.v 140 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u35
  have u66 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u67 : ¬ (bad s.v 140 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u66
  have u68 : ¬ (s.v 140 < s.v 202) := fun w => u0 (lt_trans u49 w)
  have u69 : ¬ (bad s.v 140 203) := fun w => u68 (w.2 202 rfl)
  have u70 : bad s.v 203 140 := Classical.byContradiction (fun w => discard (s.stay 0 0 4 3 rfl 0 (by decide)) u6 u5 u7 u62 u63 u64 u65 u67 u69 u8 u9 w)
  have u71 : ¬ (s.v 140 < s.v 201) := fun w => not_lt_of_ge (le_of_lt (u70.1 201 rfl)) w
  have u72 : ¬ (bad s.v 80 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u39
  have u73 : ¬ (bad s.v 140 201) := fun w => u71 (w.1 140 rfl)
  have u74 : ¬ (bad s.v 201 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u55
  have u75 : ¬ (bad s.v 201 140) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u60
  have u76 : bad s.v 80 201 := Classical.byContradiction (fun w => discard (s.stay 2 0 4 1 rfl 0 (by decide)) u3 u2 u4 u72 u63 w u51 u67 u73 u1 u74 u75)
  have u77 : s.v 64 < s.v 201 := Classical.byContradiction (fun w => w (u76.1 64 rfl))
  exact not_lt_of_ge (le_trans (not_lt.mp u71) (not_lt.mp u61)) u77

theorem deduce142 (s : Obstruction) :
    (¬ (s.v 136 < s.v 202)) → (¬ (bad s.v 81 200)) → (¬ (barred s.h 12 136)) → (¬ (barred s.h 12 81)) → (¬ (barred s.h 10 140)) → (¬ (barred s.h 10 80)) → (¬ (barred s.h 10 201)) → (¬ (barred s.h 8 140)) → (¬ (barred s.h 8 80)) → (¬ (barred s.h 8 203)) → (¬ (barred s.h 12 202)) → (¬ (barred s.h 10 200)) → (¬ (barred s.h 10 81)) → (¬ (barred s.h 9 200)) → (¬ (barred s.h 9 80)) → (¬ (bad s.v 200 142)) → (¬ (bad s.v 143 200)) → (¬ (bad s.v 143 80)) → (¬ (barred s.h 8 143)) → (¬ (bad s.v 143 8)) → (¬ (barred s.h 8 200)) → (¬ (barred s.h 10 141)) → (¬ (bad s.v 141 80)) → (¬ (barred s.h 9 142)) → (¬ (barred s.h 8 202)) → (¬ (barred s.h 8 137)) → (¬ (bad s.v 137 84)) → (s.v 84 < s.v 200) → (¬ (barred s.h 8 84)) → (¬ (barred s.h 10 85)) → (¬ (barred s.h 10 136)) → (¬ (barred s.h 8 85)) → (¬ (s.v 81 < s.v 136)) → (¬ (barred s.h 8 136)) → (¬ (barred s.h 8 138)) → (¬ (barred s.h 8 201)) → (¬ (bad s.v 201 138)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35 u36
  have u37 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u38 : s.v 8 < s.v 81 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u32) (not_lt.mp w)) u37)
  have u39 : ¬ (bad s.v 81 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u38
  have u40 : ¬ (bad s.v 81 136) := fun w => u32 (w.1 81 rfl)
  have u41 : ¬ (s.v 81 < s.v 202) := fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp u32)) w
  have u42 : ¬ (bad s.v 81 202) := fun w => u41 (w.1 81 rfl)
  have u43 : ¬ (bad s.v 136 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u37
  have u44 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u45 : ¬ (bad s.v 136 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u44
  have u46 : ¬ (bad s.v 136 202) := fun w => u0 (w.1 136 rfl)
  have u47 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u48 : s.v 80 < s.v 138 := Classical.byContradiction (fun w => deduce133 s w u32)
  have u49 : ¬ (bad s.v 138 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u48
  have u50 : ¬ (bad s.v 200 85) := fun w => not_lt_of_ge (le_of_lt (w.2 84 rfl)) u27
  have u51 : ¬ (bad s.v 136 200) := fun w => deduce129 s w
  have u52 : bad s.v 136 85 := Classical.byContradiction (fun w => deduce49 s w u50 u11 u29 u51 u30 u31 u32 u24 u0 u33)
  have u53 : ¬ (s.v 84 < s.v 136) := fun w => not_lt_of_ge (le_of_lt (u52.2 84 rfl)) w
  have u54 : ¬ (bad s.v 84 138) := fun w => u53 (w.2 136 rfl)
  have u55 : ¬ (bad s.v 201 84) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u27
  have u56 : s.v 80 < s.v 201 := Classical.byContradiction (fun w => deduce18 s w u49 u28 u54 u55 u35 u34 u36)
  have u57 : s.v 8 < s.v 201 := Classical.byContradiction (fun w => w (lt_trans u47 u56))
  have u58 : ¬ (bad s.v 201 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u57
  have u59 : ¬ (bad s.v 203 8) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u57
  have u60 : ¬ (bad s.v 203 80) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u56
  have u61 : s.v 80 < s.v 202 := Classical.byContradiction (fun w => deduce141 s w u58 u4 u5 u6 u7 u8 u9 u59 u60 u1 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u0 u33)
  have u62 : ¬ (bad s.v 202 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u61
  have u63 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u64 : ¬ (bad s.v 202 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u63
  have u65 : bad s.v 202 12 := Classical.byContradiction (fun w => discard (s.stay 4 1 0 2 rfl 0 (by decide)) u3 u2 u10 u39 u40 u42 u43 u45 u46 w u62 u64)
  have u66 : s.v 8 < s.v 202 := Classical.byContradiction (fun w => w (lt_trans u47 u61))
  exact not_lt_of_ge (le_of_lt (u65.2 8 rfl)) u66

theorem deduce143 (s : Obstruction) :
    (bad s.v 140 203) → (s.v 80 < s.v 140) → (¬ (barred s.h 8 80)) → (¬ (barred s.h 8 136)) → (¬ (bad s.v 136 207)) → (¬ (bad s.v 80 207)) → (¬ (barred s.h 8 207)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u8 : ¬ (bad s.v 80 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u7
  have u9 : ¬ (bad s.v 80 136) := fun w => deduce12 s w
  have u10 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u11 : ¬ (bad s.v 136 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u10
  have u12 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u13 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u12
  have u14 : s.v 136 < s.v 203 := Classical.byContradiction (fun w => w (u0.1 136 rfl))
  have u15 : s.v 8 < s.v 203 := Classical.byContradiction (fun w => w (lt_trans u10 u14))
  have u16 : ¬ (bad s.v 207 8) := fun w => not_lt_of_ge (le_of_lt (w.1 203 rfl)) u15
  have u17 : s.v 140 < s.v 203 := Classical.byContradiction (fun w => w (u0.1 140 rfl))
  have u18 : s.v 80 < s.v 203 := Classical.byContradiction (fun w => w (lt_trans u1 u17))
  have u19 : ¬ (bad s.v 207 80) := fun w => not_lt_of_ge (le_of_lt (w.1 203 rfl)) u18
  have u20 : ¬ (bad s.v 207 136) := fun w => not_lt_of_ge (le_of_lt (w.1 203 rfl)) u14
  exact discard (s.stay 0 0 0 7 rfl 0 (by decide)) u2 u3 u6 u8 u9 u5 u11 u13 u4 u16 u19 u20

theorem deduce144 (s : Obstruction) :
    (bad s.v 80 203) → (¬ (bad s.v 136 207)) → (¬ (barred s.h 8 80)) → (¬ (barred s.h 8 136)) → (¬ (barred s.h 8 207)) → (¬ (bad s.v 80 207)) → (¬ (s.v 64 < s.v 136)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u8 : ¬ (bad s.v 80 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u7
  have u9 : ¬ (bad s.v 80 136) := fun w => u6 (w.1 64 rfl)
  have u10 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u11 : ¬ (bad s.v 136 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u10
  have u12 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u13 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u12
  have u14 : s.v 64 < s.v 203 := Classical.byContradiction (fun w => w (u0.1 64 rfl))
  have u15 : s.v 136 < s.v 203 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u6)) u14)
  have u16 : s.v 8 < s.v 203 := Classical.byContradiction (fun w => w (lt_trans u10 u15))
  have u17 : ¬ (bad s.v 207 8) := fun w => not_lt_of_ge (le_of_lt (w.1 203 rfl)) u16
  have u18 : s.v 80 < s.v 203 := Classical.byContradiction (fun w => w (u0.1 80 rfl))
  have u19 : ¬ (bad s.v 207 80) := fun w => not_lt_of_ge (le_of_lt (w.1 203 rfl)) u18
  have u20 : ¬ (bad s.v 207 136) := fun w => not_lt_of_ge (le_of_lt (w.1 203 rfl)) u15
  exact discard (s.stay 0 0 0 7 rfl 0 (by decide)) u2 u3 u4 u8 u9 u5 u11 u13 u1 u17 u19 u20

theorem deduce145 (s : Obstruction) :
    (s.v 80 < s.v 140) → (¬ (bad s.v 203 8)) → (¬ (barred s.h 8 140)) → (¬ (barred s.h 8 80)) → (¬ (barred s.h 8 203)) → (¬ (s.v 64 < s.v 200)) → (¬ (bad s.v 203 80)) → (¬ (bad s.v 81 200)) → (¬ (barred s.h 10 140)) → (¬ (barred s.h 10 200)) → (¬ (bad s.v 81 10)) → (¬ (barred s.h 10 81)) → (¬ (bad s.v 81 140)) → (¬ (bad s.v 202 140)) → (¬ (barred s.h 8 81)) → (¬ (bad s.v 202 81)) → (¬ (bad s.v 81 202)) → (¬ (barred s.h 8 202)) → (¬ (barred s.h 8 136)) → (¬ (bad s.v 136 207)) → (¬ (bad s.v 80 207)) → (¬ (barred s.h 8 207)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21
  have u22 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u23 : ¬ (bad s.v 80 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u22
  have u24 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u25 : ¬ (s.v 64 < s.v 136) := fun w => u5 (lt_trans w u24)
  have u26 : ¬ (bad s.v 80 203) := fun w => deduce144 s w u19 u3 u18 u21 u20 u25
  have u27 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u28 : ¬ (bad s.v 140 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u27
  have u29 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u30 : ¬ (bad s.v 140 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u29
  have u31 : ¬ (bad s.v 140 203) := fun w => deduce143 s w u0 u3 u18 u19 u20 u21
  have u32 : ¬ (bad s.v 81 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u22
  have u33 : ¬ (bad s.v 140 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u0
  have u34 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u35 : ¬ (bad s.v 202 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u34
  have u36 : bad s.v 140 202 := Classical.byContradiction (fun w => discard (s.stay 0 1 4 2 rfl 0 (by decide)) u14 u2 u17 u32 u12 u16 u28 u33 w u35 u15 u13)
  have u37 : s.v 140 < s.v 202 := Classical.byContradiction (fun w => w (u36.1 140 rfl))
  have u38 : ¬ (bad s.v 203 140) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u37
  have u39 : bad s.v 80 140 := Classical.byContradiction (fun w => discard (s.stay 0 0 4 3 rfl 0 (by decide)) u3 u2 u4 u23 w u26 u28 u30 u31 u1 u6 u38)
  have u40 : s.v 8 < s.v 140 := Classical.byContradiction (fun w => w (lt_trans u22 u0))
  have u41 : ¬ (bad s.v 140 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u40
  have u42 : ¬ (bad s.v 200 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u34
  have u43 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u44 : ¬ (bad s.v 200 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u43
  have u45 : ¬ (bad s.v 200 140) := fun w => not_lt_of_ge (le_of_lt (w.2 136 rfl)) u24
  have u46 : bad s.v 140 200 := Classical.byContradiction (fun w => discard (s.stay 2 1 4 0 rfl 0 (by decide)) u11 u8 u9 u10 u12 u7 u41 u33 w u42 u44 u45)
  have u47 : s.v 140 < s.v 200 := Classical.byContradiction (fun w => w (u46.1 140 rfl))
  have u48 : ¬ (s.v 64 < s.v 140) := fun w => u5 (lt_trans w u47)
  exact u48 (u39.1 64 rfl)

theorem deduce146 (s : Obstruction) :
    (s.v 138 < s.v 200) → (¬ (barred s.h 12 80)) → (¬ (barred s.h 12 137)) → (¬ (barred s.h 12 202)) → (¬ (barred s.h 9 206)) → (¬ (barred s.h 8 82)) → (s.v 80 < s.v 137) → (¬ (barred s.h 12 81)) → (¬ (barred s.h 9 136)) → (¬ (barred s.h 8 137)) → (¬ (barred s.h 12 136)) → (¬ (barred s.h 8 80)) → (¬ (barred s.h 9 80)) → (¬ (barred s.h 8 204)) → (¬ (barred s.h 8 206)) → (¬ (s.v 81 < s.v 136)) → (¬ (barred s.h 9 200)) → (¬ (bad s.v 143 200)) → (¬ (bad s.v 143 80)) → (¬ (barred s.h 8 143)) → (¬ (bad s.v 143 8)) → (¬ (barred s.h 8 200)) → (¬ (barred s.h 10 141)) → (¬ (barred s.h 10 80)) → (¬ (barred s.h 10 200)) → (¬ (barred s.h 9 142)) → (¬ (barred s.h 8 140)) → (¬ (barred s.h 8 203)) → (¬ (barred s.h 10 140)) → (¬ (barred s.h 10 81)) → (¬ (barred s.h 8 81)) → (¬ (barred s.h 8 202)) → (¬ (barred s.h 8 136)) → (¬ (barred s.h 8 207)) → (¬ (barred s.h 10 201)) → (¬ (barred s.h 8 84)) → (¬ (barred s.h 10 85)) → (¬ (barred s.h 10 136)) → (¬ (barred s.h 8 85)) → (¬ (barred s.h 8 138)) → (¬ (barred s.h 8 201)) → (¬ (bad s.v 139 200)) → (¬ (bad s.v 139 84)) → (¬ (barred s.h 8 139)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35 u36 u37 u38 u39 u40 u41 u42 u43
  have u44 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u45 : ¬ (bad s.v 80 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u44
  have u46 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u47 : ¬ (bad s.v 81 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u44
  have u48 : ¬ (bad s.v 81 138) := fun w => u15 (w.2 136 rfl)
  have u49 : s.v 80 < s.v 138 := Classical.byContradiction (fun w => deduce126 s u6 w)
  have u50 : ¬ (s.p = 1) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 w).2.1)) u49
  have u51 : s.p = 2 := Classical.byContradiction (fun w => w (Or.resolve_left s.down.1 u50))
  have u52 : ¬ (s.v 9 < s.v 136) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.2 u51).1)) w
  have u53 : ¬ (bad s.v 9 136) := fun w => u52 (w.1 9 rfl)
  have u54 : ¬ (s.v 9 < s.v 80) := fun w => u52 (lt_trans w u46)
  have u55 : ¬ (bad s.v 9 82) := fun w => u54 (w.2 80 rfl)
  have u56 : ¬ (s.v 9 < s.v 204) := fun w => deduce90 s w
  have u57 : ¬ (bad s.v 9 204) := fun w => u56 (w.1 9 rfl)
  have u58 : ¬ (s.v 80 < s.v 204) := fun w => deduce58 s w u53 u55 u57
  have u59 : ¬ (bad s.v 81 204) := fun w => u58 (w.1 80 rfl)
  have u60 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u61 : ¬ (bad s.v 138 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u60
  have u62 : ¬ (bad s.v 138 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u49
  have u63 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u64 : ¬ (bad s.v 138 204) := fun w => u63 (w.1 136 rfl)
  have u65 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u66 : ¬ (bad s.v 204 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u65
  have u67 : ¬ (bad s.v 204 138) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u0
  have u68 : bad s.v 204 81 := Classical.byContradiction (fun w => discard (s.stay 0 1 2 4 rfl 0 (by decide)) u30 u39 u13 u47 u48 u59 u61 u62 u64 u66 w u67)
  have u69 : ¬ (s.v 81 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u68.1 200 rfl)) w
  have u70 : ¬ (bad s.v 81 200) := fun w => u69 (w.1 81 rfl)
  have u71 : ¬ (bad s.v 200 142) := fun w => not_lt_of_ge (le_of_lt (w.2 138 rfl)) u0
  have u72 : ¬ (bad s.v 141 80) := fun w => not_lt_of_ge (le_of_lt (w.1 137 rfl)) u6
  have u73 : ¬ (bad s.v 137 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u6
  have u74 : s.v 8 < s.v 138 := Classical.byContradiction (fun w => w (lt_trans u44 u49))
  have u75 : ¬ (bad s.v 139 8) := fun w => not_lt_of_ge (le_of_lt (w.1 138 rfl)) u74
  have u76 : s.v 84 < s.v 200 := Classical.byContradiction (fun w => deduce17 s w u21 u35 u43 u41 u75 u42 u0)
  have u77 : ¬ (bad s.v 201 138) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u0
  have u78 : s.v 136 < s.v 202 := Classical.byContradiction (fun w => deduce142 s w u70 u10 u7 u28 u23 u34 u26 u11 u27 u3 u24 u29 u16 u12 u71 u17 u18 u19 u20 u21 u22 u72 u25 u31 u9 u73 u76 u35 u36 u37 u38 u15 u32 u39 u40 u77)
  have u79 : s.v 80 < s.v 202 := Classical.byContradiction (fun w => w (lt_trans u46 u78))
  have u80 : s.v 8 < s.v 202 := Classical.byContradiction (fun w => w (lt_trans u44 u79))
  have u81 : ¬ (bad s.v 203 8) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u80
  have u82 : s.q = 3 := Classical.byContradiction (fun w => deduce134 s u15 w)
  have u83 : ¬ (s.v 64 < s.v 200) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.2 u82).2.1)) w
  have u84 : ¬ (bad s.v 203 80) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u79
  have u85 : s.v 8 < s.v 81 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u15) (not_lt.mp w)) u60)
  have u86 : ¬ (bad s.v 81 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u85
  have u87 : ¬ (bad s.v 81 140) := fun w => u15 (w.2 136 rfl)
  have u88 : ¬ (bad s.v 202 140) := fun w => not_lt_of_ge (le_of_lt (w.2 136 rfl)) u78
  have u89 : ¬ (bad s.v 202 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u79
  have u90 : ¬ (bad s.v 81 136) := fun w => u15 (w.1 81 rfl)
  have u91 : ¬ (s.v 81 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u63) (not_lt.mp u15)) w
  have u92 : ¬ (bad s.v 81 206) := fun w => u91 (w.2 204 rfl)
  have u93 : ¬ (bad s.v 136 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u60
  have u94 : ¬ (bad s.v 136 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u46
  have u95 : ¬ (bad s.v 136 206) := fun w => u63 (w.2 204 rfl)
  have u96 : ¬ (bad s.v 206 8) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u80
  have u97 : ¬ (bad s.v 206 136) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u78
  have u98 : bad s.v 206 81 := Classical.byContradiction (fun w => discard (s.stay 0 1 0 6 rfl 0 (by decide)) u30 u32 u14 u47 u90 u92 u93 u94 u95 u96 w u97)
  have u99 : ¬ (s.v 81 < s.v 202) := fun w => not_lt_of_ge (le_of_lt (u98.1 202 rfl)) w
  have u100 : ¬ (bad s.v 81 202) := fun w => u99 (w.1 81 rfl)
  have u101 : ¬ (bad s.v 80 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u44
  have u102 : ¬ (bad s.v 80 136) := fun w => deduce12 s w
  have u103 : ¬ (bad s.v 80 206) := fun w => u58 (w.2 204 rfl)
  have u104 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u60
  have u105 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u46
  have u106 : ¬ (bad s.v 206 80) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u79
  have u107 : bad s.v 206 9 := Classical.byContradiction (fun w => discard (s.stay 1 0 0 6 rfl 0 (by decide)) u12 u8 u4 u101 u102 u103 u104 u105 u95 w u106 u97)
  have u108 : ¬ (s.v 8 < s.v 206) := fun w => not_lt_of_ge (le_of_lt (u107.2 8 rfl)) w
  have u109 : ¬ (s.v 136 < s.v 206) := fun w => u108 (lt_trans u60 w)
  have u110 : ¬ (bad s.v 136 207) := fun w => u109 (w.2 206 rfl)
  have u111 : ¬ (s.v 80 < s.v 206) := fun w => not_lt_of_ge (le_of_lt (u98.2 80 rfl)) w
  have u112 : ¬ (bad s.v 80 207) := fun w => u111 (w.2 206 rfl)
  have u113 : ¬ (s.v 80 < s.v 140) := fun w => deduce145 s w u81 u26 u11 u27 u83 u84 u70 u28 u24 u86 u29 u87 u88 u30 u89 u100 u31 u32 u110 u112 u33
  have u114 : ¬ (bad s.v 80 200) := fun w => u83 (w.1 64 rfl)
  have u115 : bad s.v 141 200 := Classical.byContradiction (fun w => deduce140 s u113 w u16 u12 u114 u71 u17 u11 u18 u19 u20 u21 u22 u23 u24 u72 u25)
  have u116 : s.v 137 < s.v 200 := Classical.byContradiction (fun w => w (u115.1 137 rfl))
  have u117 : ¬ (s.v 64 < s.v 137) := fun w => u83 (lt_trans w u116)
  have u118 : ¬ (bad s.v 80 137) := fun w => u117 (w.1 64 rfl)
  have u119 : s.v 8 < s.v 137 := Classical.byContradiction (fun w => w (lt_trans u44 u6))
  have u120 : ¬ (bad s.v 137 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u119
  have u121 : ¬ (bad s.v 137 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u46
  have u122 : ¬ (s.v 82 < s.v 136) := fun w => deduce135 s w
  have u123 : ¬ (bad s.v 82 137) := fun w => u122 (w.2 136 rfl)
  have u124 : ¬ (s.v 82 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u63) (not_lt.mp u122)) w
  have u125 : ¬ (bad s.v 82 204) := fun w => u124 (w.1 82 rfl)
  have u126 : ¬ (bad s.v 204 137) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u116
  have u127 : ¬ (s.v 137 < s.v 202) := fun w => deduce47 s u6 u118 u7 u3 u15 u12 u8 u4 u9 u10 u11 u14 u13 u123 u125 u5 u126 w
  have u128 : ¬ (bad s.v 137 202) := fun w => u127 (w.1 137 rfl)
  have u129 : ¬ (bad s.v 202 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u80
  have u130 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u131 : ¬ (bad s.v 202 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u130
  have u132 : ¬ (bad s.v 202 137) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u116
  have u133 : bad s.v 80 202 := Classical.byContradiction (fun w => discard (s.stay 4 0 1 2 rfl 0 (by decide)) u1 u2 u3 u45 u118 w u120 u121 u128 u129 u131 u132)
  have u134 : ¬ (s.v 64 < s.v 202) := fun w => not_lt_of_ge (le_trans (not_lt.mp u127) (not_lt.mp u117)) w
  exact u134 (u133.1 64 rfl)

theorem deduce147 (s : Obstruction) :
    (s.h 8) → False := by
  intro u0
  have u1 : ¬ (barred s.h 12 81) := fun w => w.1 8 rfl u0
  have u2 : ¬ (barred s.h 12 136) := fun w => w.1 8 rfl u0
  have u3 : ¬ (barred s.h 12 202) := fun w => w.1 8 rfl u0
  have u4 : ¬ (bad s.v 136 200) := fun w => deduce129 s w
  have u5 : ¬ (barred s.h 12 83) := fun w => w.1 8 rfl u0
  have u6 : ¬ (barred s.h 12 200) := fun w => w.1 8 rfl u0
  have u7 : ¬ (s.v 82 < s.v 136) := fun w => deduce135 s w
  have u8 : ¬ (bad s.v 83 136) := fun w => u7 (w.1 82 rfl)
  have u9 : ¬ (barred s.h 8 83) := fun w => w.1 8 rfl u0
  have u10 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u11 : s.v 8 < s.v 82 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u7) (not_lt.mp w)) u10)
  have u12 : ¬ (bad s.v 83 8) := fun w => not_lt_of_ge (le_of_lt (w.1 82 rfl)) u11
  have u13 : ¬ (barred s.h 8 204) := fun w => w.1 8 rfl u0
  have u14 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u15 : ¬ (s.v 82 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u14) (not_lt.mp u7)) w
  have u16 : ¬ (bad s.v 83 204) := fun w => u15 (w.1 82 rfl)
  have u17 : ¬ (barred s.h 8 136) := fun w => w.1 8 rfl u0
  have u18 : ¬ (s.v 81 < s.v 136) := fun w => deduce24 s w u4 u5 u6 u8 u2 u9 u12 u13 u16 u17
  have u19 : s.v 8 < s.v 81 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u18) (not_lt.mp w)) u10)
  have u20 : ¬ (bad s.v 81 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u19
  have u21 : ¬ (bad s.v 81 136) := fun w => u18 (w.1 81 rfl)
  have u22 : ¬ (barred s.h 8 81) := fun w => w.1 8 rfl u0
  have u23 : ¬ (barred s.h 8 206) := fun w => w.1 8 rfl u0
  have u24 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u25 : ¬ (bad s.v 81 8) := fun w => not_lt_of_ge (le_of_lt (w.1 80 rfl)) u24
  have u26 : ¬ (s.v 81 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u14) (not_lt.mp u18)) w
  have u27 : ¬ (bad s.v 81 206) := fun w => u26 (w.2 204 rfl)
  have u28 : ¬ (bad s.v 136 8) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u10
  have u29 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u30 : ¬ (bad s.v 136 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u29
  have u31 : ¬ (bad s.v 136 206) := fun w => u14 (w.2 204 rfl)
  have u32 : ¬ (barred s.h 12 80) := fun w => w.1 8 rfl u0
  have u33 : ¬ (barred s.h 12 137) := fun w => w.1 8 rfl u0
  have u34 : ¬ (barred s.h 9 206) := fun w => w.1 8 rfl u0
  have u35 : ¬ (barred s.h 8 82) := fun w => w.1 8 rfl u0
  have u36 : s.v 80 < s.v 137 := Classical.byContradiction (fun w => deduce137 s w u0)
  have u37 : ¬ (barred s.h 9 136) := fun w => w.1 8 rfl u0
  have u38 : ¬ (barred s.h 8 137) := fun w => w.1 8 rfl u0
  have u39 : ¬ (barred s.h 8 80) := fun w => w.1 8 rfl u0
  have u40 : ¬ (barred s.h 9 80) := fun w => w.1 8 rfl u0
  have u41 : ¬ (barred s.h 9 200) := fun w => w.1 8 rfl u0
  have u42 : ¬ (s.v 139 < s.v 200) := fun w => deduce139 s w u0
  have u43 : ¬ (bad s.v 143 200) := fun w => u42 (w.1 139 rfl)
  have u44 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u45 : s.v 80 < s.v 139 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u42) (not_lt.mp w)) u44)
  have u46 : ¬ (bad s.v 143 80) := fun w => not_lt_of_ge (le_of_lt (w.1 139 rfl)) u45
  have u47 : ¬ (barred s.h 8 143) := fun w => w.1 8 rfl u0
  have u48 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u49 : s.v 8 < s.v 139 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u42) (not_lt.mp w)) u48)
  have u50 : ¬ (bad s.v 143 8) := fun w => not_lt_of_ge (le_of_lt (w.1 139 rfl)) u49
  have u51 : ¬ (barred s.h 8 200) := fun w => w.1 8 rfl u0
  have u52 : ¬ (barred s.h 10 141) := fun w => w.1 8 rfl u0
  have u53 : ¬ (barred s.h 10 80) := fun w => w.1 8 rfl u0
  have u54 : ¬ (barred s.h 10 200) := fun w => w.1 8 rfl u0
  have u55 : ¬ (barred s.h 9 142) := fun w => w.1 8 rfl u0
  have u56 : ¬ (barred s.h 8 140) := fun w => w.1 8 rfl u0
  have u57 : ¬ (barred s.h 8 203) := fun w => w.1 8 rfl u0
  have u58 : ¬ (barred s.h 10 140) := fun w => w.1 8 rfl u0
  have u59 : ¬ (barred s.h 10 81) := fun w => w.1 8 rfl u0
  have u60 : ¬ (barred s.h 8 202) := fun w => w.1 8 rfl u0
  have u61 : ¬ (barred s.h 8 207) := fun w => w.1 8 rfl u0
  have u62 : ¬ (barred s.h 10 201) := fun w => w.1 8 rfl u0
  have u63 : ¬ (barred s.h 8 84) := fun w => w.1 8 rfl u0
  have u64 : ¬ (barred s.h 10 85) := fun w => w.1 8 rfl u0
  have u65 : ¬ (barred s.h 10 136) := fun w => w.1 8 rfl u0
  have u66 : ¬ (barred s.h 8 85) := fun w => w.1 8 rfl u0
  have u67 : ¬ (barred s.h 8 138) := fun w => w.1 8 rfl u0
  have u68 : ¬ (barred s.h 8 201) := fun w => w.1 8 rfl u0
  have u69 : ¬ (bad s.v 139 200) := fun w => u42 (w.1 139 rfl)
  have u70 : ¬ (bad s.v 139 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u45
  have u71 : ¬ (barred s.h 8 139) := fun w => w.1 8 rfl u0
  have u72 : ¬ (s.v 138 < s.v 200) := fun w => deduce146 s w u32 u33 u3 u34 u35 u36 u1 u37 u38 u2 u39 u40 u13 u23 u18 u41 u43 u46 u47 u50 u51 u52 u53 u54 u55 u56 u57 u58 u59 u22 u60 u17 u61 u62 u63 u64 u65 u66 u67 u68 u69 u70 u71
  have u73 : ¬ (bad s.v 138 200) := fun w => u72 (w.1 138 rfl)
  have u74 : s.v 136 < s.v 202 := Classical.byContradiction (fun w => deduce138 s u73 w u0)
  have u75 : s.v 80 < s.v 202 := Classical.byContradiction (fun w => w (lt_trans u29 u74))
  have u76 : s.v 8 < s.v 202 := Classical.byContradiction (fun w => w (lt_trans u24 u75))
  have u77 : ¬ (bad s.v 206 8) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u76
  have u78 : ¬ (bad s.v 206 136) := fun w => not_lt_of_ge (le_of_lt (w.1 202 rfl)) u74
  have u79 : bad s.v 206 81 := Classical.byContradiction (fun w => discard (s.stay 0 1 0 6 rfl 0 (by decide)) u22 u17 u23 u25 u21 u27 u28 u30 u31 u77 w u78)
  have u80 : ¬ (s.v 81 < s.v 202) := fun w => not_lt_of_ge (le_of_lt (u79.1 202 rfl)) w
  have u81 : ¬ (bad s.v 81 202) := fun w => u80 (w.1 81 rfl)
  have u82 : ¬ (bad s.v 136 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u10
  have u83 : s.q = 3 := Classical.byContradiction (fun w => deduce134 s u18 w)
  have u84 : ¬ (s.v 128 < s.v 200) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.2 u83).2.2)) w
  have u85 : s.v 80 < s.v 138 := Classical.byContradiction (fun w => deduce136 s w)
  have u86 : s.v 8 < s.v 138 := Classical.byContradiction (fun w => w (lt_trans u24 u85))
  have u87 : ¬ (bad s.v 138 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u86
  have u88 : ¬ (bad s.v 138 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u85
  have u89 : ¬ (bad s.v 81 138) := fun w => u18 (w.2 136 rfl)
  have u90 : bad s.v 81 200 := Classical.byContradiction (fun w => deduce33 s u0 u73 u87 u88 w u89 u20)
  have u91 : s.v 81 < s.v 200 := Classical.byContradiction (fun w => w (u90.1 81 rfl))
  have u92 : s.v 81 < s.v 128 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u84) (not_lt.mp w)) u91)
  have u93 : ¬ (s.v 128 < s.v 202) := fun w => u80 (lt_trans u92 w)
  have u94 : ¬ (bad s.v 136 202) := fun w => u93 (w.1 128 rfl)
  have u95 : ¬ (bad s.v 202 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u76
  have u96 : ¬ (bad s.v 202 81) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u75
  have u97 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u98 : ¬ (bad s.v 202 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u97
  exact discard (s.stay 4 1 0 2 rfl 0 (by decide)) u1 u2 u3 u20 u21 u81 u82 u30 u94 u95 u96 u98

theorem deduce148 (s : Obstruction) :
    (¬ (s.h 80)) → (¬ (s.v 82 < s.v 200)) → (¬ (s.v 9 < s.v 202)) → (¬ (s.v 64 < s.v 200)) → False := by
  intro u0 u1 u2 u3
  have u4 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u5 : s.v 80 < s.v 138 := Classical.byContradiction (fun w => deduce136 s w)
  have u6 : ¬ (s.p = 1) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 w).2.1)) u5
  have u7 : s.p = 2 := Classical.byContradiction (fun w => w (Or.resolve_left s.down.1 u6))
  have u8 : ¬ (s.v 9 < s.v 136) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.2 u7).1)) w
  have u9 : ¬ (s.v 9 < s.v 80) := fun w => u8 (lt_trans w u4)
  have u10 : ¬ (bad s.v 13 80) := fun w => u9 (w.1 9 rfl)
  have u11 : ¬ (bad s.v 13 136) := fun w => u8 (w.1 9 rfl)
  have u12 : ¬ (bad s.v 13 202) := fun w => u2 (w.1 9 rfl)
  have u13 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u14 : ¬ (s.v 82 < s.v 136) := fun w => u1 (lt_trans w u13)
  have u15 : ¬ (bad s.v 82 136) := fun w => u14 (w.1 82 rfl)
  have u16 : ¬ (s.h 8) := fun w => deduce147 s w
  have u17 : ¬ (barred s.h 204 9) := fun w => u16 (w.2 8 rfl)
  have u18 : ¬ (bad s.v 9 136) := fun w => u8 (w.1 9 rfl)
  have u19 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u20 : s.v 8 < s.v 82 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u14) (not_lt.mp w)) u19)
  have u21 : ¬ (bad s.v 82 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u20
  have u22 : ¬ (bad s.v 9 82) := fun w => u9 (w.2 80 rfl)
  have u23 : ¬ (s.h 200) := fun w => deduce97 s w u15 u17 u18 u21 u22
  have u24 : ¬ (barred s.h 136 200) := fun w => u23 (w.2 200 rfl)
  have u25 : ¬ (bad s.v 9 80) := fun w => u9 (w.1 9 rfl)
  have u26 : ¬ (s.v 9 < s.v 204) := fun w => deduce90 s w
  have u27 : ¬ (bad s.v 9 206) := fun w => u26 (w.2 204 rfl)
  have u28 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u29 : ¬ (bad s.v 80 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u28
  have u30 : ¬ (s.v 64 < s.v 136) := fun w => u3 (lt_trans w u13)
  have u31 : ¬ (bad s.v 80 136) := fun w => u30 (w.1 64 rfl)
  have u32 : ¬ (barred s.h 204 82) := fun w => u0 (w.2 80 rfl)
  have u33 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u34 : ¬ (bad s.v 136 204) := fun w => u33 (w.1 136 rfl)
  have u35 : ¬ (bad s.v 9 204) := fun w => u26 (w.1 9 rfl)
  have u36 : ¬ (s.v 82 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u33) (not_lt.mp u14)) w
  have u37 : ¬ (bad s.v 82 204) := fun w => u36 (w.1 82 rfl)
  have u38 : ¬ (s.v 80 < s.v 204) := fun w => deduce1 s w u32 u34 u22 u35 u16 u15 u37 u21 u18
  have u39 : ¬ (bad s.v 80 206) := fun w => u38 (w.2 204 rfl)
  have u40 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u19
  have u41 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u4
  have u42 : ¬ (bad s.v 136 206) := fun w => u33 (w.2 204 rfl)
  have u43 : ¬ (barred s.h 206 9) := fun w => u16 (w.2 8 rfl)
  have u44 : ¬ (barred s.h 206 80) := fun w => u0 (w.2 80 rfl)
  have u45 : barred s.h 206 136 := Classical.byContradiction (fun w => discard (s.stay 1 0 0 6 rfl 3 (by decide)) u25 u18 u27 u29 u31 u39 u40 u41 u42 u43 u44 w)
  have u46 : s.h 136 := Classical.byContradiction (fun w => w (u45.2 136 rfl))
  have u47 : ¬ (barred s.h 136 13) := fun w => w.1 136 rfl u46
  have u48 : ¬ (bad s.v 82 200) := fun w => u1 (w.1 82 rfl)
  have u49 : ¬ (bad s.v 9 140) := fun w => u8 (w.2 136 rfl)
  have u50 : ¬ (bad s.v 82 140) := fun w => u14 (w.2 136 rfl)
  have u51 : bad s.v 9 200 := Classical.byContradiction (fun w => deduce31 s u46 u48 w u22 u49 u21 u50)
  have u52 : s.v 9 < s.v 200 := Classical.byContradiction (fun w => w (u51.1 9 rfl))
  have u53 : ¬ (bad s.v 200 13) := fun w => not_lt_of_ge (le_of_lt (w.2 9 rfl)) u52
  have u54 : s.v 9 < s.v 82 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u1) (not_lt.mp w)) u52)
  have u55 : ¬ (bad s.v 82 13) := fun w => not_lt_of_ge (le_of_lt (w.2 9 rfl)) u54
  have u56 : ¬ (barred s.h 136 82) := fun w => u0 (w.2 80 rfl)
  have u57 : s.v 13 < s.v 200 := Classical.byContradiction (fun w => deduce3 s w u15 u24 u47 u53 u11 u55 u48 u56)
  have u58 : s.v 13 < s.v 64 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u3) (not_lt.mp w)) u57)
  have u59 : ¬ (bad s.v 80 13) := fun w => not_lt_of_ge (le_of_lt (w.1 64 rfl)) u58
  have u60 : s.v 9 < s.v 64 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u3) (not_lt.mp w)) u52)
  have u61 : ¬ (s.v 64 < s.v 202) := fun w => u2 (lt_trans u60 w)
  have u62 : ¬ (bad s.v 80 202) := fun w => u61 (w.1 64 rfl)
  have u63 : ¬ (barred s.h 136 80) := fun w => w.1 136 rfl u46
  have u64 : ¬ (barred s.h 136 202) := fun w => u23 (w.2 200 rfl)
  have u65 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u66 : ¬ (bad s.v 202 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u65
  have u67 : ¬ (bad s.v 202 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u13
  have u68 : bad s.v 202 13 := Classical.byContradiction (fun w => discard (s.stay 5 0 0 2 rfl 2 (by decide)) u10 u11 u12 u59 u31 u62 u47 u63 u64 w u66 u67)
  exact not_lt_of_ge (le_of_lt (u68.1 200 rfl)) u57

theorem deduce149 (s : Obstruction) :
    (¬ (s.v 136 < s.v 201)) → (s.h 80) → (s.v 80 < s.v 137) → (¬ (s.v 128 < s.v 200)) → False := by
  intro u0 u1 u2 u3
  have u4 : ¬ (barred s.h 80 136) := fun w => w.1 80 rfl u1
  have u5 : ¬ (barred s.h 80 14) := fun w => w.1 80 rfl u1
  have u6 : ¬ (barred s.h 80 200) := fun w => w.1 80 rfl u1
  have u7 : ¬ (barred s.h 80 137) := fun w => w.1 80 rfl u1
  have u8 : ¬ (barred s.h 81 136) := fun w => w.1 80 rfl u1
  have u9 : ¬ (barred s.h 81 200) := fun w => w.1 80 rfl u1
  have u10 : ¬ (barred s.h 81 14) := fun w => w.1 80 rfl u1
  have u11 : ¬ (barred s.h 84 11) := fun w => w.1 80 rfl u1
  have u12 : s.v 80 < s.v 138 := Classical.byContradiction (fun w => deduce126 s u2 w)
  have u13 : ¬ (s.p = 1) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 w).2.1)) u12
  have u14 : s.p = 2 := Classical.byContradiction (fun w => w (Or.resolve_left s.down.1 u13))
  have u15 : ¬ (s.v 9 < s.v 136) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.2 u14).1)) w
  have u16 : ¬ (bad s.v 11 136) := fun w => u15 (w.1 9 rfl)
  have u17 : ¬ (bad s.v 136 200) := fun w => u3 (w.1 128 rfl)
  have u18 : ¬ (barred s.h 84 136) := fun w => w.1 80 rfl u1
  have u19 : ¬ (barred s.h 84 200) := fun w => w.1 80 rfl u1
  have u20 : ¬ (barred s.h 80 11) := fun w => w.1 80 rfl u1
  have u21 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u22 : ¬ (s.v 9 < s.v 80) := fun w => u15 (lt_trans w u21)
  have u23 : ¬ (bad s.v 11 80) := fun w => u22 (w.1 9 rfl)
  have u24 : ¬ (s.v 9 < s.v 204) := fun w => deduce90 s w
  have u25 : ¬ (bad s.v 11 204) := fun w => u24 (w.1 9 rfl)
  have u26 : ¬ (barred s.h 80 204) := fun w => w.1 80 rfl u1
  have u27 : ¬ (s.v 10 < s.v 136) := fun w => deduce41 s w u11 u16 u17 u18 u19 u4 u20 u23 u25 u26
  have u28 : ¬ (barred s.h 80 201) := fun w => w.1 80 rfl u1
  have u29 : ¬ (s.h 8) := fun w => deduce147 s w
  have u30 : ¬ (barred s.h 84 10) := fun w => u29 (w.2 8 rfl)
  have u31 : ¬ (barred s.h 84 137) := fun w => w.1 80 rfl u1
  have u32 : ¬ (barred s.h 80 9) := fun w => u29 (w.2 8 rfl)
  have u33 : ¬ (barred s.h 80 8) := fun w => u29 (w.2 8 rfl)
  have u34 : ¬ (barred s.h 84 9) := fun w => u29 (w.2 8 rfl)
  have u35 : ¬ (barred s.h 84 202) := fun w => w.1 80 rfl u1
  have u36 : ¬ (barred s.h 80 202) := fun w => w.1 80 rfl u1
  have u37 : ¬ (barred s.h 80 141) := fun w => w.1 80 rfl u1
  have u38 : ¬ (barred s.h 80 10) := fun w => u29 (w.2 8 rfl)
  have u39 : ¬ (barred s.h 80 206) := fun w => w.1 80 rfl u1
  have u40 : bad s.v 14 200 := Classical.byContradiction (fun w => deduce122 s u2 w u6 u5 u7 u8 u9 u3 u10 u4 u27 u28 u0 u30 u19 u31 u32 u15 u33 u34 u35 u18 u36 u37 u38 u26 u39)
  have u41 : s.v 14 < s.v 200 := Classical.byContradiction (fun w => w (u40.1 14 rfl))
  have u42 : ¬ (bad s.v 201 14) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u41
  have u43 : bad s.v 136 14 := Classical.byContradiction (fun w => deduce42 s u0 w u4 u5 u42 u28 u27)
  have u44 : s.v 14 < s.v 128 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u3) (not_lt.mp w)) u41)
  exact not_lt_of_ge (le_of_lt (u43.1 128 rfl)) u44

theorem deduce150 (s : Obstruction) :
    (s.h 80) → (s.v 80 < s.v 137) → (¬ (s.v 128 < s.v 200)) → False := by
  intro u0 u1 u2
  have u3 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u4 : s.v 136 < s.v 201 := Classical.byContradiction (fun w => deduce149 s w u0 u1 u2)
  have u5 : s.v 80 < s.v 201 := Classical.byContradiction (fun w => w (lt_trans u3 u4))
  have u6 : ¬ (barred s.h 84 11) := fun w => w.1 80 rfl u0
  have u7 : s.v 80 < s.v 138 := Classical.byContradiction (fun w => deduce126 s u1 w)
  have u8 : ¬ (s.p = 1) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 w).2.1)) u7
  have u9 : s.p = 2 := Classical.byContradiction (fun w => w (Or.resolve_left s.down.1 u8))
  have u10 : ¬ (s.v 9 < s.v 136) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.2 u9).1)) w
  have u11 : ¬ (bad s.v 11 136) := fun w => u10 (w.1 9 rfl)
  have u12 : ¬ (bad s.v 136 200) := fun w => u2 (w.1 128 rfl)
  have u13 : ¬ (barred s.h 84 136) := fun w => w.1 80 rfl u0
  have u14 : ¬ (barred s.h 84 200) := fun w => w.1 80 rfl u0
  have u15 : ¬ (barred s.h 80 136) := fun w => w.1 80 rfl u0
  have u16 : ¬ (barred s.h 80 11) := fun w => w.1 80 rfl u0
  have u17 : ¬ (s.v 9 < s.v 80) := fun w => u10 (lt_trans w u3)
  have u18 : ¬ (bad s.v 11 80) := fun w => u17 (w.1 9 rfl)
  have u19 : ¬ (s.v 9 < s.v 204) := fun w => deduce90 s w
  have u20 : ¬ (bad s.v 11 204) := fun w => u19 (w.1 9 rfl)
  have u21 : ¬ (barred s.h 80 204) := fun w => w.1 80 rfl u0
  have u22 : ¬ (s.v 10 < s.v 136) := fun w => deduce41 s w u6 u11 u12 u13 u14 u15 u16 u18 u20 u21
  have u23 : ¬ (bad s.v 10 136) := fun w => u22 (w.1 10 rfl)
  have u24 : ¬ (s.h 8) := fun w => deduce147 s w
  have u25 : ¬ (barred s.h 84 10) := fun w => u24 (w.2 8 rfl)
  have u26 : ¬ (s.v 10 < s.v 80) := fun w => u22 (lt_trans w u3)
  have u27 : ¬ (bad s.v 10 84) := fun w => u26 (w.2 80 rfl)
  have u28 : ¬ (bad s.v 10 80) := fun w => u26 (w.1 10 rfl)
  have u29 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u30 : ¬ (s.v 10 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u29) (not_lt.mp u22)) w
  have u31 : ¬ (bad s.v 10 205) := fun w => u30 (w.2 204 rfl)
  have u32 : ¬ (barred s.h 80 10) := fun w => u24 (w.2 8 rfl)
  have u33 : ¬ (barred s.h 80 205) := fun w => w.1 80 rfl u0
  have u34 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u35 : ¬ (bad s.v 136 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u34
  have u36 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u3
  have u37 : ¬ (bad s.v 136 205) := fun w => u29 (w.2 204 rfl)
  have u38 : ¬ (bad s.v 205 80) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u5
  have u39 : ¬ (bad s.v 205 136) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u4
  have u40 : bad s.v 205 10 := Classical.byContradiction (fun w => discard (s.stay 2 0 0 5 rfl 1 (by decide)) u28 u23 u31 u32 u15 u33 u35 u36 u37 w u38 u39)
  have u41 : ¬ (s.v 10 < s.v 201) := fun w => not_lt_of_ge (le_of_lt (u40.1 201 rfl)) w
  have u42 : ¬ (bad s.v 10 201) := fun w => u41 (w.1 10 rfl)
  have u43 : ¬ (barred s.h 84 201) := fun w => w.1 80 rfl u0
  have u44 : bad s.v 136 201 := Classical.byContradiction (fun w => deduce69 s u5 w u23 u13 u25 u27 u42 u43)
  have u45 : ¬ (bad s.v 10 137) := fun w => u22 (w.2 136 rfl)
  have u46 : ¬ (barred s.h 84 137) := fun w => w.1 80 rfl u0
  have u47 : ¬ (barred s.h 80 9) := fun w => u24 (w.2 8 rfl)
  have u48 : ¬ (barred s.h 80 8) := fun w => u24 (w.2 8 rfl)
  have u49 : ¬ (barred s.h 84 9) := fun w => u24 (w.2 8 rfl)
  have u50 : ¬ (barred s.h 84 202) := fun w => w.1 80 rfl u0
  have u51 : ¬ (barred s.h 80 202) := fun w => w.1 80 rfl u0
  have u52 : ¬ (barred s.h 80 141) := fun w => w.1 80 rfl u0
  have u53 : ¬ (barred s.h 80 200) := fun w => w.1 80 rfl u0
  have u54 : ¬ (barred s.h 80 137) := fun w => w.1 80 rfl u0
  have u55 : ¬ (bad s.v 10 204) := fun w => u30 (w.1 10 rfl)
  have u56 : ¬ (barred s.h 80 206) := fun w => w.1 80 rfl u0
  have u57 : bad s.v 10 200 := Classical.byContradiction (fun w => deduce100 s u1 u45 u25 u14 u46 w u27 u47 u10 u48 u49 u50 u13 u51 u15 u52 u28 u32 u53 u54 u21 u55 u56)
  have u58 : s.v 10 < s.v 200 := Classical.byContradiction (fun w => w (u57.1 10 rfl))
  have u59 : s.v 10 < s.v 128 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u2) (not_lt.mp w)) u58)
  have u60 : ¬ (s.v 128 < s.v 201) := fun w => u41 (lt_trans u59 w)
  exact u60 (u44.1 128 rfl)

theorem deduce151 (s : Obstruction) :
    (¬ (s.v 86 < s.v 200)) → (¬ (bad s.v 200 86)) → (¬ (bad s.v 9 200)) → (¬ (barred s.h 136 86)) → (¬ (bad s.v 9 86)) → False := by
  intro u0 u1 u2 u3 u4
  have u5 : s.v 80 < s.v 138 := Classical.byContradiction (fun w => deduce136 s w)
  have u6 : ¬ (s.p = 1) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 w).2.1)) u5
  have u7 : s.p = 2 := Classical.byContradiction (fun w => w (Or.resolve_left s.down.1 u6))
  have u8 : ¬ (s.v 9 < s.v 136) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.2 u7).1)) w
  have u9 : ¬ (bad s.v 9 136) := fun w => u8 (w.1 9 rfl)
  have u10 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u11 : s.v 8 < s.v 86 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp w)) u10)
  have u12 : ¬ (bad s.v 86 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u11
  have u13 : ¬ (s.v 82 < s.v 136) := fun w => deduce135 s w
  have u14 : ¬ (bad s.v 86 136) := fun w => u13 (w.1 82 rfl)
  have u15 : ¬ (bad s.v 86 200) := fun w => u0 (w.1 86 rfl)
  have u16 : ¬ (s.h 8) := fun w => deduce147 s w
  have u17 : ¬ (barred s.h 136 9) := fun w => u16 (w.2 8 rfl)
  have u18 : ¬ (bad s.v 200 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u10
  have u19 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u20 : ¬ (bad s.v 200 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u19
  have u21 : barred s.h 136 200 := Classical.byContradiction (fun w => discard (s.stay 1 6 0 0 rfl 2 (by decide)) u4 u9 u2 u12 u14 u15 u17 u3 w u18 u1 u20)
  have u22 : s.h 200 := Classical.byContradiction (fun w => w (u21.2 200 rfl))
  have u23 : ¬ (bad s.v 82 136) := fun w => u13 (w.1 82 rfl)
  have u24 : ¬ (barred s.h 204 9) := fun w => u16 (w.2 8 rfl)
  have u25 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u26 : s.v 8 < s.v 82 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u13) (not_lt.mp w)) u25)
  have u27 : ¬ (bad s.v 82 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u26
  have u28 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u29 : ¬ (s.v 9 < s.v 80) := fun w => u8 (lt_trans w u28)
  have u30 : ¬ (bad s.v 9 82) := fun w => u29 (w.2 80 rfl)
  exact deduce97 s u22 u23 u24 u9 u27 u30

theorem deduce152 (s : Obstruction) :
    (¬ (s.v 82 < s.v 201)) → (¬ (bad s.v 201 86)) → (¬ (bad s.v 8 136)) → (¬ (barred s.h 136 86)) → (¬ (barred s.h 136 201)) → (¬ (bad s.v 8 86)) → (¬ (s.v 0 < s.v 82)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : ¬ (s.v 0 < s.v 201) := fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp u6)) w
  have u8 : ¬ (bad s.v 8 201) := fun w => u7 (w.1 0 rfl)
  have u9 : ¬ (s.v 82 < s.v 136) := fun w => deduce135 s w
  have u10 : ¬ (bad s.v 86 136) := fun w => u9 (w.1 82 rfl)
  have u11 : ¬ (bad s.v 86 201) := fun w => u0 (w.1 82 rfl)
  have u12 : ¬ (s.h 8) := fun w => deduce147 s w
  have u13 : ¬ (barred s.h 136 8) := fun w => u12 (w.2 8 rfl)
  have u14 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u15 : ¬ (bad s.v 201 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u14
  have u16 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u17 : ¬ (bad s.v 201 136) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u16
  have u18 : bad s.v 86 8 := Classical.byContradiction (fun w => discard (s.stay 0 6 0 1 rfl 2 (by decide)) u5 u2 u8 w u10 u11 u13 u3 u4 u15 u1 u17)
  have u19 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u20 : s.v 8 < s.v 82 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u9) (not_lt.mp w)) u19)
  exact not_lt_of_ge (le_of_lt (u18.1 82 rfl)) u20

theorem deduce153 (s : Obstruction) :
    (¬ (s.h 80)) → (¬ (s.v 0 < s.v 200)) → (¬ (s.v 64 < s.v 200)) → False := by
  intro u0 u1 u2
  have u3 : s.v 80 < s.v 138 := Classical.byContradiction (fun w => deduce136 s w)
  have u4 : ¬ (s.p = 1) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 w).2.1)) u3
  have u5 : s.p = 2 := Classical.byContradiction (fun w => w (Or.resolve_left s.down.1 u4))
  have u6 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u7 : ¬ (barred s.h 136 82) := fun w => u0 (w.2 80 rfl)
  have u8 : ¬ (barred s.h 206 80) := fun w => u0 (w.2 80 rfl)
  have u9 : ¬ (barred s.h 204 82) := fun w => u0 (w.2 80 rfl)
  have u10 : ¬ (s.h 8) := fun w => deduce147 s w
  have u11 : ¬ (s.v 82 < s.v 136) := fun w => deduce135 s w
  have u12 : ¬ (s.v 9 < s.v 136) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.2 u5).1)) w
  have u13 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u14 : ¬ (s.v 9 < s.v 80) := fun w => u12 (lt_trans w u13)
  have u15 : ¬ (bad s.v 9 80) := fun w => u14 (w.1 9 rfl)
  have u16 : ¬ (bad s.v 136 204) := fun w => u6 (w.1 136 rfl)
  have u17 : ¬ (bad s.v 9 82) := fun w => u14 (w.2 80 rfl)
  have u18 : ¬ (s.v 9 < s.v 204) := fun w => deduce90 s w
  have u19 : ¬ (bad s.v 9 204) := fun w => u18 (w.1 9 rfl)
  have u20 : ¬ (bad s.v 82 136) := fun w => u11 (w.1 82 rfl)
  have u21 : ¬ (s.v 82 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u6) (not_lt.mp u11)) w
  have u22 : ¬ (bad s.v 82 204) := fun w => u21 (w.1 82 rfl)
  have u23 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u24 : s.v 8 < s.v 82 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u11) (not_lt.mp w)) u23)
  have u25 : ¬ (bad s.v 82 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u24
  have u26 : ¬ (bad s.v 9 136) := fun w => u12 (w.1 9 rfl)
  have u27 : ¬ (s.v 80 < s.v 204) := fun w => deduce1 s w u9 u16 u17 u19 u10 u20 u22 u25 u26
  have u28 : ¬ (bad s.v 80 206) := fun w => u27 (w.2 204 rfl)
  have u29 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u30 : ¬ (s.v 64 < s.v 136) := fun w => u2 (lt_trans w u29)
  have u31 : ¬ (bad s.v 80 136) := fun w => u30 (w.1 64 rfl)
  have u32 : ¬ (bad s.v 9 206) := fun w => u18 (w.2 204 rfl)
  have u33 : ¬ (barred s.h 136 9) := fun w => u10 (w.2 8 rfl)
  have u34 : ¬ (barred s.h 206 9) := fun w => u10 (w.2 8 rfl)
  have u35 : ¬ (barred s.h 204 9) := fun w => u10 (w.2 8 rfl)
  have u36 : ¬ (s.v 9 < s.v 202) := fun w => deduce9 s u12 u8 u15 u28 u31 u32 u33 u34 u19 u35 u9 u22 u20 u25 u17 w
  have u37 : s.v 82 < s.v 200 := Classical.byContradiction (fun w => deduce148 s u0 w u36 u2)
  have u38 : ¬ (bad s.v 200 86) := fun w => not_lt_of_ge (le_of_lt (w.2 82 rfl)) u37
  have u39 : ¬ (bad s.v 204 82) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u37
  have u40 : bad s.v 204 9 := Classical.byContradiction (fun w => deduce0 s u10 u9 u26 u16 u20 u22 u19 u25 u17 u7 u39 w)
  have u41 : ¬ (s.v 9 < s.v 200) := fun w => not_lt_of_ge (le_of_lt (u40.1 200 rfl)) w
  have u42 : ¬ (bad s.v 9 200) := fun w => u41 (w.1 9 rfl)
  have u43 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u44 : ¬ (bad s.v 80 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u43
  have u45 : ¬ (bad s.v 136 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u23
  have u46 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u13
  have u47 : ¬ (bad s.v 136 206) := fun w => u6 (w.2 204 rfl)
  have u48 : barred s.h 206 136 := Classical.byContradiction (fun w => discard (s.stay 1 0 0 6 rfl 3 (by decide)) u15 u26 u32 u44 u31 u28 u45 u46 u47 u34 u8 w)
  have u49 : s.h 136 := Classical.byContradiction (fun w => w (u48.2 136 rfl))
  have u50 : ¬ (barred s.h 136 86) := fun w => w.1 136 rfl u49
  have u51 : ¬ (s.v 9 < s.v 82) := fun w => u41 (lt_trans w u37)
  have u52 : ¬ (bad s.v 9 86) := fun w => u51 (w.2 82 rfl)
  have u53 : s.v 86 < s.v 200 := Classical.byContradiction (fun w => deduce151 s w u38 u42 u50 u52)
  have u54 : ¬ (bad s.v 201 86) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u53
  have u55 : ¬ (s.v 0 < s.v 136) := fun w => u1 (lt_trans w u29)
  have u56 : ¬ (bad s.v 8 136) := fun w => u55 (w.1 0 rfl)
  have u57 : ¬ (barred s.h 136 201) := fun w => w.1 136 rfl u49
  have u58 : ¬ (s.v 0 < s.v 86) := fun w => u1 (lt_trans w u53)
  have u59 : ¬ (bad s.v 8 86) := fun w => u58 (w.1 0 rfl)
  have u60 : ¬ (s.v 0 < s.v 82) := fun w => u1 (lt_trans w u37)
  have u61 : s.v 82 < s.v 201 := Classical.byContradiction (fun w => deduce152 s w u54 u56 u50 u57 u59 u60)
  have u62 : s.v 136 < s.v 201 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u11)) u61)
  have u63 : ¬ (bad s.v 205 136) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u62
  have u64 : ¬ (s.h 204) := fun w => deduce77 s w u34 u32 u15 u28 u26
  have u65 : ¬ (barred s.h 136 205) := fun w => u64 (w.2 204 rfl)
  have u66 : ¬ (bad s.v 82 205) := fun w => u21 (w.2 204 rfl)
  have u67 : s.v 80 < s.v 201 := Classical.byContradiction (fun w => w (lt_trans u13 u62))
  have u68 : s.v 8 < s.v 201 := Classical.byContradiction (fun w => w (lt_trans u43 u67))
  have u69 : ¬ (bad s.v 205 8) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u68
  have u70 : ¬ (bad s.v 205 82) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u61
  have u71 : ¬ (s.v 8 < s.v 204) := fun w => not_lt_of_ge (le_of_lt (u40.2 8 rfl)) w
  have u72 : ¬ (bad s.v 8 205) := fun w => u71 (w.2 204 rfl)
  exact deduce5 s u5 u6 u7 u8 u1 u9 u10 u63 u65 u66 u69 u70 u72 u2

theorem deduce154 (s : Obstruction) :
    (s.v 139 < s.v 200) → (¬ (barred s.h 80 139)) → (¬ (barred s.h 80 204)) → (¬ (s.v 0 < s.v 200)) → False := by
  intro u0 u1 u2 u3
  have u4 : s.v 80 < s.v 138 := Classical.byContradiction (fun w => deduce136 s w)
  have u5 : ¬ (bad s.v 8 80) := fun w => deduce88 s w
  have u6 : ¬ (s.v 0 < s.v 139) := fun w => u3 (lt_trans w u0)
  have u7 : ¬ (bad s.v 8 139) := fun w => u6 (w.1 0 rfl)
  have u8 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u9 : ¬ (s.v 0 < s.v 136) := fun w => u3 (lt_trans w u8)
  have u10 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u11 : ¬ (s.v 0 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u10) (not_lt.mp u9)) w
  have u12 : ¬ (bad s.v 8 204) := fun w => u11 (w.1 0 rfl)
  have u13 : ¬ (s.h 8) := fun w => deduce139 s u0 w
  have u14 : ¬ (barred s.h 80 8) := fun w => u13 (w.2 8 rfl)
  have u15 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u16 : s.v 8 < s.v 138 := Classical.byContradiction (fun w => w (lt_trans u15 u4))
  have u17 : ¬ (bad s.v 139 8) := fun w => not_lt_of_ge (le_of_lt (w.1 138 rfl)) u16
  have u18 : ¬ (bad s.v 139 80) := fun w => not_lt_of_ge (le_of_lt (w.1 138 rfl)) u4
  have u19 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u20 : ¬ (bad s.v 204 8) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u19
  have u21 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u22 : ¬ (bad s.v 204 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u21
  have u23 : ¬ (bad s.v 204 139) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u0
  have u24 : bad s.v 139 204 := Classical.byContradiction (fun w => discard (s.stay 0 0 3 4 rfl 1 (by decide)) u5 u7 u12 u14 u1 u2 u17 u18 w u20 u22 u23)
  have u25 : s.v 138 < s.v 204 := Classical.byContradiction (fun w => w (u24.1 138 rfl))
  have u26 : ¬ (s.p = 1) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 w).2.1)) u4
  have u27 : s.p = 2 := Classical.byContradiction (fun w => w (Or.resolve_left s.down.1 u26))
  have u28 : ¬ (s.v 9 < s.v 136) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.2 u27).1)) w
  have u29 : ¬ (bad s.v 9 136) := fun w => u28 (w.1 9 rfl)
  have u30 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u31 : ¬ (s.v 9 < s.v 80) := fun w => u28 (lt_trans w u30)
  have u32 : ¬ (bad s.v 9 82) := fun w => u31 (w.2 80 rfl)
  have u33 : ¬ (s.v 9 < s.v 204) := fun w => deduce90 s w
  have u34 : ¬ (bad s.v 9 204) := fun w => u33 (w.1 9 rfl)
  have u35 : ¬ (s.v 80 < s.v 204) := fun w => deduce58 s w u29 u32 u34
  exact u35 (lt_trans u4 u25)

theorem deduce155 (s : Obstruction) :
    (¬ (s.v 138 < s.v 200)) → (¬ (barred s.h 80 138)) → (¬ (bad s.v 13 200)) → (¬ (bad s.v 13 138)) → (¬ (barred s.h 80 200)) → (¬ (barred s.h 80 13)) → (¬ (barred s.h 84 200)) → (¬ (barred s.h 84 138)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7
  have u8 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u9 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u10 : s.v 80 < s.v 138 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp w)) u9)
  have u11 : ¬ (s.p = 1) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 w).2.1)) u10
  have u12 : s.p = 2 := Classical.byContradiction (fun w => w (Or.resolve_left s.down.1 u11))
  have u13 : ¬ (s.v 9 < s.v 136) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.2 u12).1)) w
  have u14 : ¬ (s.v 9 < s.v 80) := fun w => u13 (lt_trans w u8)
  have u15 : ¬ (bad s.v 13 80) := fun w => u14 (w.1 9 rfl)
  have u16 : ¬ (bad s.v 9 84) := fun w => u14 (w.2 80 rfl)
  have u17 : ¬ (bad s.v 9 138) := fun w => u13 (w.2 136 rfl)
  have u18 : ¬ (s.h 8) := fun w => deduce147 s w
  have u19 : ¬ (barred s.h 84 9) := fun w => u18 (w.2 8 rfl)
  have u20 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u21 : s.v 8 < s.v 138 := Classical.byContradiction (fun w => w (lt_trans u20 u10))
  have u22 : ¬ (bad s.v 138 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u21
  have u23 : ¬ (bad s.v 138 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u10
  have u24 : ¬ (bad s.v 138 200) := fun w => u0 (w.1 138 rfl)
  have u25 : s.v 8 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.1 (lt_trans s.base.2.1 s.base.2.2)))
  have u26 : ¬ (bad s.v 200 9) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u25
  have u27 : ¬ (bad s.v 200 84) := fun w => not_lt_of_ge (le_of_lt (w.2 80 rfl)) u9
  have u28 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u29 : ¬ (bad s.v 200 138) := fun w => not_lt_of_ge (le_of_lt (w.2 136 rfl)) u28
  have u30 : bad s.v 9 200 := Classical.byContradiction (fun w => discard (s.stay 1 4 2 0 rfl 1 (by decide)) u16 u17 w u19 u7 u6 u22 u23 u24 u26 u27 u29)
  have u31 : s.v 9 < s.v 200 := Classical.byContradiction (fun w => w (u30.1 9 rfl))
  have u32 : s.v 9 < s.v 138 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u0) (not_lt.mp w)) u31)
  have u33 : ¬ (bad s.v 138 13) := fun w => not_lt_of_ge (le_of_lt (w.2 9 rfl)) u32
  have u34 : ¬ (bad s.v 138 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u8
  have u35 : ¬ (bad s.v 200 13) := fun w => not_lt_of_ge (le_of_lt (w.2 9 rfl)) u31
  have u36 : ¬ (bad s.v 200 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u9
  exact discard (s.stay 5 0 2 0 rfl 1 (by decide)) u15 u3 u2 u5 u1 u4 u33 u34 u24 u35 u36 u29

theorem deduce156 (s : Obstruction) :
    (s.v 136 < s.v 201) → (¬ (barred s.h 84 201)) → (¬ (bad s.v 10 136)) → (¬ (bad s.v 10 84)) → (¬ (barred s.h 84 136)) → (s.v 12 < s.v 128) → (¬ (barred s.h 80 136)) → (¬ (barred s.h 80 205)) → (¬ (bad s.v 10 80)) → (¬ (bad s.v 10 205)) → (¬ (barred s.h 80 203)) → (¬ (bad s.v 12 136)) → (¬ (bad s.v 12 80)) → (¬ (bad s.v 136 203)) → (¬ (bad s.v 12 203)) → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
  have u15 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u16 : s.v 80 < s.v 201 := Classical.byContradiction (fun w => w (lt_trans u15 u0))
  have u17 : ¬ (s.h 8) := fun w => deduce147 s w
  have u18 : ¬ (barred s.h 80 12) := fun w => u17 (w.2 8 rfl)
  have u19 : s.v 8 < s.v 136 := Classical.byContradiction (fun w => w (lt_trans s.base.1 s.base.2.1))
  have u20 : ¬ (bad s.v 136 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u19
  have u21 : ¬ (bad s.v 136 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u15
  have u22 : ¬ (bad s.v 203 80) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u16
  have u23 : ¬ (bad s.v 203 136) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u0
  have u24 : bad s.v 203 12 := Classical.byContradiction (fun w => discard (s.stay 4 0 0 3 rfl 1 (by decide)) u12 u11 u14 u18 u6 u10 u20 u21 u13 w u22 u23)
  have u25 : ¬ (s.v 12 < s.v 201) := fun w => not_lt_of_ge (le_of_lt (u24.1 201 rfl)) w
  have u26 : ¬ (s.v 128 < s.v 201) := fun w => u25 (lt_trans u5 w)
  have u27 : ¬ (bad s.v 136 201) := fun w => u26 (w.1 128 rfl)
  have u28 : ¬ (barred s.h 84 10) := fun w => u17 (w.2 8 rfl)
  have u29 : ¬ (barred s.h 80 10) := fun w => u17 (w.2 8 rfl)
  have u30 : ¬ (bad s.v 136 10) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u19
  have u31 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u32 : ¬ (bad s.v 136 205) := fun w => u31 (w.2 204 rfl)
  have u33 : ¬ (bad s.v 205 80) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u16
  have u34 : ¬ (bad s.v 205 136) := fun w => not_lt_of_ge (le_of_lt (w.1 201 rfl)) u0
  have u35 : bad s.v 205 10 := Classical.byContradiction (fun w => discard (s.stay 2 0 0 5 rfl 1 (by decide)) u8 u2 u9 u29 u6 u7 u30 u21 u32 w u33 u34)
  have u36 : ¬ (s.v 10 < s.v 201) := fun w => not_lt_of_ge (le_of_lt (u35.1 201 rfl)) w
  have u37 : ¬ (bad s.v 10 201) := fun w => u36 (w.1 10 rfl)
  exact deduce69 s u16 u27 u2 u4 u28 u3 u37 u1

theorem deduce157 (s : Obstruction) :
    (s.q = 3) → False := by
  intro u0
  have u1 : s.v 80 < s.v 136 := Classical.byContradiction (fun w => w (s.base.2.1))
  have u2 : ¬ (bad s.v 136 200) := fun w => deduce129 s w
  have u3 : s.v 80 < s.v 138 := Classical.byContradiction (fun w => deduce136 s w)
  have u4 : ¬ (s.p = 1) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.1 w).2.1)) u3
  have u5 : s.p = 2 := Classical.byContradiction (fun w => w (Or.resolve_left s.down.1 u4))
  have u6 : ¬ (s.v 9 < s.v 136) := fun w => not_lt_of_ge (le_of_lt ((s.down.2.2 u5).1)) w
  have u7 : ¬ (bad s.v 13 136) := fun w => u6 (w.1 9 rfl)
  have u8 : ¬ (s.v 0 < s.v 200) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.2 u0).1)) w
  have u9 : ¬ (s.v 64 < s.v 200) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.2 u0).2.1)) w
  have u10 : s.h 80 := Classical.byContradiction (fun w => deduce153 s w u8 u9)
  have u11 : ¬ (barred s.h 82 13) := fun w => w.1 80 rfl u10
  have u12 : ¬ (barred s.h 82 136) := fun w => w.1 80 rfl u10
  have u13 : ¬ (barred s.h 82 200) := fun w => w.1 80 rfl u10
  have u14 : ¬ (barred s.h 80 202) := fun w => w.1 80 rfl u10
  have u15 : ¬ (s.v 128 < s.v 200) := fun w => not_lt_of_ge (le_of_lt ((s.up.2.2.2.2 u0).2.2)) w
  have u16 : ¬ (s.v 80 < s.v 137) := fun w => deduce150 s u10 w u15
  have u17 : s.v 80 < s.v 200 := Classical.byContradiction (fun w => w (lt_trans s.base.2.1 s.base.2.2))
  have u18 : s.v 137 < s.v 200 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp w) (not_lt.mp u16)) u17)
  have u19 : ¬ (s.v 0 < s.v 137) := fun w => u8 (lt_trans w u18)
  have u20 : ¬ (bad s.v 8 137) := fun w => u19 (w.1 0 rfl)
  have u21 : ¬ (barred s.h 80 137) := fun w => w.1 80 rfl u10
  have u22 : ¬ (barred s.h 80 206) := fun w => w.1 80 rfl u10
  have u23 : ¬ (s.h 8) := fun w => deduce147 s w
  have u24 : ¬ (barred s.h 80 8) := fun w => u23 (w.2 8 rfl)
  have u25 : ¬ (barred s.h 80 9) := fun w => u23 (w.2 8 rfl)
  have u26 : ¬ (barred s.h 80 136) := fun w => w.1 80 rfl u10
  have u27 : ¬ (s.v 9 < s.v 80) := fun w => u6 (lt_trans w u1)
  have u28 : ¬ (bad s.v 9 80) := fun w => u27 (w.1 9 rfl)
  have u29 : ¬ (bad s.v 9 136) := fun w => u6 (w.1 9 rfl)
  have u30 : ¬ (s.v 136 < s.v 202) := fun w => deduce99 s w u20 u21 u22 u24 u25 u26 u28 u29 u16
  have u31 : ¬ (s.v 9 < s.v 202) := fun w => not_lt_of_ge (le_trans (not_lt.mp u30) (not_lt.mp u6)) w
  have u32 : ¬ (bad s.v 13 202) := fun w => u31 (w.1 9 rfl)
  have u33 : ¬ (bad s.v 136 202) := fun w => u30 (w.1 136 rfl)
  have u34 : ¬ (bad s.v 13 80) := fun w => u27 (w.1 9 rfl)
  have u35 : ¬ (barred s.h 80 13) := fun w => w.1 80 rfl u10
  have u36 : ¬ (s.v 12 < s.v 136) := fun w => deduce67 s w u2 u7 u11 u12 u13 u14 u32 u33 u34 u26 u35
  have u37 : ¬ (s.v 12 < s.v 80) := fun w => u36 (lt_trans w u1)
  have u38 : ¬ (barred s.h 84 201) := fun w => w.1 80 rfl u10
  have u39 : ¬ (barred s.h 84 11) := fun w => w.1 80 rfl u10
  have u40 : ¬ (bad s.v 11 136) := fun w => u6 (w.1 9 rfl)
  have u41 : ¬ (barred s.h 84 136) := fun w => w.1 80 rfl u10
  have u42 : ¬ (barred s.h 84 200) := fun w => w.1 80 rfl u10
  have u43 : ¬ (barred s.h 80 11) := fun w => w.1 80 rfl u10
  have u44 : ¬ (bad s.v 11 80) := fun w => u27 (w.1 9 rfl)
  have u45 : ¬ (s.v 9 < s.v 204) := fun w => deduce90 s w
  have u46 : ¬ (bad s.v 11 204) := fun w => u45 (w.1 9 rfl)
  have u47 : ¬ (barred s.h 80 204) := fun w => w.1 80 rfl u10
  have u48 : ¬ (s.v 10 < s.v 136) := fun w => deduce41 s w u39 u40 u2 u41 u42 u26 u43 u44 u46 u47
  have u49 : ¬ (bad s.v 10 136) := fun w => u48 (w.1 10 rfl)
  have u50 : ¬ (s.v 10 < s.v 80) := fun w => u48 (lt_trans w u1)
  have u51 : ¬ (bad s.v 10 84) := fun w => u50 (w.2 80 rfl)
  have u52 : ¬ (barred s.h 80 139) := fun w => w.1 80 rfl u10
  have u53 : ¬ (s.v 139 < s.v 200) := fun w => deduce154 s w u52 u47 u8
  have u54 : ¬ (bad s.v 139 80) := fun w => not_lt_of_ge (le_of_lt (w.1 138 rfl)) u3
  have u55 : ¬ (barred s.h 80 200) := fun w => w.1 80 rfl u10
  have u56 : ¬ (bad s.v 12 80) := fun w => u37 (w.1 12 rfl)
  have u57 : ¬ (s.v 12 < s.v 137) := fun w => not_lt_of_ge (le_trans (not_lt.mp u16) (not_lt.mp u37)) w
  have u58 : ¬ (bad s.v 12 139) := fun w => u57 (w.2 137 rfl)
  have u59 : ¬ (barred s.h 80 12) := fun w => u23 (w.2 8 rfl)
  have u60 : ¬ (barred s.h 80 138) := fun w => w.1 80 rfl u10
  have u61 : ¬ (s.v 13 < s.v 200) := fun w => deduce119 s w u33 u14 u32 u7 u34 u26 u35 u15
  have u62 : ¬ (bad s.v 13 200) := fun w => u61 (w.1 13 rfl)
  have u63 : s.v 136 < s.v 200 := Classical.byContradiction (fun w => w (s.base.2.2))
  have u64 : ¬ (s.v 13 < s.v 136) := fun w => u61 (lt_trans w u63)
  have u65 : ¬ (bad s.v 13 138) := fun w => u64 (w.2 136 rfl)
  have u66 : ¬ (barred s.h 84 138) := fun w => w.1 80 rfl u10
  have u67 : s.v 138 < s.v 200 := Classical.byContradiction (fun w => deduce155 s w u60 u62 u65 u55 u35 u42 u66)
  have u68 : ¬ (bad s.v 200 139) := fun w => not_lt_of_ge (le_of_lt (w.2 138 rfl)) u67
  have u69 : bad s.v 12 200 := Classical.byContradiction (fun w => deduce36 s u53 w u54 u55 u52 u56 u58 u59 u68)
  have u70 : s.v 12 < s.v 200 := Classical.byContradiction (fun w => w (u69.1 12 rfl))
  have u71 : s.v 12 < s.v 128 := Classical.byContradiction (fun w => not_lt_of_ge (le_trans (not_lt.mp u15) (not_lt.mp w)) u70)
  have u72 : ¬ (barred s.h 80 205) := fun w => w.1 80 rfl u10
  have u73 : ¬ (bad s.v 10 80) := fun w => u50 (w.1 10 rfl)
  have u74 : ¬ (s.v 136 < s.v 204) := fun w => deduce6 s w
  have u75 : ¬ (s.v 10 < s.v 204) := fun w => not_lt_of_ge (le_trans (not_lt.mp u74) (not_lt.mp u48)) w
  have u76 : ¬ (bad s.v 10 205) := fun w => u75 (w.2 204 rfl)
  have u77 : ¬ (barred s.h 80 203) := fun w => w.1 80 rfl u10
  have u78 : ¬ (bad s.v 12 136) := fun w => u36 (w.1 12 rfl)
  have u79 : ¬ (bad s.v 136 203) := fun w => u30 (w.2 202 rfl)
  have u80 : ¬ (s.v 12 < s.v 202) := fun w => not_lt_of_ge (le_trans (not_lt.mp u30) (not_lt.mp u36)) w
  have u81 : ¬ (bad s.v 12 203) := fun w => u80 (w.2 202 rfl)
  have u82 : ¬ (s.v 136 < s.v 201) := fun w => deduce156 s w u38 u49 u51 u41 u71 u26 u72 u73 u76 u77 u78 u56 u79 u81
  have u83 : ¬ (bad s.v 136 201) := fun w => u82 (w.1 136 rfl)
  have u84 : ¬ (barred s.h 84 10) := fun w => u23 (w.2 8 rfl)
  have u85 : ¬ (s.v 10 < s.v 201) := fun w => not_lt_of_ge (le_trans (not_lt.mp u82) (not_lt.mp u48)) w
  have u86 : ¬ (bad s.v 10 201) := fun w => u85 (w.1 10 rfl)
  have u87 : ¬ (s.v 80 < s.v 201) := fun w => deduce69 s w u83 u49 u41 u84 u51 u86 u38
  have u88 : ¬ (bad s.v 12 138) := fun w => u36 (w.2 136 rfl)
  have u89 : ¬ (barred s.h 80 201) := fun w => w.1 80 rfl u10
  have u90 : s.v 8 < s.v 80 := Classical.byContradiction (fun w => w (s.base.1))
  have u91 : s.v 8 < s.v 138 := Classical.byContradiction (fun w => w (lt_trans u90 u3))
  have u92 : ¬ (bad s.v 138 12) := fun w => not_lt_of_ge (le_of_lt (w.2 8 rfl)) u91
  have u93 : ¬ (bad s.v 138 80) := fun w => not_lt_of_ge (le_of_lt (w.1 136 rfl)) u1
  have u94 : ¬ (bad s.v 138 201) := fun w => u82 (w.1 136 rfl)
  have u95 : ¬ (bad s.v 201 12) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u70
  have u96 : ¬ (bad s.v 201 80) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u17
  have u97 : ¬ (bad s.v 201 138) := fun w => not_lt_of_ge (le_of_lt (w.1 200 rfl)) u67
  have u98 : bad s.v 12 201 := Classical.byContradiction (fun w => discard (s.stay 4 0 2 1 rfl 1 (by decide)) u56 u88 w u59 u60 u89 u92 u93 u94 u95 u96 u97)
  have u99 : s.v 12 < s.v 201 := Classical.byContradiction (fun w => w (u98.1 12 rfl))
  exact not_lt_of_ge (le_trans (not_lt.mp u87) (not_lt.mp u37)) u99

theorem impossible (s : Obstruction) : False := by
  have u0 : ¬ (s.v 82 < s.v 136) := fun w => deduce135 s w
  have u1 : ¬ (s.q = 3) := fun w => deduce157 s w
  have u2 : ¬ (s.v 81 < s.v 136) := fun w => deduce131 s u0 w u1
  exact deduce134 s u2 u1

end EfPivot
open EfPivot

theorem ef1_four_pivot_propagation (v : ℕ → ℝ) (h : ℕ → Prop) (q p : ℕ)
    (sep : ∀ i j : ℕ, i / 64 ≠ j / 64 → v i ≠ v j)
    (base : plane v) (up : upper v q) (down : lower v p)
    (stay : closed v h 80 200) (move : q = 0 → closed v h 64 216) :
    spread v := by
  by_contra miss
  exact EfPivot.impossible ⟨v,h,q,p,sep,base,up,down,stay,move,miss⟩
