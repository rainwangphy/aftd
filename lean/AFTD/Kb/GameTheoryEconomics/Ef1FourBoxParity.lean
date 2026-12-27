import AFTD.Prelude

/-!
# ef1_four_box_parity

Topic: fair_division   Node: 20b140832215

Provenance: helper lemma. Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. Parity argument for three cuts acting on two pairs of slots. Compare the topological approach to one deletion per side in https://arxiv.org/abs/2608.04340.

Color each cell of a three-dimensional cubical grid with four slots, with m positive unit steps per axis. Across the outer pair of opposite faces exchange the two pairs of slots and transpose the two remaining coordinates. Across each inner pair of faces exchange just the two slots of its row. Summed over all unit cubes, the number of vertex-edge-square flags on their boundaries bearing exactly colors zero, one and two is odd.
-/

namespace EfBox

open Finset
set_option maxHeartbeats 2500000

abbrev Bit := ZMod 2
abbrev Col := Fin 4
abbrev Tick := ℕ × Bool
abbrev Paint := Tick → Tick → Tick → Col
abbrev Field (α : Type) := Tick → Tick → Tick → α
abbrev Triple (α : Type) := α → α → α → Bit
abbrev Grid := ℕ → ℕ → ℕ → Bit

/-- The point at index i, and the open interval from i to i+1. -/
def pt (i : ℕ) : Tick := (i, false)
def bar (i : ℕ) : Tick := (i, true)

def outer : Col → Col := ![2,3,0,1]
def first : Col → Col := ![1,0,2,3]
def second : Col → Col := ![0,1,3,2]

/-- The two inner coordinates are exchanged when the outer coordinate
passes to its opposite face. Each inner crossing flips just its own pair. -/
structure Boundary (m : ℕ) (f : Paint) : Prop where
  row : ∀ v w, f (pt m) v w = outer (f (pt 0) w v)
  left : ∀ u w, f u (pt m) w = first (f u (pt 0) w)
  right : ∀ u v, f u v (pt m) = second (f u v (pt 0))

def hit (a b c : Col) : Bit :=
  if a ≠ 3 ∧ b ≠ 3 ∧ c ≠ 3 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 else 0

def full (a b c d : Col) : Bit :=
  if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then 1 else 0

lemma twice (a : Bit) : a + a = 0 := by
  rw [← two_mul, show (2 : Bit) = 0 by decide, zero_mul]

lemma full_faces : ∀ a b c d : Col,
    full a b c d = hit b c d + hit a c d + hit a b d + hit a b c := by
  decide +kernel

lemma full_map (σ : Col → Col) (inj : Function.Injective σ) (a b c d : Col) :
    full (σ a) (σ b) (σ c) (σ d) = full a b c d := by
  simp only [full, ne_eq, inj.eq_iff]

variable {α : Type}

/-- The two flags over a fixed side of a square. -/
def edge (T : Triple α) (a s b p : α) : Bit := T a s p + T b s p

/-- Sum over all eight flags vertex < edge < square.
The corner labels are in binary order, followed by the sides at
fixed first coordinate and the sides at fixed second coordinate. -/
def panel (T : Triple α) (a b c d l r t u p : α) : Bit :=
  (edge T a l b p + edge T c r d p) + (edge T a t c p + edge T b u d p)

def square (T : Triple α) (f : Tick → Tick → α) (i j : ℕ) : Bit :=
  panel T (f (pt i) (pt j)) (f (pt i) (pt (j+1)))
    (f (pt (i+1)) (pt j)) (f (pt (i+1)) (pt (j+1)))
    (f (pt i) (bar j)) (f (pt (i+1)) (bar j))
    (f (bar i) (pt j)) (f (bar i) (pt (j+1))) (f (bar i) (bar j))

def wallU (T : Triple α) (f : Field α) (i j k : ℕ) : Bit :=
  square T (f (pt i)) j k
def wallV (T : Triple α) (f : Field α) (i j k : ℕ) : Bit :=
  square T (fun x z => f x (pt j) z) i k
def wallW (T : Triple α) (f : Field α) (i j k : ℕ) : Bit :=
  square T (fun x y => f x y (pt k)) i j

def du (h : Grid) (i j k : ℕ) : Bit := h i j k + h (i+1) j k
def dv (h : Grid) (i j k : ℕ) : Bit := h i j k + h i (j+1) k
def dw (h : Grid) (i j k : ℕ) : Bit := h i j k + h i j (k+1)

def shell (T : Triple α) (f : Field α) (i j k : ℕ) : Bit :=
  du (wallU T f) i j k + dv (wallV T f) i j k + dw (wallW T f) i j k

/-- Parity of flags on the boundary of one unit cube carrying colors 0,1,2. -/
def degree (f : Paint) : Grid := shell hit f

def volume (m : ℕ) (h : Grid) : Bit :=
  ∑ i ∈ range m, ∑ j ∈ range m, ∑ k ∈ range m, h i j k

lemma edge_add (R S : Triple α) (a s b p : α) :
    edge (fun x y z => R x y z + S x y z) a s b p =
      edge R a s b p + edge S a s b p := by
  unfold edge
  exact add_add_add_comm _ _ _ _

lemma square_add (R S : Triple α) (f : Tick → Tick → α) (i j : ℕ) :
    square (fun x y z => R x y z + S x y z) f i j =
      square R f i j + square S f i j := by
  simp only [square, panel, edge_add]
  abel

lemma shell_add (R S : Triple α) (f : Field α) (i j k : ℕ) :
    shell (fun x y z => R x y z + S x y z) f i j k =
      shell R f i j k + shell S f i j k := by
  simp only [shell, du, dv, dw, wallU, wallV, wallW, square_add]
  abel

def cobound (G : α → α → Bit) (a b c : α) : Bit := G a b + G a c + G b c

def side (G : α → α → Bit) (a s b : α) : Bit := G a s + G b s

lemma edge_cobound (G : α → α → Bit) (a s b p : α) :
    edge (cobound G) a s b p = side G a s b + (G a p + G b p) := by
  calc
    _ = side G a s b + (G a p + G b p) + (G s p + G s p) := by
      unfold edge cobound side
      abel
    _ = _ := by rw [twice, add_zero]

lemma panel_cobound (G : α → α → Bit) (a b c d l r t u p : α) :
    panel (cobound G) a b c d l r t u p =
      (side G a l b + side G c r d) + (side G a t c + side G b u d) := by
  let B := G a p + G b p + G c p + G d p
  calc
    _ = (side G a l b + side G c r d) + (side G a t c + side G b u d) + (B + B) := by
      simp only [panel, edge_cobound, B]
      abel
    _ = _ := by rw [twice, add_zero]

/-- Each side belongs to two faces. -/
lemma shell_cobound (G : α → α → Bit) (f : Field α) (i j k : ℕ) :
    shell (cobound G) f i j k = 0 := by
  let x (a b : ℕ) := side G (f (pt i) (pt a) (pt b))
    (f (bar i) (pt a) (pt b)) (f (pt (i+1)) (pt a) (pt b))
  let y (a b : ℕ) := side G (f (pt a) (pt j) (pt b))
    (f (pt a) (bar j) (pt b)) (f (pt a) (pt (j+1)) (pt b))
  let z (a b : ℕ) := side G (f (pt a) (pt b) (pt k))
    (f (pt a) (pt b) (bar k)) (f (pt a) (pt b) (pt (k+1)))
  let around (t : ℕ → ℕ → Bit) (a b : ℕ) :=
    t a b + t (a+1) b + t a (b+1) + t (a+1) (b+1)
  let B := around x j k + around y i k + around z i j
  calc
    _ = B + B := by
      simp only [shell, du, dv, dw, wallU, wallV, wallW, square, panel_cobound,
        B, around, x, y, z]
      abel
    _ = 0 := twice _

abbrev Duo := Col × Col

def join (f g : Paint) : Field Duo := fun u v w => (f u v w, g u v w)

def bridge (a b : Duo) : Bit := hit a.1 a.2 b.2 + hit a.1 b.1 b.2

/-- The three tetrahedra triangulating the prism between two colored triangles. -/
def prism (a b c : Duo) : Bit :=
  full a.1 a.2 b.2 c.2 + full a.1 b.1 b.2 c.2 + full a.1 b.1 c.1 c.2

lemma prism_faces (a b c : Duo) :
    hit a.1 b.1 c.1 + hit a.2 b.2 c.2 = prism a b c + cobound bridge a b c := by
  let B := hit a.1 b.2 c.2 + hit a.1 b.1 c.2 + cobound bridge a b c
  symm
  calc
    _ = hit a.1 b.1 c.1 + hit a.2 b.2 c.2 + (B + B) := by
      simp only [prism, full_faces, B, cobound, bridge]
      abel
    _ = _ := by rw [twice, add_zero]

lemma compare_cube (f g : Paint) (i j k : ℕ) :
    degree f i j k + degree g i j k = shell prism (join f g) i j k := by
  let L : Triple Duo := fun a b c => hit a.1 b.1 c.1
  let R : Triple Duo := fun a b c => hit a.2 b.2 c.2
  change shell L (join f g) i j k + shell R (join f g) i j k = _
  have key : (fun a b c => L a b c + R a b c) =
      (fun a b c => prism a b c + cobound bridge a b c) := by
    funext a b c
    exact prism_faces a b c
  rw [← shell_add, key, shell_add, shell_cobound, add_zero]

lemma square_transpose (T : Triple α) (f : Tick → Tick → α) (i j : ℕ) :
    square T (fun x y => f y x) i j = square T f j i := by
  unfold square panel
  exact add_comm _ _

def relabel (σ : Col → Col) (a : Duo) : Duo := (σ a.1, σ a.2)

lemma prism_map (σ : Col → Col) (inj : Function.Injective σ) (a b c : Duo) :
    prism (relabel σ a) (relabel σ b) (relabel σ c) = prism a b c := by
  simp only [prism, relabel, full_map σ inj]

lemma square_map (σ : Col → Col) (inj : Function.Injective σ)
    (f : Tick → Tick → Duo) (i j : ℕ) :
    square prism (fun x y => relabel σ (f x y)) i j = square prism f i j := by
  simp only [square, panel, edge, prism_map σ inj]

lemma flip_outer : Function.Injective outer := by
  exact (show ∀ a b : Col, outer a = outer b → a = b by decide)
lemma flip_first : Function.Injective first := by
  exact (show ∀ a b : Col, first a = first b → a = b by decide)
lemma flip_second : Function.Injective second := by
  exact (show ∀ a b : Col, second a = second b → a = b by decide)

lemma wall_outer {m : ℕ} {f g : Paint} (hf : Boundary m f) (hg : Boundary m g)
    (j k : ℕ) : wallU prism (join f g) m j k = wallU prism (join f g) 0 k j := by
  have h : join f g (pt m) = (fun v w => relabel outer (join f g (pt 0) w v)) := by
    funext v w
    simp only [join, relabel, hf.row, hg.row]
  unfold wallU
  rw [h]
  exact (square_map outer flip_outer (fun v w => join f g (pt 0) w v) j k).trans
    (square_transpose prism (join f g (pt 0)) j k)

lemma wall_left {m : ℕ} {f g : Paint} (hf : Boundary m f) (hg : Boundary m g)
    (i k : ℕ) : wallV prism (join f g) i m k = wallV prism (join f g) i 0 k := by
  have h : (fun u w => join f g u (pt m) w) =
      (fun u w => relabel first (join f g u (pt 0) w)) := by
    funext u w
    simp only [join, relabel, hf.left, hg.left]
  unfold wallV
  rw [h]
  exact square_map first flip_first (fun u w => join f g u (pt 0) w) i k

lemma wall_right {m : ℕ} {f g : Paint} (hf : Boundary m f) (hg : Boundary m g)
    (i j : ℕ) : wallW prism (join f g) i j m = wallW prism (join f g) i j 0 := by
  have h : (fun u v => join f g u v (pt m)) =
      (fun u v => relabel second (join f g u v (pt 0))) := by
    funext u v
    simp only [join, relabel, hf.right, hg.right]
  unfold wallW
  rw [h]
  exact square_map second flip_second (fun u v => join f g u v (pt 0)) i j

lemma telescope (m : ℕ) (h : ℕ → Bit) :
    ∑ i ∈ range m, (h i + h (i+1)) = h 0 + h m := by
  induction m with
  | zero => simp [twice]
  | succ m ih =>
    rw [sum_range_succ, ih, ← add_assoc, add_assoc (h 0) (h m) (h m), twice, add_zero]

lemma volume_add (m : ℕ) (f g : Grid) :
    volume m (fun i j k => f i j k + g i j k) = volume m f + volume m g := by
  simp only [volume, sum_add_distrib]

lemma volume_du (m : ℕ) (h : Grid) :
    volume m (du h) = ∑ j ∈ range m, ∑ k ∈ range m, (h 0 j k + h m j k) := by
  unfold volume
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  exact telescope m (fun i => h i j k)

lemma volume_dv (m : ℕ) (h : Grid) :
    volume m (dv h) = ∑ i ∈ range m, ∑ k ∈ range m, (h i 0 k + h i m k) := by
  unfold volume
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  exact telescope m (fun j => h i j k)

lemma volume_dw (m : ℕ) (h : Grid) :
    volume m (dw h) = ∑ i ∈ range m, ∑ j ∈ range m, (h i j 0 + h i j m) := by
  unfold volume
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  exact telescope m (fun k => h i j k)

lemma volume_shell (m : ℕ) (T : Triple α) (f : Field α) :
    volume m (shell T f) =
      volume m (du (wallU T f)) + volume m (dv (wallV T f)) + volume m (dw (wallW T f)) := by
  simp only [volume, shell, sum_add_distrib]

lemma prism_zero {m : ℕ} {f g : Paint} (hf : Boundary m f) (hg : Boundary m g) :
    volume m (shell prism (join f g)) = 0 := by
  rw [volume_shell, volume_du, volume_dv, volume_dw]
  simp only [wall_outer hf hg, wall_left hf hg, wall_right hf hg, twice, sum_const_zero,
    add_zero, sum_add_distrib]
  rw [sum_comm]
  exact twice _

lemma parity_eq {m : ℕ} {f g : Paint} (hf : Boundary m f) (hg : Boundary m g) :
    volume m (degree f) = volume m (degree g) := by
  have e : volume m (degree f) + volume m (degree g) = 0 := by
    rw [← volume_add]
    simp only [compare_cube]
    exact prism_zero hf hg
  exact add_right_cancel (e.trans (twice _).symm)

/-- A reference coloring records the lower endpoint of each cell. -/
def sample (m : ℕ) (u v w : Tick) : Col :=
  if u.1 = m then (if w.1 = m then 3 else 2)
  else (if v.1 = m then 1 else 0)

lemma sample_glue {m : ℕ} (hm : 0 < m) : Boundary m (sample m) := by
  have ne : 0 ≠ m := ne_of_lt hm
  constructor
  · intro v w
    by_cases e : w.1 = m <;> simp only [sample, pt, ne, e, if_true, if_false] <;> rfl
  · intro u w
    by_cases p : u.1 = m <;> by_cases e : w.1 = m <;>
      simp only [sample, pt, ne, p, e, if_true, if_false] <;> rfl
  · intro u v
    by_cases p : u.1 = m <;> by_cases e : v.1 = m <;>
      simp only [sample, pt, ne, p, e, if_true, if_false] <;> rfl

def quad (a b c d : Col) : Bit := hit d c a + hit d b a

lemma lower_panel (a b c d : Col) : panel hit a b c d a c a b a = quad a b c d := by
  simp [panel, edge, quad, hit]

lemma square_lower (h : ℕ → ℕ → Col) (i j : ℕ) :
    square hit (fun x y => h x.1 y.1) i j =
      quad (h i j) (h i (j+1)) (h (i+1) j) (h (i+1) (j+1)) :=
  lower_panel _ _ _ _

def corner (m i j k : ℕ) : Col := sample m (pt i) (pt j) (pt k)

lemma ref_u (m i j k : ℕ) : wallU hit (sample m) i j k =
    quad (corner m i j k) (corner m i j (k+1))
      (corner m i (j+1) k) (corner m i (j+1) (k+1)) :=
  square_lower (fun a b => corner m i a b) j k

lemma ref_v (m i j k : ℕ) : wallV hit (sample m) i j k =
    quad (corner m i j k) (corner m i j (k+1))
      (corner m (i+1) j k) (corner m (i+1) j (k+1)) :=
  square_lower (fun a b => corner m a j b) i k

lemma ref_w (m i j k : ℕ) : wallW hit (sample m) i j k =
    quad (corner m i j k) (corner m i (j+1) k)
      (corner m (i+1) j k) (corner m (i+1) (j+1) k) :=
  square_lower (fun a b => corner m a b k) i j

lemma ref_degree {m i j k : ℕ} (hi : i < m) (hj : j < m) (hk : k < m) :
    degree (sample m) i j k =
      if i+1 = m then (if j+1 = m then (if k+1 = m then 1 else 0) else 0) else 0 := by
  simp only [degree, shell, du, dv, dw, ref_u, ref_v, ref_w, corner, sample, pt,
    ne_of_lt hi, ne_of_lt hj, ne_of_lt hk, if_false]
  by_cases a : i+1 = m <;> by_cases b : j+1 = m <;> by_cases c : k+1 = m <;>
    simp only [a,b,c,eq_self_iff_true,if_true,if_false] <;> decide +kernel

lemma ref_total {m : ℕ} (hm : 0 < m) :
    volume m (degree (sample m)) = 1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  unfold volume
  rw [sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self n))]
  · rw [sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self n))]
    · rw [sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self n))]
      · simp [ref_degree (Nat.lt_succ_self n) (Nat.lt_succ_self n) (Nat.lt_succ_self n)]
      intro k hk ne
      simp [ref_degree (Nat.lt_succ_self n) (Nat.lt_succ_self n) (mem_range.mp hk), ne]
    intro j hj ne
    apply sum_eq_zero
    intro k hk
    simp [ref_degree (Nat.lt_succ_self n) (mem_range.mp hj) (mem_range.mp hk), ne]
  intro i hi ne
  apply sum_eq_zero
  intro j hj
  apply sum_eq_zero
  intro k hk
  simp [ref_degree (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hk), ne]

end EfBox

theorem ef1_four_box_parity {m : ℕ} (hm : 0 < m) (f : EfBox.Paint)
    (hf : EfBox.Boundary m f) : EfBox.volume m (EfBox.degree f) = 1 := by
  exact (EfBox.parity_eq hf (EfBox.sample_glue hm)).trans (EfBox.ref_total hm)
