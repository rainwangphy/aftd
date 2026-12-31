import AFTD.Prelude
import AFTD.Kb.Tcs.V

/-!
# ejr_live_pair_overrun

Topic: social_choice   Node: ce36040ee95e

Provenance: helper lemma. IN-3699, OP-22. All-prefix approval rankings, arXiv:2007.01795 §7.1 Question 2. Exact pair purchase criterion in ejr_ranking_iff_shared. Experiments 96969, 96971–96973, 97108–97109, 97111–97112.

Use the EJRLiveStars profile of 11,260 voters in 80 nonempty ballot types. There are 24 indexed rows with two candidates shared by the H and B types of that row. Join each triple of B types to its own U by three candidates per edge. Join each pair of H types to its own X by three per edge. Join each X to its own Y by two candidates and pair the Y types with one per pair. Type weights for H, B, U, X, Y are 201, 101, 200, 100, 101. There are 222 candidates in these pools. A hit is one selected incident candidate. Start empty. Each step chooses a pair with a missed level r between one and its capacity, having already met every strictly earlier pair deadline s divided by the two type weights added together. Both endpoints have fewer than r hits. Choose an endpoint with r−1 hits and purchase one copy of any incident pair of at least the same mass as the missed pair. For any such reachable count vector respecting capacities and meeting every pair level due by size 113 (at time 113/11260), the number of purchases is at least 114. Ties can be resolved arbitrarily.
-/

open Finset
namespace EJRLiveStars

abbrev L := Fin 2 × Fin 2 × Fin 2
abbrev I := Fin 3 × L
abbrev J := Fin 3 × Fin 2 × Fin 2
abbrev K := Fin 3 × Fin 2

def hub (i : I) : J := (i.1, i.2.2)
def arm (j : J) (b : Fin 2) : I := (j.1, b, j.2)
def line (j : J) : K := (j.1, j.2.1)

inductive V where
  | H (i : I) | B (i : I) | U (a : L) | X (j : J) | Y (j : J)
  deriving DecidableEq

inductive Pool where
  | hb (i : I) | bu (i : I) | hx (i : I) | yx (j : J) | yy (a : K)
  deriving DecidableEq

open V Pool

def weight : V → ℕ
  | H _ => 201
  | B _ | Y _ => 101
  | U _ => 200
  | X _ => 100

def totalWeight : ℕ :=
  24 * (201 + 101) + 8 * 200 + 12 * (100 + 101)

def first : Pool → V
  | hb i | hx i => H i
  | bu i => B i
  | yx j => Y j
  | yy k => Y (k.1, k.2, 0)

def second : Pool → V
  | hb i => B i
  | bu i => U i.2
  | hx i => X (hub i)
  | yx j => X j
  | yy k => Y (k.1, k.2, 1)

def rate (e : Pool) := weight (first e) + weight (second e)

def cap : Pool → ℕ
  | hb _ | yx _ => 2
  | bu _ | hx _ => 3
  | yy _ => 1

abbrev Row := Pool → ℕ

def marks (x : Row) : V → ℕ
  | H i => x (hb i) + x (hx i)
  | B i => x (hb i) + x (bu i)
  | U a => x (bu (0, a)) + x (bu (1, a)) + x (bu (2, a))
  | X j => x (yx j) + x (hx (arm j 0)) + x (hx (arm j 1))
  | Y j => x (yy (line j)) + x (yx j)

def cost (x : Row) :=
  (∑ i, x (hb i)) + (∑ k, x (yy k)) + (∑ a, marks x (U a)) + ∑ j, marks x (X j)

def covered (x : Row) (e : Pool) (r : ℕ) :=
  r ≤ marks x (first e) ∨ r ≤ marks x (second e)

def due (x : Row) (k : ℕ) : Prop :=
  ∀ e, covered x e (min (cap e) (k * rate e / totalWeight))

def touches (e : Pool) (v : V) := v = first e ∨ v = second e

structure Buy (x : Row) (f e : Pool) (r : ℕ) (v : V) : Prop where
  limit : ∀ g, x g ≤ cap g
  level : 1 ≤ r ∧ r ≤ cap e
  prior : ∀ g s, 1 ≤ s → s ≤ cap g → s * rate e < r * rate g → covered x g s
  missed : ¬ covered x e r
  inside : touches e v
  lead : r ≤ marks x v + 1
  shares : touches f v
  heavy : rate e ≤ rate f

def raise (x : Row) (f : Pool) : Row := fun g => x g + if g = f then 1 else 0

inductive Reach : Row → Prop where
  | zero : Reach (fun _ => 0)
  | more {x f e r v} : Reach x → Buy x f e r v → Reach (raise x f)

def ready (x : Row) : Pool → Prop
  | hb _ | yy _ => True
  | bu i => 2 ≤ x (hb i)
  | hx i => 2 ≤ x (hb i) ∧ 1 ≤ x (yx (hub i))
  | yx j => 1 ≤ x (yy (line j))

def Safe (x : Row) := ∀ f, 0 < x f → ready x f

variable {x : Row} {e f : Pool} {r : ℕ} {v : V}

lemma root (a : Safe x) (i : I) (d : r ≤ 2) (c : covered x (hb i) r) : r ≤ x (hb i) := by
  have m : 0 < x (hx i) → 2 ≤ x (hb i) := fun h => (a _ h).1
  have n : 0 < x (bu i) → 2 ≤ x (hb i) := a (bu i)
  simp only [covered, first, second, marks] at c
  omega

lemma centre (a : Safe x) (k : K) (c : covered x (yy k) 1) : 1 ≤ x (yy k) := by
  have m : 0 < x (yx (k.1,k.2,0)) → 1 ≤ x (yy k) := a _
  have n : 0 < x (yx (k.1,k.2,1)) → 1 ≤ x (yy k) := a _
  simp only [covered, first, second, marks, line, Prod.mk.eta] at c
  omega

lemma startX (a : Safe x) (j : J) (h : 1 ≤ marks x (X j)) : 1 ≤ x (yx j) := by
  have m : 0 < x (hx (arm j 0)) → 1 ≤ x (yx j) := fun p => (a _ p).2
  have n : 0 < x (hx (arm j 1)) → 1 ≤ x (yx j) := fun p => (a _ p).2
  simp only [marks] at h
  omega

lemma spoke (a : Safe x) (b : ∀ g, x g ≤ cap g) (j : J) (c : covered x (yx j) 2) :
    1 ≤ x (yx j) := by
  have m : x (yy (line j)) ≤ 1 := b _
  rcases c with h|h
  · change 2 ≤ x (yy (line j)) + x (yx j) at h
    omega
  exact startX a _ (le_trans (by decide : 1 ≤ 2) h)

lemma mature (a : Safe x) (b : Buy x f e r v) (m : rate e = 301) (d : 3 ≤ r) :
    ready x f := by
  have roots (i : I) : 2 ≤ x (hb i) := by
    apply root a i le_rfl
    apply b.prior _ _ (by decide) (by simp [cap])
    rw [m]; change 2 * 301 < r * 302; omega
  have centres (k : K) : 1 ≤ x (yy k) := by
    apply centre a
    apply b.prior _ _ (by decide) (by simp [cap])
    rw [m]; change 1 * 301 < r * 202; omega
  have spokes (j : J) : 1 ≤ x (yx j) := by
    apply spoke a b.limit
    apply b.prior _ _ (by decide) (by simp [cap])
    rw [m]; change 2 * 301 < r * 201; omega
  cases f with
  | hb _ | yy _ => trivial
  | hx i => exact ⟨roots i, spokes _⟩
  | bu i => exact roots i
  | yx j => exact centres _

lemma third (a : Safe x) (b : Buy x f e r v) (m : rate e = 301) (i : I)
    (s : first e = H i ∨ first e = B i) : 3 ≤ r := by
  by_contra! h
  have c := b.prior (hb i) r b.level.1 (by change r ≤ 2; omega) (by
    rw [m]
    exact Nat.mul_lt_mul_of_pos_left (by decide : 301 < 302) b.level.1)
  have z := root a i (by omega) c
  apply b.missed
  left
  rcases s with p|p <;> rw [p, marks] <;> omega

lemma ystep {j : J} (a : Safe x) (b : Buy x f (yx j) r v) : ready x f := by
  have y (k : K) : 1 ≤ x (yy k) := by
    apply centre a
    apply b.prior _ _ (by decide) (by simp [cap])
    have z := b.level.1
    change 1 * 201 < r * 202
    omega
  have t : 2 ≤ r := by
    have z := y (line j)
    by_contra! h
    exact b.missed (Or.inl (show r ≤ x (yy (line j)) + x (yx j) by omega))
  have roots (i : I) : 2 ≤ x (hb i) := by
    apply root a i le_rfl
    apply b.prior _ _ (by decide) (by simp [cap])
    change 2 * 201 < r * 302
    omega
  cases f with
  | hb _ | yy _ => trivial
  | bu i => exact roots i
  | yx k => exact y _
  | hx i =>
    refine ⟨roots i,startX a _ ?_⟩
    have l := b.lead
    have p := b.inside
    have q := b.shares
    simp only [touches, first, second] at p q
    rcases q with h|h
    · rw [h] at p
      simp at p
    rw [h] at l
    omega

lemma can (a : Safe x) (b : Buy x f e r v) : ready x f := by
  cases e with
  | bu i => exact mature a b rfl (third a b rfl i (Or.inr rfl))
  | hx i => exact mature a b rfl (third a b rfl i (Or.inl rfl))
  | yx j => exact ystep a b
  | hb i =>
    have h := b.heavy
    cases f <;> simp [ready, rate, weight, first, second] at h ⊢
  | yy k =>
    have p := b.inside
    have q := b.shares
    have h := b.heavy
    rcases p with rfl | rfl <;> cases f <;>
      simp [touches, first, second, rate, weight, ready] at h q ⊢

lemma stable (h : Reach x) : Safe x := by
  induction h with
  | zero => intro f p; simp at p
  | @more x f e r v _ b ih =>
    intro g p
    have t : ready x g := by
      by_cases l : g = f
      · rw [l]; exact can ih b
      apply ih
      simpa [raise,l] using p
    cases g <;> simp only [ready,raise] at t ⊢ <;> first | trivial | omega

lemma population : totalWeight = 11260 := rfl

lemma finalClaims (d : due x 113) (g : Pool) : covered x g (cap g) := by
  have r := d g
  rw [population, min_eq_left (show cap g ≤ 113 * rate g / 11260 by
    cases g <;> simp only [cap, rate, first, second, weight] <;> decide)] at r
  exact r

lemma leafCount (b : ∀ g, x g ≤ cap g) (c : ∀ g, covered x g (cap g)) (k : L) :
    3 ≤ marks x (U k) := by
  by_contra! low
  have arms (i : Fin 3) : 1 ≤ x (bu (i,k)) := by
    have m : x (hb (i,k)) ≤ 2 := b _
    have z : 3 ≤ x (hb (i,k)) + x (bu (i,k)) ∨ 3 ≤ marks x (U k) := c (bu (i,k))
    omega
  have a0 := arms 0
  have a1 := arms 1
  have a2 := arms 2
  rw [marks] at low
  omega

lemma hubCount (a : Safe x) (b : ∀ g, x g ≤ cap g) (c : ∀ g, covered x g (cap g)) (j : J) :
    3 ≤ marks x (X j) := by
  by_contra! low
  have p := spoke a b j (c (yx j))
  have arms (i : Fin 2) : 1 ≤ x (hx (arm j i)) := by
    have m : x (hb (arm j i)) ≤ 2 := b _
    have z : 3 ≤ x (hb (arm j i)) + x (hx (arm j i)) ∨ 3 ≤ marks x (X j) := c (hx (arm j i))
    omega
  have a0 := arms 0
  have a1 := arms 1
  rw [marks] at low
  omega

end EJRLiveStars
open EJRLiveStars EJRLiveStars.Pool EJRLiveStars.V

theorem ejr_live_pair_overrun (x : Row) (h : Reach x) (b : ∀ g, x g ≤ cap g)
    (d : due x 113) : 114 ≤ cost x := by
  have a := stable h
  have c := finalClaims d
  have m : (∑ _i : I, 2) ≤ ∑ i, x (hb i) :=
    sum_le_sum fun i _ => root a i le_rfl (c (hb i))
  have n : (∑ _k : K, 1) ≤ ∑ k, x (yy k) :=
    sum_le_sum fun k _ => centre a k (c (yy k))
  have p : (∑ _k : L, 3) ≤ ∑ k, marks x (U k) :=
    sum_le_sum fun k _ => leafCount b c k
  have q : (∑ _j : J, 3) ≤ ∑ j, marks x (X j) :=
    sum_le_sum fun j _ => hubCount a b c j
  have z := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add m n) p) q
  simpa [cost, I, K, J, L, Fintype.card_prod] using z
