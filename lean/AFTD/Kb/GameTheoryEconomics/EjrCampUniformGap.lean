import AFTD.Prelude

/-!
# ejr_camp_uniform_gap

Topic: social_choice   Node: c9536c08a358

Provenance: helper lemma. IN-3637. OP-22, arXiv:2007.01795 §7.1 Question 2. All-prefix approval rankings by recursive voter partitions. The two adjacent sizes of arXiv:2302.01989 Proposition 8 and the single-size Droop-EJR+ guarantee in arXiv:2508.00811 Theorem 1 do not require one ranking at every size. The general question remains open in arXiv:2612.35194 pp. 2 and 19.

Use the eight scalar claim inequalities in EJRCampLoad.good for weights 16,17,17,1 and multiplicities 16h,8h,22h,22h on BC, AD, AB, AC. An exact early choice at size 24h can have maximum uniformly shared load 528h in units of 1/1122. With a nested choice meeting the claims at size 34h, early load must be at least 529h for partial choices and 13266h/25 for exact choices. The first bound is attained for every positive h and the second for every positive multiple of 50.
-/

namespace EJRCampLoad

-- Multiplicities on BC, AD, AB and AC in that order.
structure Counts where
  x : ℕ
  y : ℕ
  z : ℕ
  w : ℕ

def size (u : Counts) := u.x + u.y + u.z + u.w

def inside (u v : Counts) :=
  u.x ≤ v.x ∧ u.y ≤ v.y ∧ u.z ≤ v.z ∧ u.w ≤ v.w

-- The four single-type and four two-type claims at k in the scaled profile.
def good (h k : ℕ) (u : Counts) :=
  let a := u.y+u.z+u.w
  let b := u.x+u.z
  let c := u.x+u.w
  let d := u.y
  inside u ⟨16*h,8*h,22*h,22*h⟩ ∧ size u ≤ k ∧
  min (k*16/51) (52*h) ≤ a ∧ min (k*17/51) (38*h) ≤ b ∧
  min (k*17/51) (38*h) ≤ c ∧ min (k/51) (8*h) ≤ d ∧
  min (k*34/51) (16*h) ≤ max b c ∧ min (k*17/51) (8*h) ≤ max a d ∧
  min (k*33/51) (22*h) ≤ max a b ∧ min (k*33/51) (22*h) ≤ max a c

-- 1122 times maximum individual cost when all supporters split evenly.
def load (u : Counts) :=
  max (66*u.y + 34*(u.z+u.w)) (max (33*u.x + 34*u.z) (33*u.x + 34*u.w))

lemma lower {h : ℕ} {u v : Counts} (before : good h (24*h) u)
    (after : good h (34*h) v) (inc : inside u v) :
    529*h ≤ load u ∧ (size u = 24*h → 13266*h ≤ 25 * load u) := by
  obtain ⟨_,_,_,_,_,_,bc,ad,_,_⟩ := before
  obtain ⟨cap,sz,_,_,_,_,_,_,ab,ac⟩ := after
  have bound : u.x ≤ 12*h ∨ u.y ≤ 6*h := by
    dsimp only [inside] at inc cap
    unfold size at sz
    omega
  have first : 16*h ≤ u.x+u.z ∨ 16*h ≤ u.x+u.w := by omega
  have second : 8*h ≤ u.y+u.z+u.w := by omega
  clear bc ad ab ac cap sz inc
  unfold load size
  omega

end EJRCampLoad
open EJRCampLoad

theorem ejr_camp_uniform_gap (h : ℕ) (pos : 0 < h) :
    (∃ u, good h (24*h) u ∧ size u = 24*h ∧ load u = 528*h) ∧
    (∀ u v, good h (24*h) u → good h (34*h) v → inside u v →
      529*h ≤ load u ∧ (size u = 24*h → 13266*h ≤ 25 * load u)) ∧
    (∃ u v, good h (24*h) u ∧ good h (34*h) v ∧ inside u v ∧
      size v = 34*h ∧ load u = 529*h) ∧
    (∃ u v, good (50*h) (24*(50*h)) u ∧ good (50*h) (34*(50*h)) v ∧ inside u v ∧
      size u = 24*(50*h) ∧ size v = 34*(50*h) ∧ 25 * load u = 13266*(50*h)) := by
  refine ⟨⟨⟨16*h,8*h,0,0⟩,?_⟩,fun _ _ a b c => lower a b c,
    ⟨⟨15*h,6*h,h,h⟩,⟨16*h,6*h,6*h,6*h⟩,?_⟩,
    ⟨⟨702*h,300*h,99*h,99*h⟩,⟨800*h,300*h,300*h,300*h⟩,?_⟩⟩
  all_goals
    dsimp only [good,inside,size,load]
    repeat' first | constructor | omega
