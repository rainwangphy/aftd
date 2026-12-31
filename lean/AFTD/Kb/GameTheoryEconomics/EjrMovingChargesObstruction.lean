import AFTD.Prelude

/-!
# ejr_moving_charges_obstruction

Topic: social_choice   Node: a447d4c3ae52

Provenance: original. Related work: IN-3681, OP-22. Experiments 96476, 96479 and 96484 led to the four deadlines of 96485. This is an abstract relaxation of the two-ballot-type reserve problem ejr_pair_reserves. It does not assume one common voter distribution and is not an EJR counterexample. Compare arXiv:2007.01795 §7.1 Q2.

For the six vertices and six pools in EJRMoves, there exist positive integer denominators d,r for pair and singleton demands, and allocations of nonnegative integer charges to the vertices at sizes 0 through 13 satisfying EJRMoves.charges. The sum fits the remaining budget at each size, every singleton demand is covered by its vertex, and every pair demand is covered by the sum at its two endpoints and dominates their singleton demands up to capacity. Each demand is the floor of size divided by its own denominator, capped by supply. Among sizes 1,2,4,9, dropping any one size allows nondecreasing pool counts meeting all remaining tests EJRMoves.serves, yet no nondecreasing pool counts meet all four. Serves tests the budget, capacities, singletons and the maximum endpoint hit count for pairs. The remaining budget at k removes the capped quotas for three additional isolated vertices of denominators 4,6,9 and capacities 2,1,1.
-/

namespace EJRMoves
abbrev Six := Fin 6 → ℕ
abbrev Time := Fin 4
def tick : Time → ℕ := ![1,2,4,9]
def budget (k : ℕ) := k - (min 2 (k/4) + min 1 (k/6) + min 1 (k/9))
def cap : Six := ![1,1,1,1,2,3]
def total (x : Six) := x 0+x 1+x 2+x 3+x 4+x 5
def pairs : Fin 6 → Fin 6 × Fin 6 := ![(0,3),(2,3),(2,5),(0,4),(1,2),(1,3)]
def hits (x : Six) : Six := ![x 0+x 3,x 4+x 5,x 1+x 2+x 4,x 0+x 1+x 5,x 3,x 2]
def a (d : Six) (k : ℕ) (j : Fin 6) := min (cap j) (k/d j)
def b (r : Six) (k : ℕ) (j : Fin 6) := min (hits cap j) (k/r j)
def charges (d r : Six) (u : Fin 14 → Six) : Prop :=
  ∀ k : Fin 14, total (u k) ≤ budget k.val ∧ ∀ j,
    b r k.val j ≤ u k j ∧
    a d k.val j ≤ u k (pairs j).1 + u k (pairs j).2 ∧
    min (cap j) (max (b r k.val (pairs j).1) (b r k.val (pairs j).2)) ≤ a d k.val j
def serves (d r : Six) (x : Time → Six) (t : Time) : Prop :=
  total (x t) ≤ budget (tick t) ∧ ∀ j, x t j ≤ cap j ∧
    b r (tick t) j ≤ hits (x t) j ∧
    a d (tick t) j ≤ max (hits (x t) (pairs j).1) (hits (x t) (pairs j).2)
def inc (x : Time → Six) : Prop := ∀ t u, t ≤ u → ∀ j, x t j ≤ x u j
def D : Six := ![1,1,2,2,2,3]
def R : Six := ![30,4,30,30,9,9]
def prices (k : Fin 14) : Six :=
  if k.val = 0 then ![0,0,0,0,0,0] else
  if k.val = 1 then ![0,0,0,1,0,0] else
  if k.val = 2 then ![1,0,1,0,0,0] else
  if k.val < 6 then ![1,1,1,0,0,0] else
  if k.val < 9 then ![1,2,1,0,0,0] else
  if k.val < 12 then ![0,2,0,1,1,1] else ![0,3,0,1,1,1]
def leave : Time → Time → Six := ![
  ![![0,0,0,0,0,0],![0,0,0,1,1,0],![0,0,0,1,1,1],![0,0,1,1,2,1]],
  ![![0,0,0,0,0,1],![0,0,0,0,0,1],![0,0,0,1,1,1],![0,0,1,1,2,1]],
  ![![0,1,0,0,0,0],![0,1,0,1,0,0],![0,1,0,1,0,0],![0,1,1,1,0,2]],
  ![![1,0,0,0,0,0],![1,0,0,0,1,0],![1,0,1,0,1,0],![1,0,1,0,1,0]]]

lemma paid : charges D R prices := by unfold charges; decide +kernel
lemma three : ∀ i, inc (leave i) ∧ ∀ t, t ≠ i → serves D R (leave i) t := by
  unfold inc serves
  decide +kernel

lemma forced (x : Time → Six) (m : inc x) (s : ∀ t, serves D R x t) : False := by
  have e : 1 ≤ x 0 0+x 0 3 ∨ 1 ≤ x 0 0+x 0 1+x 0 5 :=
    le_max_iff.mp ((s 0).2 0).2.2
  have f : 1 ≤ x 0 1+x 0 2+x 0 4 ∨ 1 ≤ x 0 0+x 0 1+x 0 5 :=
    le_max_iff.mp ((s 0).2 1).2.2
  have h : total (x 0) ≤ 1 := (s 0).1
  have i : 1 ≤ x 1 1+x 1 2+x 1 4 ∨ 1 ≤ x 1 2 := le_max_iff.mp ((s 1).2 2).2.2
  have j : 1 ≤ x 1 0+x 1 3 ∨ 1 ≤ x 1 3 := le_max_iff.mp ((s 1).2 3).2.2
  have k : total (x 1) ≤ 2 := (s 1).1
  have l : 1 ≤ x 2 4+x 2 5 := ((s 2).2 1).2.1
  have o : 2 ≤ x 2 4+x 2 5 ∨ 2 ≤ x 2 1+x 2 2+x 2 4 :=
    le_max_iff.mp ((s 2).2 4).2.2
  have p : total (x 2) ≤ 3 := (s 2).1
  have q : 1 ≤ x 3 3 := ((s 3).2 4).2.1
  have r : 1 ≤ x 3 2 := ((s 3).2 5).2.1
  have t : 3 ≤ x 3 4+x 3 5 ∨ 3 ≤ x 3 0+x 3 1+x 3 5 :=
    le_max_iff.mp ((s 3).2 5).2.2
  have u : total (x 3) ≤ 5 := (s 3).1
  unfold total at h k p u
  have v := m 0 1 (by decide) 5
  have w := m 0 3 (by decide) 0
  have y := m 0 3 (by decide) 1
  have z := m 1 2 (by decide) 0
  have z' := m 1 2 (by decide) 3
  have a := m 2 3 (by decide) 4
  have z1 := m 1 2 (by decide) 1
  have z2 := m 1 2 (by decide) 2
  have z4 := m 1 2 (by decide) 4
  omega
end EJRMoves

open EJRMoves

theorem ejr_moving_charges_obstruction :
    ∃ (d r : Six) (u : Fin 14 → Six), (∀ i, 0 < d i ∧ 0 < r i) ∧ charges d r u ∧
      (∀ i, ∃ x, inc x ∧ ∀ t, t ≠ i → serves d r x t) ∧
      ¬ ∃ x, inc x ∧ ∀ t, serves d r x t := by
  refine ⟨D,R,prices,by decide,paid,fun i => ⟨leave i,three i⟩,?_⟩
  rintro ⟨x,m,s⟩
  exact forced x m s
