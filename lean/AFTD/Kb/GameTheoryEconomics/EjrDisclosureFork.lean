import AFTD.Prelude

/-!
# ejr_disclosure_fork

Topic: social_choice   Node: a41f3e9c0377

Provenance: helper lemma. OP-22, IN-3737. Deferred shared purchases for arXiv:2007.01795, Question 2. The integer-size question has full information. Compare the stronger efficiency condition of arXiv:2612.35194 and the hidden-label model of ejr_cycle_online_threshold. See experiments 97618 and 97639.

Use eleven voter types in order 0 to 10, with weights 180,180,220,190,210,190,220,179,149,21,51. Each candidate gives one hit to each endpoint of its pair. The cycle 01,12,23,34,45,56,60 has counts 1,2,1,2,2,1,2. Case true adds one candidate on each of 07,17,48. Case false instead adds one on each of (7,9),(8,10). Other counts are zero. The count vectors list the seven cycle edges in this order then the five optional pairs in this order. Pair mass is the sum of endpoint weights. Say a count vector meets rate r in a case if it stays within capacities, buys nothing on pairs of mass less than r, and for each pair at least one endpoint has as many hits as the floor of the pair mass divided by r capped at the pair capacity. Suppose x≤y≤a and y≤b coordinatewise, with x,y,a meeting rates 410,360,359 in case true and b meeting rate 200 in case false. Then 359 times the cost of a or 200 times the cost of b strictly exceeds 1790, where cost sums the counts.
-/

namespace EJRDisclosureFork

abbrev Counts := Fin 12 → ℕ

def weight : Fin 11 → ℕ := ![180,180,220,190,210,190,220,179,149,21,51]

def left : Fin 12 → Fin 11 := ![0,1,2,3,4,5,6,0,1,4,7,8]
def right : Fin 12 → Fin 11 := ![1,2,3,4,5,6,0,7,7,8,9,10]

def mass (i : Fin 12) := weight (left i) + weight (right i)

def cap (early : Bool) : Counts :=
  if early then ![1,2,1,2,2,1,2,1,1,1,0,0] else ![1,2,1,2,2,1,2,0,0,0,1,1]

def hit (x : Counts) : Fin 11 → ℕ :=
  ![x 6 + x 0 + x 7, x 0 + x 1 + x 8, x 1 + x 2, x 2 + x 3,
    x 3 + x 4 + x 9, x 4 + x 5, x 5 + x 6, x 7 + x 8 + x 10, x 9 + x 11,
    x 10, x 11]

def cost (x : Counts) :=
  x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 + x 11

def met (early : Bool) (r : ℕ) (x : Counts) :=
  (∀ i, x i ≤ cap early i) ∧ (∀ i, mass i < r → x i = 0) ∧
  ∀ i, min (cap early i) (mass i / r) ≤ max (hit x (left i)) (hit x (right i))

end EJRDisclosureFork
open EJRDisclosureFork

theorem ejr_disclosure_fork (x y a b : Counts)
    (hxy : x ≤ y) (ha : y ≤ a) (hb : y ≤ b)
    (h₁ : met true 410 x) (h₂ : met true 360 y)
    (h₃ : met true 359 a) (h₄ : met false 200 b) :
    1790 < 359 * cost a ∨ 1790 < 200 * cost b := by
  have zerox1 : x 1 = 0 := h₁.2.1 1 (by decide)
  have zerox3 : x 3 = 0 := h₁.2.1 3 (by decide)
  have zerox4 : x 4 = 0 := h₁.2.1 4 (by decide)
  have zerox6 : x 6 = 0 := h₁.2.1 6 (by decide)
  have zeroy7 : y 7 = 0 := h₂.2.1 7 (by decide)
  have zeroy8 : y 8 = 0 := h₂.2.1 8 (by decide)
  have zeroa10 : a 10 ≤ 0 := h₃.1 10
  have zeroa11 : a 11 ≤ 0 := h₃.1 11
  have zerob7 : b 7 ≤ 0 := h₄.1 7
  have zerob8 : b 8 ≤ 0 := h₄.1 8
  have zerob9 : b 9 ≤ 0 := h₄.1 9
  have oneb0 : b 0 ≤ 1 := h₄.1 0
  have oneb2 : b 2 ≤ 1 := h₄.1 2
  have oneb5 : b 5 ≤ 1 := h₄.1 5
  have testx2 : 1 ≤ max (x 1 + x 2) (x 2 + x 3) := h₁.2.2 2
  have testx5 : 1 ≤ max (x 4 + x 5) (x 5 + x 6) := h₁.2.2 5
  have testy0 : 1 ≤ max (y 6 + y 0 + y 7) (y 0 + y 1 + y 8) := h₂.2.2 0
  have testa7 : 1 ≤ max (a 6 + a 0 + a 7) (a 7 + a 8 + a 10) := h₃.2.2 7
  have testa8 : 1 ≤ max (a 0 + a 1 + a 8) (a 7 + a 8 + a 10) := h₃.2.2 8
  have testa9 : 1 ≤ max (a 3 + a 4 + a 9) (a 9 + a 11) := h₃.2.2 9
  have testb1 : 2 ≤ max (b 0 + b 1 + b 8) (b 1 + b 2) := h₄.2.2 1
  have testb3 : 2 ≤ max (b 2 + b 3) (b 3 + b 4 + b 9) := h₄.2.2 3
  have testb4 : 2 ≤ max (b 3 + b 4 + b 9) (b 4 + b 5) := h₄.2.2 4
  have testb6 : 2 ≤ max (b 5 + b 6) (b 6 + b 0 + b 7) := h₄.2.2 6
  have testb10 : 1 ≤ max (b 7 + b 8 + b 10) (b 10) := h₄.2.2 10
  have testb11 : 1 ≤ max (b 9 + b 11) (b 11) := h₄.2.2 11
  have hit2 : 1 ≤ y 2 := le_trans (show 1 ≤ x 2 by omega) (hxy 2)
  have hit5 : 1 ≤ y 5 := le_trans (show 1 ≤ x 5 by omega) (hxy 5)
  by_cases direct : 1 ≤ y 0
  · right
    have t0 := direct.trans (hb 0)
    have t2 := hit2.trans (hb 2)
    have t5 := hit5.trans (hb 5)
    have outer : 2 ≤ b 1 + b 6 := by omega
    have inner : 2 ≤ b 3 + b 4 := by omega
    have pad : 2 ≤ b 10 + b 11 := by omega
    unfold cost
    omega
  · left
    have t2 := hit2.trans (ha 2)
    have t5 := hit5.trans (ha 5)
    have t1 : y 1 ≤ a 1 := ha 1
    have t6 : y 6 ≤ a 6 := ha 6
    have side : 2 ≤ a 0 + a 1 + a 6 + a 7 + a 8 := by omega
    have mid : 1 ≤ a 3 + a 4 + a 9 := by omega
    unfold cost
    omega
