import AFTD.Prelude

/-!
# mixed_manna_price_square

Topic: fair_division   Node: 24cbe00c49c6

Provenance: original. Related work: OP-13, arXiv:1807.10684. Local obstruction for the weighted-sum triangulation route, experiments 82799 and 82808.

For every x,y,p,q real and s,t functions from two Boolean arguments to the three agents, make the following assumptions. First, q ≤ p. The agents have base totals x,y,0 respectively. At state (a,b), add p to agent 0 if a is true and to 2 otherwise, and add q to agent 1 if b is true and to 2 otherwise. At every state the total of s(a,b) is strictly less than that of t(a,b) before deletion, after deleting the p item only and after deleting the q item only. Assume that the targets t at 00,11 and one of 01 or 10 are pairwise distinct, and that the targets at 01,10 and one of 00 or 11 are pairwise distinct. Here 0 denotes false and 1 true. Under exactly these assumptions the following conclusions hold simultaneously. The price p is positive, q is negative, (s,t) at 00 is (0,1), t at 01 is 2, s at 10 is 2, and (s,t) at 11 belongs to {(1,0),(1,2),(2,0)}.
-/

namespace MannaPrice

noncomputable def load (x y p q : ℝ) (a b : Bool) (i : Fin 3) : ℝ :=
  (if i = 0 then x else if i = 1 then y else 0) +
  (if i = (if a then 0 else 2) then p else 0) +
  (if i = (if b then 1 else 2) then q else 0)

def loss (x y p q : ℝ) (a b : Bool) (i j : Fin 3) : Prop :=
  load x y p q a b i < load x y p q a b j ∧
  load x y p q a b i - (if i = (if a then 0 else 2) then p else 0) <
    load x y p q a b j - (if j = (if a then 0 else 2) then p else 0) ∧
  load x y p q a b i - (if i = (if b then 1 else 2) then q else 0) <
    load x y p q a b j - (if j = (if b then 1 else 2) then q else 0)

def tri (i j k : Fin 3) := i ≠ j ∧ i ≠ k ∧ j ≠ k

variable {x y p q : ℝ} {i j : Fin 3}

theorem at00 (L : loss x y p q false false i j) :
    (i = 0 ∧ j = 1 ∧ x < y) ∨
    (i = 1 ∧ j = 0 ∧ y < x) ∨
    (i = 0 ∧ j = 2 ∧ x < q) ∨
    (i = 1 ∧ j = 2 ∧ y < q) ∨
    (i = 2 ∧ j = 0 ∧ p < x) ∨
    (i = 2 ∧ j = 1 ∧ p < y) := by
  fin_cases i <;> fin_cases j <;> simp [loss,load] at L ⊢ <;> linarith

theorem at01 (L : loss x y p q false true i j) :
    (i = 0 ∧ j = 1 ∧ x < y ∧ x < y + q) ∨
    (i = 1 ∧ j = 0 ∧ y < x ∧ y + q < x) ∨
    (i = 0 ∧ j = 2 ∧ x < 0 ∧ x < p) ∨
    (i = 1 ∧ j = 2 ∧ y < p ∧ y + q < 0) ∨
    (i = 2 ∧ j = 0 ∧ 0 < x ∧ p < x) ∨
    (i = 2 ∧ j = 1 ∧ p < y ∧ 0 < y + q) := by
  fin_cases i <;> fin_cases j <;> simp [loss,load] at L ⊢ <;> constructor <;> linarith

theorem at10 (L : loss x y p q true false i j) :
    (i = 0 ∧ j = 1 ∧ x < y ∧ x + p < y) ∨
    (i = 1 ∧ j = 0 ∧ y < x ∧ y < x + p) ∨
    (i = 0 ∧ j = 2 ∧ x < q ∧ x + p < 0) ∨
    (i = 1 ∧ j = 2 ∧ y < 0 ∧ y < q) ∨
    (i = 2 ∧ j = 0 ∧ q < x ∧ 0 < x + p) ∨
    (i = 2 ∧ j = 1 ∧ 0 < y ∧ q < y) := by
  fin_cases i <;> fin_cases j <;> simp [loss,load] at L ⊢ <;> constructor <;> linarith

theorem at11 (h : q ≤ p) (L : loss x y p q true true i j) :
    (i = 0 ∧ j = 1 ∧ x < y ∧ x + p < y ∧ x < y + q) ∨
    (i = 1 ∧ j = 0 ∧ y + q < x ∧ y < x + p) ∨
    (i = 0 ∧ j = 2 ∧ x < 0 ∧ x + p < 0) ∨
    (i = 1 ∧ j = 2 ∧ y < 0 ∧ y + q < 0) ∨
    (i = 2 ∧ j = 0 ∧ 0 < x ∧ 0 < x + p) ∨
    (i = 2 ∧ j = 1 ∧ 0 < y ∧ 0 < y + q) := by
  fin_cases i <;> fin_cases j <;> simp [loss,load] at L ⊢ <;> repeat' constructor
  all_goals linarith
end MannaPrice

set_option maxHeartbeats 2400000

theorem mixed_manna_price_square (x y p q : ℝ) (s t : Bool → Bool → Fin 3) (h : q ≤ p)
    (bad : ∀ a b, MannaPrice.loss x y p q a b (s a b) (t a b))
    (d₀ : MannaPrice.tri (t false false) (t true true) (t false true) ∨
      MannaPrice.tri (t false false) (t true true) (t true false))
    (d₁ : MannaPrice.tri (t false true) (t true false) (t false false) ∨
      MannaPrice.tri (t false true) (t true false) (t true true)) :
    0 < p ∧ q < 0 ∧ s false false = 0 ∧ t false false = 1 ∧
    t false true = 2 ∧ s true false = 2 ∧
    ((s true true = 1 ∧ t true true = 0) ∨ (s true true = 1 ∧ t true true = 2) ∨
      (s true true = 2 ∧ t true true = 0)) := by
  have A := MannaPrice.at00 (bad false false)
  have B := MannaPrice.at01 (bad false true)
  have C := MannaPrice.at10 (bad true false)
  have D := MannaPrice.at11 h (bad true true)
  clear bad
  unfold MannaPrice.tri at d₀ d₁
  grind (splits := 40) only
