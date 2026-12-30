import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiTerminalEndpointTie

/-!
# bonsai_first_column_degree_loss

Topic: combinatorics   Node: e0b1f0d6eb0a

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-3436, harvest of experiment 69793 in IN-2386. The specialization checks in 92626 use a shared order-five pair. This is an obstruction to a proposed polynomial degree test.

Use the forest rule cap(x,y,n,f) = y f + (x−1)x^n for grafting over n vertices, and multiplication for disjoint union. For the indicated pair of products of orders 46 and 69 the difference factors as (y−x)x^34 times the polynomial high(x,y). The degree in y of high(0,y) is 75, while high(2,y) has degree 77. Hence after division by y−x the first nonzero column in x need not attain the highest y degree. The identity is asserted for all x and y in the integer polynomial ring.
-/

namespace BonsaiColumn
open BonsaiFlip
variable {R : Type} [CommRing R]

def v (x y : R) := (y+x-1)*cap x y 3 (cap x y 2 (cap x y 1 (y+x-1)))
def w (x y : R) := cap x y 4 ((cap x y 1 (y+x-1))^2)
def roll (x y p : R) : ℕ → R
  | 0 => p
  | i+1 => cap x y (5+i) (roll x y p i)

def t (x y : R) := v x y * cap x y 5 (w x y)
def r (x y : R) := w x y * cap x y 5 (v x y)
def u (x y : R) := cap x y 22 ((t x y)^2)*cap x y 22 ((r x y)^2)
def z (x y : R) := cap x y 22 (t x y * r x y) ^ 2
def a (x y : R) := roll x y (v x y) 29
def b (x y : R) := roll x y (w x y) 29
def left (x y : R) := cap x y 34 (a x y)*b x y
def right (x y : R) := cap x y 34 (b x y)*a x y
def high (x y : R) :=
  (x-1)^5*y*(y-1)^2*(y-x)*(x+y)^2*left x y +
    x*(x-1)^2*y^29*(y-1)*(x+y)*z x y

end BonsaiColumn

namespace BonsaiColumn
open BonsaiFlip
variable {R : Type} [CommRing R]

lemma shift (x y p q : R) (i : ℕ) :
    roll x y p i - roll x y q i = y^i*(p-q) := by
  induction i with
  | zero => simp [roll]
  | succ i h =>
    rw [roll,roll,pow_succ,mul_comm (y^i),mul_assoc,← h]
    unfold cap
    ring

lemma factor (x y : R) :
    u x y * left x y - z x y * right x y = (y-x)*x^34*high x y := by
  have e : v x y - w x y = -x*(x-1)*(y-1)*(y-x)*(x+y) := by
    unfold v w cap
    ring
  have d : t x y - r x y = (x-1)*x^5*(v x y - w x y) := by
    unfold t r cap
    ring
  have p : u x y - z x y = y*(x-1)*x^22*(t x y - r x y)^2 := by
    unfold u z cap
    ring
  have q : left x y - right x y = -(x-1)*x^34*(a x y-b x y) := by
    unfold left right cap
    ring
  rw [d,e] at p
  unfold a b at q
  rw [shift,e] at q
  calc
    _ = (u x y-z x y)*left x y+z x y*(left x y-right x y) := by ring
    _ = _ := by rw [p,q]; unfold high; ring

open Polynomial
def D (p : ℤ[X]) (n : ℕ) := p ≠ 0 ∧ p.natDegree = n

variable {p q : ℤ[X]} {i j : ℕ}

lemma D.pos (h : p.natDegree = i) (hi : 0 < i) : D p i :=
  ⟨fun he => by rw [he, natDegree_zero] at h; omega, h⟩

lemma D.mul (hp : D p i) (hq : D q j) : D (p*q) (i+j) :=
  ⟨mul_ne_zero hp.1 hq.1, by rw [natDegree_mul hp.1 hq.1, hp.2, hq.2]⟩

lemma D.pow (hp : D p i) (k : ℕ) : D (p^k) (k*i) :=
  ⟨pow_ne_zero _ hp.1, by rw [natDegree_pow,hp.2]⟩

lemma xx : D X 1 := ⟨X_ne_zero,natDegree_X⟩

lemma D.step (hp : D p i) (c : ℤ) (k : ℕ) : D (cap (C c) X k p) (1+i) := by
  apply D.pos _ (by omega)
  have e : (C c-1)*(C c:ℤ[X])^k = C ((c-1)*c^k) := by simp
  rw [cap,e,natDegree_add_C]
  exact (xx.mul hp).2

lemma D.rolled (hp : D p i) (c : ℤ) (k : ℕ) :
    D (roll (C c) X p k) (k+i) := by
  induction k with
  | zero => simpa [roll] using hp
  | succ k ih =>
    rw [roll,show k+1+i=1+(k+i) by omega]
    exact ih.step c _

lemma degrees (c : ℤ) : D (left (C c) X) 69 ∧ D (z (C c) X) 46 := by
  have l : D (X + C c - 1) 1 := by
    apply D.pos _ (by decide)
    simpa only [map_one] using (natDegree_sub_C (p:= X+C c) (a:=(1:ℤ))).trans (natDegree_X_add_C c)
  have V : D (v (C c) X) 5 := l.mul (((l.step c 1).step c 2).step c 3)
  have W : D (w (C c) X) 5 := ((l.step c 1).pow 2).step c 4
  have T : D (t (C c) X) 11 := V.mul (W.step c 5)
  have U : D (r (C c) X) 11 := W.mul (V.step c 5)
  exact ⟨((V.rolled c 29).step c 34).mul (W.rolled c 29), ((T.mul U).step c 22).pow 2⟩

lemma difference (c : ℤ) : D (X-C c) 1 := D.pos (natDegree_X_sub_C _) (by decide)
lemma total (c : ℤ) : D (C c+X) 1 := by rw [add_comm]; exact D.pos (natDegree_X_add_C _) (by decide)
lemma xm : D (X-1) 1 := by simpa using difference 1
lemma constD (c : ℤ) (h : c ≠ 0) : D (C c) 0 := ⟨C_ne_zero.mpr h,natDegree_C c⟩

lemma low (c : ℤ) (e : c-1 ≠ 0) :
    D ((C c-1)^5*X*(X-1)^2*(X-C c)*(C c+X)^2*left (C c) X) 75 := by
  have h : D (C c-1) 0 := by simpa using constD _ e
  exact (((((h.pow 5).mul xx).mul (xm.pow 2)).mul (difference c)).mul
    ((total c).pow 2)).mul (degrees c).1

lemma column : (high (C (0:ℤ)) X).natDegree = 75 := by
  simpa only [high, map_zero, zero_mul, add_zero] using (low 0 (by decide)).2

lemma full : (high (C (2:ℤ)) X).natDegree = 77 := by
  have h : D (C (2:ℤ)-1) 0 := by simpa only [map_sub,map_one] using constD (2-1) (by decide)
  have f := (((((constD 2 (by decide)).mul (h.pow 2)).mul (xx.pow 29)).mul xm).mul
    (total 2)).mul (degrees 2).2
  have g := (low 2 (by decide)).2
  rw [high,natDegree_add_eq_right_of_natDegree_lt (by rw [g, f.2]; decide)]
  exact f.2

end BonsaiColumn

open BonsaiColumn Polynomial in
theorem bonsai_first_column_degree_loss :
    (∀ x y : ℤ[X], u x y * left x y - z x y * right x y = (y-x)*x^34*high x y) ∧
    (high (C (0:ℤ)) X).natDegree = 75 ∧
    (high (C (2:ℤ)) X).natDegree = 77 := by
  exact ⟨factor,column,full⟩
