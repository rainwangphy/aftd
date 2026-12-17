import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherSevenFormula

/-!
# jacobi_fisher_seven_middle_strict

Topic: combinatorics   Node: 855816c1bb49

Provenance: original. Related work: OP-3727. A two-parameter iterate problem motivated by arXiv:2612.17520, Section 4. Represent the binary quartic by a matrix on x², xy, y². Decrease the corner from one sixth of the central coefficient by (a+2)(a+3)²(b+2)(b+3)(10b+28)(a+b+4). For both trailing minors subtract nonnegative multiples of the cubic condition and expand in a−1/4 and b−a, reserving a square for the leading power of b. Complete the squares from the bottom right.

For 0<a≤b satisfying 2a²+2ab+4a−b−1≥0, the third Jacobi–Fisher iterate at order seven is strictly positive on the entire real line. At p=2m+e with e=0 or 1 the initial polynomial is x^e times the square of the degree m shifted Jacobi polynomial of parameters b,a−1+e. With q=p−k the step is x(1−x)F″+[a−(a+b)x]F′+q(q+a+b−1)F.
-/

namespace JFSeven
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 6000
def r0 (a b : ℝ) := c0 a b-(10*b+28)*(a+b+4)
def split (a b : ℝ) := (a+2)*(a+3)^2*(b+2)*(b+3)*r0 a b
def lower (a b : ℝ) := a*(b+2)*e0 a b*(3*c0 a b-r0 a b)-2*(a+1)*(a+2)*(b+3)*(d0 a b)^2
def full (a b : ℝ) :=
  (b+1)*(a+1)*(a+2)*a0 a b*lower a b+
  4*(a+3)^2*(b+1)*(b+2)*(b+3)*(a+1)*(a+2)*b0 a b*d0 a b*r0 a b-
  (a+2)*(a+3)^2*(b+2)^2*(b+3)*(r0 a b)^2*(3*c0 a b-r0 a b)-
  2*a*(a+1)*(a+3)^2*(b+1)^2*(b+2)*e0 a b*(b0 a b)^2
def minor (C D E R : ℝ) := 4*E*(C-2*R)-D^2
def discr (A B C D E R : ℝ) :=
  A*minor C D E R+2*B*D*R-4*R^2*(C-2*R)-E*B^2
lemma gram (A B C D E R : ℝ) (he : 0<E) (hj : 0 < minor C D E R)
    (hg : 0<discr A B C D E R) (x y : ℝ) (h : x≠0 ∨ y≠0) :
    0<A*x^4+B*x^3*y+C*x^2*y^2+D*x*y^3+E*y^4 := by
  by_cases hx : x=0
  · have hy := h.resolve_left (not_not.mpr hx)
    rw [hx];simp;positivity
  apply pos_of_mul_pos_right _ (show 0≤4*E*minor C D E R by positivity)
  have px : 0<x^4 := by positivity
  have v := add_pos_of_nonneg_of_pos (add_nonneg
    (mul_nonneg hj.le (sq_nonneg (2*E*y^2+D*x*y+2*R*x^2)))
    (sq_nonneg (minor C D E R*x*y+(2*E*B-2*R*D)*x^2)))
    (mul_pos (show 0<4*E*discr A B C D E R by positivity) px)
  unfold discr minor at *
  linarith only [v]

lemma small_gap (a b : ℝ) (ha : 1/4≤a) (hb : a≤b)
    (hc : 0≤2*a^2+2*a*b+4*a-b-1) :
    0 < minor (cc a b) (dd a b) (ee a b) (split a b) := by
  have av : 0<a := by linarith
  have bv : 0<b := by linarith
  rw [show minor (cc a b) (dd a b) (ee a b) (split a b) =
    8*(a+1)*(a+2)^3*(a+3)^4*(b+3)*lower a b by
      unfold minor cc dd ee split lower
      generalize a+1 = A1
      generalize a+2 = A2
      generalize a+3 = A3
      generalize b+2 = B2
      generalize b+3 = B3
      ring]
  apply mul_pos (by positivity)
  have u := mul_nonneg (show 0≤36*b^4+100*b^3 by positivity) hc
  apply lt_of_le_of_lt u
  rw [←sub_pos]
  obtain ⟨t,ht,rfl⟩ : ∃ t, 0≤t ∧ b=a+t := ⟨b-a,by linarith,by ring⟩
  obtain ⟨v,hv,rfl⟩ : ∃ v, 0≤v ∧ a=v+1/4 := ⟨a-1/4,by linarith,by ring⟩
  unfold lower r0 c0 d0 e0
  ring_nf
  positivity

lemma big_gap (a b : ℝ) (ha : 1/4≤a) (hb : a≤b)
    (hc : 0≤2*a^2+2*a*b+4*a-b-1) :
    0<discr (aa a b) (bb a b) (cc a b) (dd a b) (ee a b) (split a b) := by
  have av : 0<a := by linarith
  have bv : 0<b := by linarith
  rw [show discr (aa a b) (bb a b) (cc a b) (dd a b) (ee a b) (split a b) =
    8*(a+2)^2*(a+3)^4*(b+2)*(b+3)^2*full a b by
      unfold discr minor aa bb cc dd ee split full lower
      generalize a+1 = A1
      generalize a+2 = A2
      generalize a+3 = A3
      generalize b+1 = B1
      generalize b+2 = B2
      generalize b+3 = B3
      ring]
  apply mul_pos (by positivity)
  have u := mul_nonneg (show 0≤a+b+4 by positivity)
    (add_nonneg (show 0≤144*(2*a-1)^2*(2*a+1)*b^8 by positivity)
      (mul_nonneg hc (show 0≤12*(280*a^3+2202*a^2+2060*a+612)*b^6+200000*b^5 by positivity)))
  apply lt_of_le_of_lt u
  rw [←sub_pos]
  obtain ⟨t,ht,rfl⟩ : ∃ t, 0≤t ∧ b=a+t := ⟨b-a,by linarith,by ring⟩
  obtain ⟨v,hv,rfl⟩ : ∃ v, 0≤v ∧ a=v+1/4 := ⟨a-1/4,by linarith,by ring⟩
  unfold full lower r0 a0 b0 c0 d0 e0
  ring_nf
  positivity
end
end JFSeven

theorem jacobi_fisher_seven_middle_strict (a b : ℝ) (ha : 0<a) (hab : a≤b)
    (hc : 0≤2*a^2+2*a*b+4*a-b-1) (x : ℝ) :
    0 < (jacobi_fisher_iterate a b 7 3).eval x := by
  have low : 1/4 ≤ a := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ 1-2*a by linarith) (sub_nonneg.mpr hab)]
  have hb := ha.trans_le hab
  apply pos_of_mul_pos_right _ (by norm_num : (0:ℝ)≤2)
  rw [jacobi_fisher_seven_formula, JFSeven.form]
  exact JFSeven.gram _ _ _ _ _ (JFSeven.split a b)
    (by unfold JFSeven.ee JFSeven.e0;positivity)
    (JFSeven.small_gap a b low hab hc) (JFSeven.big_gap a b low hab hc) _ _ (by
      by_cases e : x=0
      · right;rw [e];norm_num
      exact Or.inl e)
