import AFTD.Prelude

/-!
# qubit_packing_rotation_slope

Topic: quantum   Node: b7e3615f8004

Provenance: helper lemma. OP-3544. Necessary slope bound for the one-omission packing route to the critical case of arXiv:2612.14414 Eq. (3), rotating an orthogonal subspace by one phase. Numerical motivation in experiments 72434, 72435 and 72439.

Let a,b,c,d,e be real and suppose a+b x+c y+d(x²−y²)+2e xy is nonnegative on the entire unit circle. Then (c+2e)² is at most (a+b+d) times the quantity 4(a−d) minus the squared difference of the square roots of a+b+d and a−b+d.
-/

namespace QPackingSlope
set_option maxHeartbeats 1000000

lemma two (A B C D E : ℝ)
    (h : ∀ t : ℝ, 0 ≤ A + 2*B*t + C*t^2 + 2*D*t^3 + E*t^4)
    (a b : ℝ) (hb : 0 < b) :
    0 ≤ A*(a^2*b+1)+2*a*b*B+b*(C+b*E) := by
  let r := Real.sqrt ((a*b)^2+4*b)
  have hrs : r^2=(a*b)^2+4*b := Real.sq_sqrt (by positivity)
  have hr : |a*b| < r := by
    have nn : 0 ≤ r := Real.sqrt_nonneg _
    nlinarith only [hrs,nn,sq_abs (a*b),hb,abs_nonneg (a*b)]
  let u := (r-a*b)/2
  let v := (r+a*b)/2
  have hu : 0 < u := by unfold u; linarith [(abs_lt.mp hr).2]
  have hv : 0 < v := by unfold v; linarith [(abs_lt.mp hr).1]
  have prod : u*v=b := by unfold u v; linear_combination hrs/4
  have diff : v-u=a*b := by unfold u v; ring
  let q := fun t : ℝ => A+2*B*t+C*t^2+2*D*t^3+E*t^4
  have eq : v^3*q u+u^3*q (-v) =
      (u+v)*(A*((v-u)^2+u*v)+2*(u*v)*(v-u)*B+(u*v)^2*(C+(u*v)*E)) := by
    unfold q
    ring
  rw [prod,diff] at eq
  have z : 0 ≤ v^3*q u+u^3*q (-v) :=
    add_nonneg (mul_nonneg (by positivity) (h _)) (mul_nonneg (by positivity) (h _))
  apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < (u+v)*b)
  rw [eq] at z
  apply z.trans_eq
  ring

lemma slope (A B C D E : ℝ) (ha : 0 ≤ A) (he : 0 ≤ E)
    (h : ∀ t : ℝ, 0 ≤ A + 2*B*t + C*t^2 + 2*D*t^3 + E*t^4) :
    B^2 ≤ A*(C+2*Real.sqrt A*Real.sqrt E) := by
  have aux := two A B C D E h
  rcases ha.eq_or_lt with a|a
  · subst A
    have z : B=0 := by
      by_contra hn
      have t := aux (-(C+E+1)/(2*B)) 1 zero_lt_one
      have u : 2*(-(C+E+1)/(2*B))*1*B = -(C+E+1) := by field_simp
      rw [u] at t
      linarith
    simp [z]
  have q (b : ℝ) (hb : 0 < b) : b * B^2 ≤ A*(A+b*C+b^2*E) := by
    have t := mul_nonneg a.le (aux (-B/A) b hb)
    have u : A*(A*((-B/A)^2*b+1)+2*(-B/A)*b*B+b*(C+b*E)) =
        A*(A+b*C+b^2*E)-b*B^2 := by field_simp; ring
    rw [u] at t
    exact sub_nonneg.mp t
  rcases he.eq_or_lt with e|e
  · subst E
    simp only [Real.sqrt_zero,mul_zero,add_zero]
    by_contra! bad
    let b := (A^2+1)/(B^2-A*C)
    have z : b*(B^2-A*C)=A^2+1 := div_mul_cancel₀ _ (by linarith)
    have t := q b (div_pos (by positivity) (by linarith))
    linarith
  let b := Real.sqrt A / Real.sqrt E
  have hb : 0 < b := by unfold b; positivity
  have t := q b hb
  apply le_of_mul_le_mul_left _ hb
  apply t.trans_eq
  have z : b*Real.sqrt E=Real.sqrt A := div_mul_cancel₀ _ (by positivity)
  have p : b^2*E=A := by
    calc
      _ = (b*Real.sqrt E)^2 := by rw [mul_pow,Real.sq_sqrt he]
      _ = _ := by rw [z,Real.sq_sqrt ha]
  rw [p]
  have u : b*Real.sqrt A*Real.sqrt E=A := by
    rw [mul_right_comm,z,← sq,Real.sq_sqrt ha]
  linear_combination -2*A*u
end QPackingSlope

theorem qubit_packing_rotation_slope (a b c d e : ℝ)
    (h : ∀ x y : ℝ, x^2+y^2=1 → 0 ≤ a+b*x+c*y+d*(x^2-y^2)+2*e*x*y) :
    (c+2*e)^2 ≤ (a+b+d)*(4*(a-d)-
      (Real.sqrt (a+b+d)-Real.sqrt (a-b+d))^2) := by
  have ha : 0 ≤ a+b+d := by simpa using h 1 0 (by norm_num)
  have he : 0 ≤ a-b+d := by
    simpa [sub_eq_add_neg] using h (-1) 0 (by norm_num)
  have p (t : ℝ) : 0 ≤ (a+b+d)+2*(c+2*e)*t+(2*a-6*d)*t^2+
      2*(c-2*e)*t^3+(a-b+d)*t^4 := by
    have w : 0 < 1+t^2 := by positivity
    have r : ((1-t^2)/(1+t^2))^2+(2*t/(1+t^2))^2=1 := by field_simp; ring
    have z := mul_nonneg (sq_nonneg (1+t^2)) (h _ _ r)
    apply z.trans_eq
    field_simp
    ring
  rw [sub_sq,Real.sq_sqrt ha,Real.sq_sqrt he]
  apply (QPackingSlope.slope _ _ _ _ _ ha he p).trans_eq
  ring
