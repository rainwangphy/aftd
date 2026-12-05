import AFTD.Prelude

/-!
# six_moment_positive_part_upper

Topic: online_algorithms   Node: f68bdec486a7

Provenance: helper lemma. OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

For every finite centered probability law with Gaussian second, fourth and sixth moments, its expected positive part is at most (1+sqrt(3))/(2 sqrt(6+2sqrt(3))). This is the first drop in the proposed hierarchy.
-/

open Finset

private theorem moment_six_majorant (p s z : ℝ) (hp : 0≤ p) (hs : 0≤ s) :
    (2*p*s^3)*|z| ≤ z^6+(3*p-2*s^2)*z^4+(3*p^2-p*s^2+s^4)*z^2+p^3+p^2*s^2 := by
  let y := |z|
  have hy : 0≤ y := abs_nonneg _
  have h₂ : y^2=z^2 := sq_abs _
  have h₄ : y^4=z^4 := by rw [show y^4=(y^2)^2 by ring,h₂]; ring
  have h₆ : y^6=z^6 := by rw [show y^6=(y^2)^3 by ring,h₂]; ring
  have pos := mul_nonneg (sq_nonneg (y^2-s*y+p)) (show 0≤ y^2+2*s*y+s^2+p by positivity)
  change (2*p*s^3)*y≤ _
  rw [← h₂,← h₄,← h₆]
  linarith only [pos]

theorem six_moment_positive_part_upper {V : Type*} [Fintype V]
    (w z : V → ℝ) (hw : ∀ i, 0≤ w i) (h₀ : (∑ i,w i)=1)
    (h₁ : (∑ i,w i*z i)=0) (h₂ : (∑ i,w i*(z i)^2)=1)
    (h₄ : (∑ i,w i*(z i)^4)=3) (h₆ : (∑ i,w i*(z i)^6)=15) :
    (∑ i,w i*max (z i) 0)≤ (1+Real.sqrt 3)/(2*Real.sqrt (6+2*Real.sqrt 3)) := by
  let p := Real.sqrt 3
  let s := Real.sqrt (6+2*p)
  have pp : 0<p := by dsimp [p]; positivity
  have ss : 0<s := by dsimp [s]; positivity
  have P : p^2=3 := Real.sq_sqrt (by norm_num)
  have S : s^2=6+2*p := Real.sq_sqrt (by positivity)
  let A := 3*p-2*s^2
  let B := 3*p^2-p*s^2+s^4
  let C := p^3+p^2*s^2
  let D := 2*p*s^3
  have coeff : 15+3*A+B+C=2*p*s^2*(1+p) := by
    dsimp only [A,B,C]
    rw [show s^4=(s^2)^2 by ring,S]
    linear_combination -(p+5)*P
  have point (v : ℝ) : 2*D*max v 0≤ D*v+v^6+A*v^4+B*v^2+C := by
    have major := moment_six_majorant p s v pp.le ss.le
    change D*|v|≤ v^6+A*v^4+B*v^2+p^3+p^2*s^2 at major
    dsimp only [C]
    by_cases h : 0≤ v
    · rw [max_eq_left h]; rw [abs_of_nonneg h] at major; linarith only [major]
    · rw [max_eq_right (le_of_not_ge h)]; rw [abs_of_neg (lt_of_not_ge h)] at major
      linarith only [major]
  have row (i : V) : (2*D)*(w i*max (z i) 0) ≤ D*(w i*z i)+w i*(z i)^6+
      A*(w i*(z i)^4)+B*(w i*(z i)^2)+C*w i := by
    linarith only [mul_le_mul_of_nonneg_left (point (z i)) (hw i)]
  have h := sum_le_sum (s:=univ) (fun i _ => row i)
  simp only [sum_add_distrib,← mul_sum,h₀,h₁,h₂,h₄,h₆] at h
  change _≤ (1+p)/(2*s)
  apply (le_div_iff₀ (by positivity : 0<2*s)).mpr
  by_contra! hh
  have hh' := mul_pos (show 0<2*p*s^2 by positivity) (sub_pos.mpr hh)
  dsimp only [D] at h
  linarith only [h,coeff,hh']
