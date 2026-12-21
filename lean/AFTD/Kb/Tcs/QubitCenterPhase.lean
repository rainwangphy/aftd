import AFTD.Prelude

/-!
# qubit_center_phase

Topic: quantum   Node: 0dd3160c5ed3

Provenance: helper lemma. Step toward the three-outcome lower bound qubit_center_readout in OP-4063. Related work includes arXiv:2612.14414 on rank-two scalar compressions.

Take reals w,t,l,r,R with w l>t², L=(1−r²)w+l positive and R²=1−r². Put W=[[w,t],[t,l]], K=[[p,q],[u,v]], H=[[P,Q],[U,V]], all entries real. For each of K W and H W assume its second column equals ((1+r)b,−(1−r)a) when its first column is (a,b). Let T=K W Kᵀ+H W Hᵀ, and let m be the upper right entry of K W Hᵀ−H W Kᵀ. Suppose (1−r)T₁₁+(1+r)T₂₂ ≥ 2L+2z m for every real z with z²=1−r², numbering rows from one. Then some real s,z with s²+z²=1 satisfy −det(sK+zH) ≥ 2.
-/

namespace QutritPhase
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

def form (w t l p q u v : ℝ) := w*p*u+t*(p*v+q*u)+l*q*v

def energy (w t l r p q u v : ℝ) :=
  (1-r)*form w t l p q p q+(1+r)*form w t l u v u v

def cross (w t l p q u v P Q U V : ℝ) :=
  form w t l p q U V - form w t l P Q u v

lemma traceEq (w t l r p q u v : ℝ)
    (h : (1-r)*(p*w+q*t)+(u*t+v*l)=0) (g : (1+r)*(u*w+v*t)=p*t+q*l) :
    energy w t l r p q u v = ((1-r^2)*w+l)*(q*u-p*v) := by
  unfold energy form
  linear_combination (p+(1+r)*v)*h + (u-(1-r)*q)*g

lemma areaEq (w t l r p q u v : ℝ)
    (h : (1-r)*(p*w+q*t)+(u*t+v*l)=0) (g : (1+r)*(u*w+v*t)=p*t+q*l) :
    (w*l-t^2)*(q*u-p*v)=(1-r)*(p*w+q*t)^2+(1+r)*(u*w+v*t)^2 := by
  linear_combination -(p*w+q*t)*h - (u*w+v*t)*g

lemma transfer (w t l p q U V : ℝ) :
    (w*l-t^2)*form w t l p q U V =
    form l (-t) w (p*w+q*t) (p*t+q*l) (U*w+V*t) (U*t+V*l) := by
  unfold form
  ring

lemma crossEq (w t l r p q u v P Q U V : ℝ)
    (h : (1-r)*(p*w+q*t)+(u*t+v*l)=0) (g : (1+r)*(u*w+v*t)=p*t+q*l)
    (H : (1-r)*(P*w+Q*t)+(U*t+V*l)=0) (G : (1+r)*(U*w+V*t)=P*t+Q*l) :
    (w*l-t^2)*cross w t l p q u v P Q U V =
      ((1-r^2)*w+l)*((p*w+q*t)*(U*w+V*t)-(P*w+Q*t)*(u*w+v*t)) := by
  rw [cross,mul_sub,transfer,transfer,← g,← G,eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h),
    eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans H)]
  unfold form
  ring

lemma discr (a b A B r C D M d L m : ℝ)
    (hd : d ≠ 0)
    (c : d*C=(1-r)*a^2+(1+r)*b^2)
    (e : d*D=(1-r)*A^2+(1+r)*B^2)
    (f : d*M=(1-r)*a*A+(1+r)*b*B)
    (k : d*m=L*(a*B-A*b)) :
    L^2*(C*D-M^2)=(1-r^2)*m^2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  rw [show d^2*(L^2*(C*D-M^2))=L^2*((d*C)*(d*D)-(d*M)^2) by ring,
    show d^2*((1-r^2)*m^2)=(1-r^2)*(d*m)^2 by ring,c,e,f,k]
  ring

lemma spectral (C D M : ℝ) (ht : 2 ≤ C+D)
    (hs : 4*(C*D-M^2) ≤ (C+D-2)^2) :
    ∃ s z : ℝ, s^2+z^2=1 ∧ 2 ≤ C*s^2+2*M*s*z+D*z^2 := by
  by_cases h : 2 ≤ C
  · exact ⟨1,0,by norm_num,by simpa using h⟩
  by_cases g : 2 ≤ D
  · exact ⟨0,1,by norm_num,by simpa using g⟩
  have hC : 0 < 2-C := by linarith
  have hm : (2-C)*(2-D) ≤ M^2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ C+D-2) (by linarith : 0 ≤ 6-(C+D))]
  let v := Real.sqrt (M^2+(2-C)^2)
  have hv : 0 < v := by unfold v; positivity
  have he : v^2=M^2+(2-C)^2 := Real.sq_sqrt (by positivity)
  refine ⟨M/v,(2-C)/v,?_,?_⟩
  · field_simp
    linarith
  · field_simp
    nlinarith only [he,mul_le_mul_of_nonneg_left hm hC.le]

lemma combine (C D M r R L m : ℝ) (hl : 0 < L) (hr : R^2=1-r^2)
    (ha : 2*L+2*R*m ≤ L*C+L*D) (hb : 2*L-2*R*m ≤ L*C+L*D)
    (he : L^2*(C*D-M^2)=(1-r^2)*m^2) :
    ∃ s z : ℝ, s^2+z^2=1 ∧ 2 ≤ C*s^2+2*M*s*z+D*z^2 := by
  apply spectral
  · apply le_of_mul_le_mul_left _ hl
    linarith
  · apply le_of_mul_le_mul_left _ (pow_pos hl 2)
    have hh := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
    rw [← hr] at he
    linarith only [hh,he]

end
end QutritPhase
open QutritPhase

set_option maxHeartbeats 1600000

theorem qubit_center_phase (w t l r R p q u v P Q U V : ℝ)
    (hd : 0 < w*l-t^2) (hl : 0 < (1-r^2)*w+l) (hr : R^2 = 1-r^2)
    (h : (1-r)*(p*w+q*t)+(u*t+v*l)=0) (g : (1+r)*(u*w+v*t)=p*t+q*l)
    (H : (1-r)*(P*w+Q*t)+(U*t+V*l)=0) (G : (1+r)*(U*w+V*t)=P*t+Q*l)
    (test : ∀ z : ℝ, z^2=1-r^2 →
      2*((1-r^2)*w+l) + 2*z*(w*(p*U-P*u)+t*(p*V+q*U-P*v-Q*u)+l*(q*V-Q*v)) ≤
      (1-r)*(w*(p^2+P^2)+2*t*(p*q+P*Q)+l*(q^2+Q^2))+
      (1+r)*(w*(u^2+U^2)+2*t*(u*v+U*V)+l*(v^2+V^2))) :
    ∃ s z : ℝ, s^2+z^2=1 ∧
      2 ≤ (s*q+z*Q)*(s*u+z*U)-(s*p+z*P)*(s*v+z*V) := by
  let C := q*u-p*v
  let D := Q*U-P*V
  let M := (q*U+Q*u-p*V-P*v)/2
  let L := (1-r^2)*w+l
  let m := cross w t l p q u v P Q U V
  have tf (b : ℝ) (hb : b^2=1-r^2) : 2*L+2*b*m ≤ L*C+L*D := by
    unfold C D L m
    rw [← traceEq _ _ _ _ _ _ _ _ h g,← traceEq _ _ _ _ _ _ _ _ H G]
    unfold energy cross form
    linarith only [test b hb]
  have tr := tf R hr
  have tl : 2*L-2*R*m ≤ L*C+L*D := by linarith only [tf (-R) (by simpa using hr)]
  have eq : (w*l-t^2)*M =
      (1-r)*(p*w+q*t)*(P*w+Q*t)+(1+r)*(u*w+v*t)*(U*w+V*t) := by
    unfold M
    have k := areaEq w t l r (p+P) (q+Q) (u+U) (v+V)
      (by linear_combination h+H) (by linear_combination g+G)
    linear_combination (k-areaEq w t l r p q u v h g-areaEq w t l r P Q U V H G)/2
  have e := discr _ _ _ _ r C D M _ L m hd.ne'
    (areaEq _ _ _ _ _ _ _ _ h g) (areaEq _ _ _ _ _ _ _ _ H G) eq
    (crossEq _ _ _ _ _ _ _ _ _ _ _ _ h g H G)
  obtain ⟨s,z,hz,hs⟩ := combine C D M r R L m hl hr tr tl e
  refine ⟨s,z,hz,?_⟩
  unfold C D M at hs
  linarith only [hs]
