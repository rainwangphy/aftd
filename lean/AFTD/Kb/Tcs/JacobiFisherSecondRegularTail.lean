import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherSecondHalfNonneg
import AFTD.Kb.Tcs.JacobiFisherEndpointsNonneg
import AFTD.Kb.Tcs.JacobiFisherFirstIterateIffCubic
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# jacobi_fisher_second_regular_tail

Topic: combinatorics   Node: 726c10768638

Provenance: helper lemma. OP-3727. An estimate in the second lowering at a below one half. The two low determinant coefficients are nonpositive. Replace 1 and t in those terms by t² and use the sign of the sum through degree two.

For real I≥0, U>0, I L≤0, U L−V²+I N≤0, I L+(U L−V²+I N)+(U N+2 V W+I J)≥0, U J≥W², t≥1 and Z>0 with I t=I Z, the quadratic with coefficients I+Z U, Z(V−W t), Z(L+N t+J t²) is nonnegative at every P,D, with the middle coefficient doubled.
-/

open Polynomial JacobiFirstIterate

namespace JFSecond
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000

theorem left_sign {a d M t u v A B C h N : ℝ}
    (pa : 0< a) (pd : 0≤ d) (_pm : 0< M) (pt : 0≤ t) (pu : 0≤ u) (pv : 0≤ v)
    (ph : 0≤ h) (ha : h*M ≤ A*a) (hb : 2*B ≤ h-2*d*M)
    (hc : -a*d+(h+N)*t ≤ C)
    (low : (a-M*t)*v ≤ M*u)
    (ok : 0 ≤ d*(a-2*M*t)+N*t) :
    0 ≤ A*u^2 - 2*B*u*v + C*v^2 := by
  have j : 0 ≤ M*u^2-a*u*v+a*t*v^2 := by
    rcases le_total (M*u) (a*v) with l|l
    · linarith only [mul_le_mul_of_nonneg_left low pu, mul_le_mul_of_nonneg_left l (mul_nonneg pt pv)]
    linarith only [mul_le_mul_of_nonneg_left l pu,show 0≤ a*t*v^2 by positivity]
  have k : 0 ≤ 2*d*M*u*v-a*d*v^2+N*t*v^2 := by
    linarith only [mul_nonneg ok (sq_nonneg v),mul_le_mul_of_nonneg_left low (mul_nonneg pd pv)]
  apply nonneg_of_mul_nonneg_right _ pa
  linarith only [mul_nonneg ph j,mul_nonneg pa.le k,mul_le_mul_of_nonneg_right ha (sq_nonneg u),
    mul_le_mul_of_nonneg_right hb (show 0≤ a*u*v by positivity),
    mul_le_mul_of_nonneg_right hc (show 0≤ a*v^2 by positivity)]

theorem left_case {a b d M t x U V W L N J h I Z R T : ℝ} {m : ℕ} {f : ℝ[X]}
    (pa : 0< a) (pb : 0< b) (pd : 0≤ d) (pm : 0< M) (pt : 0< t) (px : 0< x) (py : x< 1)
    (tx : t*(1-x)=x) (hR : R< a) (hM : R≤ M) (ph : 0≤ h)
    (pi : 0≤ I) (pz : 0≤ Z)
    (ha : h*M ≤ (U-2*R)*a) (hv : 2*V=h-2*d*M) (hw : b≤ W)
    (hl : L= -a*d) (hn : h+T≤ N) (hj : 0≤ J)
    (ok : 0 ≤ d*(a-2*M*t)+T*t)
    (mode : JF.Mode a b m f) (eqM : M=(m:ℝ)*(m+a+b-1))
    (ht : M*t ≤ R) :
    0 ≤ quad (I+Z*(U-2*M*t)) (Z*(V-W*t+b*t^2))
      (Z*(L+N*t+J*t^2)) (f.eval x) ((1-x)*(derivative f).eval x) := by
  have st : t≤ 1 := by apply le_of_mul_le_mul_left _ pm;linarith
  have xt : x≤ t := by nlinarith
  have le : M/a*x ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_one pa]
    linarith [mul_le_mul_of_nonneg_left xt pm.le]
  have he := mode.eq
  obtain ⟨u,w,fu,fw,hu,w0,hw'⟩ :=
    edge_bounds f m a b pa pb he x px.le (by rwa [←eqM])
  rw [←eqM] at hu hw'
  let v := (1-x)*w
  have pv : 0≤ v := mul_nonneg (by linarith) w0
  have av : a*v ≤ M := by
    have vw : v ≤ w := by unfold v; nlinarith
    linarith [(le_div_iff₀ pa).mp (vw.trans hw')]
  have low : (a-M*t)*v ≤ M*u := by
    have l : a*(1-M/a*x)=a-M*x := by field_simp
    apply le_of_mul_le_mul_left _ pa
    linarith only [mul_le_mul_of_nonneg_left av (show 0≤ a-M*t by linarith),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu pa.le) pm.le,
      mul_le_mul_of_nonneg_left xt (sq_nonneg M),congrArg (fun y => M*y) l]
  have t1 := left_sign pa pd pm pt.le (show 0≤ u by linarith) pv ph
    (A:=U-2*M*t) (B:=V-W*t+b*t^2) (C:=L+N*t+J*t^2)
    (by linarith only [ha,mul_le_mul_of_nonneg_right ht pa.le])
    (by nlinarith [mul_le_mul_of_nonneg_right hw pt.le,mul_le_mul_of_nonneg_left st (mul_pos pb pt).le])
    (by linarith only [hl,mul_le_mul_of_nonneg_right hn pt.le,mul_nonneg hj (sq_nonneg t)])
    low ok
  rw [fu,fw]
  apply (mul_nonneg (sq_nonneg (f.coeff 0))
    (add_nonneg (mul_nonneg pi (sq_nonneg u)) (mul_nonneg pz t1))).trans
  apply le_of_eq
  unfold v quad
  ring

theorem ray_sign {I Z A B C t P D : ℝ} (pi : 0≤ I) (pz : 0< Z) (ht : 0< t) (hz : I*t=I*Z)
    (pa : 0< A) (hd : 0≤ I*C+t*(A*C-B^2)) :
    0 ≤ quad (I+Z*A) (Z*B) (Z*C) P D := by
  apply qpos (by positivity)
  apply nonneg_of_mul_nonneg_right _ ht
  apply (mul_nonneg (sq_nonneg Z) hd).trans
  apply le_of_eq
  linear_combination -Z*C*hz

theorem cost {M u i R G δ t d : ℝ}
    (pm : 0< M) (pu : 0≤ u) (pi : 0≤ i) (pr : 0< R) (pδ : 0≤ δ) (pt : 0< t)
    (ht : R ≤ M*t) (hG : δ*M≤ G) (hd : G*(u*R+i*M) ≤ d*R^2) :
    0 ≤ -δ*i-δ*u*t+d*t^2 := by
  have pg : 0≤ G := (mul_nonneg pδ pm.le).trans hG
  have g : δ*R ≤ G*t := by
    linarith only [mul_le_mul_of_nonneg_left ht pδ,mul_le_mul_of_nonneg_right hG pt.le]
  have g' : δ*R^2 ≤ G*M*t^2 := by
    linarith only [mul_le_mul_of_nonneg_right g pr.le,mul_le_mul_of_nonneg_left ht (mul_nonneg pg pt.le)]
  apply nonneg_of_mul_nonneg_right _ (show 0< R^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg t),mul_le_mul_of_nonneg_left g (mul_nonneg pu (mul_pos pr pt).le),
    mul_le_mul_of_nonneg_left g' pi]

theorem main_ray (b U V W L N I J M H u i R G δ t Z : ℝ)
    (pi : 0≤ I) (pb : 0< b) (pH : 0≤ H) (pm : 0< M-b) (pu : 0≤ u) (pi' : 0≤ i)
    (pr : 0< R) (pδ : 0≤ δ)
    (pa : 0< b*U-2*M*(M-b))
    (e0 : I*L= -δ*i) (e1 : U*L-V^2+I*N= -δ*u)
    (e3 : -2*M*J+2*W*b= -2*b*H)
    (c1 : G*(u*R+i*M) ≤ (U*N-2*M*L+2*V*W+I*J)*R^2)
    (c2 : 0 ≤ U*J-2*M*N-W^2-2*V*b-(2*H+b/2)*(b/2))
    (c3 : 0 ≤ U*N-2*M*L+2*V*W+I*J-2*δ*(u+2*i))
    (c4 : 0 ≤ b*(U*N-2*M*L+2*V*W+I*J-2*δ*(u+2*i))+(M-b)*
      (U*J-2*M*N-W^2-2*V*b-(2*H+(M-b))*(M-b)))
    (pt : 0< t) (pz : 0< Z) (hz : I*t=I*Z)
    (ht : R ≤ M*t) (hG : δ*M≤ G) (hb : b*t≤ M-b) (P D : ℝ) :
    0 ≤ quad (I+Z*(U-2*M*t)) (Z*(V-W*t+b*t^2)) (Z*(L+N*t+J*t^2)) P D := by
  have pp : 0< M := by linarith
  apply ray_sign pi pz pt hz
  · apply pos_of_mul_pos_right _ pb.le
    linarith only [pa,mul_le_mul_of_nonneg_left hb pp.le]
  let d := U*N-2*M*L+2*V*W+I*J
  let f := U*J-2*M*N-W^2-2*V*b
  have eq : I*(L+N*t+J*t^2)+t*((U-2*M*t)*(L+N*t+J*t^2)-(V-W*t+b*t^2)^2) =
      -δ*i-δ*u*t+d*t^2+t^3*(f-(2*H+b*t)*(b*t)) := by
    unfold d f
    linear_combination e0+t*e1+t^4*e3
  rw [eq]
  rcases le_total t (1/2) with l|l
  · apply add_nonneg (cost pp pu pi' pr pδ pt ht hG c1)
    apply mul_nonneg (by positivity)
    have e : b*t ≤ b/2 := by nlinarith
    have e' := mul_self_le_mul_self (mul_pos pb pt).le e
    unfold f
    linarith only [c2,e',mul_le_mul_of_nonneg_left e pH]
  have s := tail pt.le (show (0:ℝ)≤ 1 by norm_num) pb pH pm (by simpa using hb) c3 c4
  have l' : 1 ≤ 4*t^2 := by nlinarith
  unfold f d
  linarith only [mul_nonneg (sq_nonneg t) s,
    mul_le_mul_of_nonneg_left l' (mul_nonneg pδ pi'),
    mul_le_mul_of_nonneg_left l (show 0≤ 2*δ*u*t by positivity)]
end
end JFSecond

open Polynomial JacobiFirstIterate JFSecond in
theorem jacobi_fisher_second_regular_tail (U V W L N I J t Z : ℝ)
    (pi : 0≤ I) (piL : I*L≤ 0) (pa : 0< U)
    (d0 : U*L-V^2+I*N ≤ 0)
    (d1 : 0 ≤ I*L+(U*L-V^2+I*N)+(U*N+2*V*W+I*J))
    (d2 : 0 ≤ U*J-W^2)
    (pt : 1≤ t) (pz : 0< Z) (hz : I*t=I*Z) (P D : ℝ) :
    0 ≤ quad (I+Z*U) (Z*(V-W*t)) (Z*(L+N*t+J*t^2)) P D := by
  apply ray_sign pi pz (by linarith) hz pa
  have l : 1 ≤ t^2 := by nlinarith
  have j : t≤ t^2 := by nlinarith
  have g : 0 ≤ t^3 := by have : 0≤ t := (by linarith); positivity
  linarith only [mul_nonneg (sq_nonneg t) d1,mul_nonneg g d2,
    mul_le_mul_of_nonpos_left l piL,mul_le_mul_of_nonpos_left j d0]
