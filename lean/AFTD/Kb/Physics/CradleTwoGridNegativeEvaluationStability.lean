import AFTD.Prelude
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.CradleKernelNormalization
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique

/-!
# cradle_two_grid_negative_evaluation_stability

Topic: classical_mechanics   Node: 200dd6dbba46

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Polarize the energy distortion by the quadratic discriminant for p±s f. Cancel leading coefficients by f=p−cq, use the two orthogonality identities to bound the squared norm of f, and test f against the old lower-degree kernel D. Only the direct pairing p,D on the new grid enters to first order.

On two real grids with nonnegative weights let p,q have degree ≤d, positive squared norms and orthogonality to lower degrees in their respective forms. Suppose the change of every squared norm up to degree d is bounded by e times its old value, 0≤e≤δ≤1/200. Assume p and q do not vanish at −a and the absolute real log of their ratio there is at most δ. Let D of degree <d reproduce evaluation at −a divided by p(−a) on lower degrees in the old form. If e⁴ times the product of old squared norms of p,D is at most δ² and the absolute new pairing of p,D is ≤δ, the old squared norm of p and the new squared norm of q are within factor 1+80δ of each other.
-/

open Finset Polynomial CradleScale
set_option maxHeartbeats 2500000
namespace CradleCompare
open CradleCuts hiding P
variable {n d : ℕ} {x y w z : Vec n} {p q D : ℝ[X]} {a b c e δ : ℝ}

theorem expand (x w : Vec n) (p f : ℝ[X]) (r : ℝ) :
    E w (ev x (p+C r*f)) =
      E w (ev x p)+2*r*proj x w p f+r^2*E w (ev x f) := by
  simp only [E,ev,proj,mul_sum,←sum_add_distrib,eval_add,eval_mul,eval_C]
  exact sum_congr rfl fun _ _ => by ring

theorem polar (change : ∀ f : ℝ[X], f.natDegree ≤ d →
      |E z (ev y f)-E w (ev x f)| ≤ e*E w (ev x f))
    (dp : p.natDegree ≤ d) (dq : q.natDegree ≤ d) :
    (proj y z p q-proj x w p q)^2 ≤ e^2 * E w (ev x p) * E w (ev x q) := by
  have h (t : ℝ) : 0 ≤ e*E w (ev x q)*(t*t) +
      (2*(proj y z p q-proj x w p q))*t + e*E w (ev x p) := by
    have r (s : ℝ) := abs_le.mp (change (p+C s*q)
      ((natDegree_add_le _ _).trans (max_le dp ((natDegree_C_mul_le _ _).trans dq))))
    have h₁ := (r t).1
    have h₂ := (r (-t)).2
    rw [expand,expand] at h₁ h₂
    linarith only [h₁,h₂]
  have u := discrim_le_zero h
  unfold discrim at u
  linarith only [u]

theorem norm_ratio (pa : 0 < a) (pd : 0 ≤ δ) (sd : δ ≤ 1/200)
    {r : ℝ} (nr : r ≠ 0) (lr : |Real.log r| ≤ δ) (cl : |1-c/r| ≤ 3*δ)
    (ch : |c^2*b-a| ≤ 2*δ*a) :
    a ≤ (1+80*δ)*b ∧ b ≤ (1+80*δ)*a := by
  have pr := abs_pos.mpr nr
  have ll := Real.log_le_sub_one_of_pos pr
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr pr)
  rw [Real.log_inv,Real.log_abs] at hh
  rw [Real.log_abs] at ll
  have vl : 1-δ ≤ |r| := by linarith only [(abs_le.mp lr).1,ll]
  have vh : |r| ≤ 1+2*δ := by
    have k : 1-δ ≤ |r|⁻¹ := by linarith only [(abs_le.mp lr).2,hh]
    rw [←one_div,le_div_iff₀ pr] at k
    apply le_of_mul_le_mul_left _ (show 0 < 1-δ by linarith)
    nlinarith only [k,mul_le_mul_of_nonneg_right sd pd,pd]
  have uc : abs (|c|-1) ≤ 4*(2*δ) := by
    have t : abs (|c|-|r|) ≤ 3*δ*|r| := by
      refine (abs_abs_sub_abs_le _ _).trans ?_
      rw [abs_sub_comm,show r-c = (1-c/r)*r by field_simp,abs_mul]
      exact mul_le_mul_of_nonneg_right cl pr.le
    rw [abs_le] at t ⊢
    constructor <;> linarith only [t.1,t.2,vl,vh,mul_le_mul_of_nonneg_left vh pd,
      mul_le_mul_of_nonneg_left sd pd,pd]
  obtain ⟨pc,h,k⟩ := cradle_kernel_normalization pa (by positivity) (by linarith) uc
    (ch.trans (show 2*δ*a ≤ 5*(2*δ)*a by nlinarith))
  rw [mul_comm (c^2),sq_abs,mul_div_cancel_right₀ _ (sq_pos_of_ne_zero (abs_pos.mp pc)).ne'] at h k
  constructor <;> linarith only [h,k]

theorem residual (_pe : 0 ≤ e) (ed : e ≤ δ) (sd : δ ≤ 1/200)
    (pa : 0 < a) {u v : ℝ} (pu : 0 ≤ u) (pv : 0 ≤ v)
    (small : |v-u| ≤ e*u) (fit : v^2 ≤ e^2*a*u) :
    u ≤ 4*e^2*a ∧ v ≤ 4*e^2*a := by
  have h : u ≤ 2*v := by linarith only [(abs_le.mp small).1,
    mul_le_mul_of_nonneg_right (ed.trans sd) pu,pu]
  have k : v ≤ 2*e^2*a := by
    rcases pv.eq_or_lt with l|l
    · rw [←l];positivity
    apply le_of_mul_le_mul_right _ l
    linarith only [fit,mul_le_mul_of_nonneg_left h (show 0 ≤ e^2*a by positivity)]
  constructor <;> linarith only [h,k,pv]

end CradleCompare

theorem cradle_two_grid_negative_evaluation_stability {n d : ℕ}
    {x y w z : Fin (n+1) → ℝ} {p q D : Polynomial ℝ} {a e δ : ℝ}
    (pw : ∀ j, 0 ≤ w j) (pz : ∀ j, 0 ≤ z j)
    (dp : p.natDegree ≤ d) (dq : q.natDegree ≤ d) (dd : D.natDegree < d)
    (op : CradleScale.ort x w p d) (oq : CradleScale.ort y z q d)
    (pp : 0 < CradleScale.E w (CradleScale.ev x p)) (pq : 0 < CradleScale.E z (CradleScale.ev y q))
    (pe : 0 ≤ e) (ed : e ≤ δ) (sd : δ ≤ 1/200)
    (change : ∀ f : Polynomial ℝ, f.natDegree ≤ d →
      |CradleScale.E z (CradleScale.ev y f)-CradleScale.E w (CradleScale.ev x f)| ≤ e*CradleScale.E w (CradleScale.ev x f))
    (np : p.eval (-a) ≠ 0) (nq : q.eval (-a) ≠ 0)
    (log : |Real.log (p.eval (-a)/q.eval (-a))| ≤ δ)
    (rep : ∀ f : Polynomial ℝ, f.natDegree < d → CradleScale.proj x w f D = f.eval (-a)/p.eval (-a))
    (bound : e^4*CradleScale.E w (CradleScale.ev x p)*CradleScale.E w (CradleScale.ev x D) ≤ δ^2)
    (test : |CradleScale.proj y z p D| ≤ δ) :
    CradleScale.E w (CradleScale.ev x p) ≤ (1+80*δ)*CradleScale.E z (CradleScale.ev y q) ∧
    CradleScale.E z (CradleScale.ev y q) ≤ (1+80*δ)*CradleScale.E w (CradleScale.ev x p) := by
  have qd : q.natDegree = d := by
    by_contra h
    have t := oq q (by omega)
    simp only [proj, mul_assoc,←pow_two] at t
    exact pq.ne' t
  have nc : q.coeff d ≠ 0 := by
    rw [←qd]
    apply leadingCoeff_ne_zero.mpr
    intro h
    simp [E,ev,h] at pq
  let c := p.coeff d/q.coeff d
  let f := p-C c*q
  have df : f.natDegree < d := by
    have u : f.natDegree ≤ d :=
      (natDegree_sub_le _ _).trans (max_le dp ((natDegree_C_mul_le _ _).trans dq))
    by_contra h
    have zc : f.coeff d = 0 := by
      simp only [f,coeff_sub,coeff_C_mul,c,div_mul_cancel₀ _ nc,sub_self]
    rw [←show f.natDegree=d by omega] at zc
    have zf := leadingCoeff_eq_zero.mp zc
    rw [zf,natDegree_zero] at h
    omega
  have link (g : ℝ[X]) (dg : g.natDegree < d) : proj y z p g = proj y z f g := by
    have l : proj y z f g = proj y z p g-c*proj y z q g := by
      simp only [proj,f,eval_sub,eval_mul,eval_C,mul_sum,←sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [l,oq g dg,mul_zero,sub_zero]
  have fit := CradleCompare.polar change dp df.le
  rw [link f df,op f df,sub_zero] at fit
  have ef : proj y z f f = E z (ev y f) := by simp only [proj,E,ev,pow_two,mul_assoc]
  rw [ef] at fit
  obtain ⟨u,v⟩ := CradleCompare.residual pe ed sd pp (ep pw _) (ep pz _) (change f df.le) fit
  apply CradleCompare.norm_ratio (c:=c) pp (pe.trans ed) sd (div_ne_zero np nq) log
  · have h := CradleCompare.polar change df.le dd.le
    have k := h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u
      (sq_nonneg e)) (ep pw _))
    have small : |proj y z f D-proj x w f D| ≤ 2*δ := by
      rw [←sq_le_sq₀ (abs_nonneg _) (by linarith : 0 ≤ 2*δ),sq_abs]
      linarith only [k,bound]
    rw [link D dd] at test
    have eq : 1-c/(p.eval (-a)/q.eval (-a)) = proj x w f D := by
      rw [rep f df]
      simp only [f,eval_sub,eval_mul,eval_C]
      field_simp
    rw [eq,abs_le]
    rw [abs_le] at test small
    constructor <;> linarith only [test.1,test.2,small.1,small.2]
  have eq : E z (ev y p) = E z (ev y f)+c^2*E z (ev y q) := by
    have t : p=f+C c*q := (sub_add_cancel p (C c*q)).symm
    have zz : proj y z f q = 0 := by
      rw [←oq f df,proj,proj]
      exact sum_congr rfl fun _ _ => by ring
    conv_lhs => rw [t,CradleCompare.expand,zz,mul_zero,add_zero]
  rw [abs_le]
  have h := abs_le.mp (change p dp)
  constructor <;> linarith only [h.1,h.2,eq,v,ep pz (ev y f),
    mul_le_mul_of_nonneg_right ed pp.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ed.trans sd) pe) pp.le]
