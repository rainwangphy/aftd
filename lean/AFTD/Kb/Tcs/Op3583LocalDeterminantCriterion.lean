import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherEndpointsNonneg
import AFTD.Kb.Tcs.Op3583LocalMatrixIdentity
import AFTD.Kb.Tcs.JacobiFisherOutsideNonneg
import AFTD.Kb.Tcs.JacobiFisherRightComparison
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# op3583_local_determinant_criterion

Topic: combinatorics   Node: cf6f88623584

Provenance: helper lemma. OP-3583, arXiv:2612.17520, Conjecture 4.3. Specialize the Jacobi iterates from OP-3727 at a=b=(d−1)/2 to build the angular ladder over the sphere.

For real a≥1/2, b>0 and at least four remaining degrees it suffices to verify just the strict determinant sign of the three-entry polynomial matrix wherever the continuous right comparison barrier is nonpositive. There is no separate condition on a diagonal entry of the matrix. The conclusion is nonnegativity on the whole unit interval.
-/

open JF Polynomial
namespace JFSphere
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 2800

def barrier (a b : ℝ) (p k : ℕ) (x : ℝ) :=
  JFWing.cover x ((a+b+k+1)*x-a) -
    4*x*(1-x)*((p-(k:ℝ)-1)*(p+a+b+1))

lemma vanishing {a b x : ℝ} {m : ℕ} {f : ℝ[X]} (h : Mode a b m f)
    (hx : 0<x) (hx' : x<1) (u : f.eval x=0) (v : (derivative f).eval x=0) :
    f=0 := by
  induction m generalizing a b f with
  | zero =>
    have r := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h.deg)
    rw [r,eval_C] at u
    rw [r,u,map_zero]
  | succ m ih =>
    have s := h.eig
    have e := congrArg (fun z : ℝ[X] => z.eval x) s
    simp only [L,σ,eval_add,eval_mul,eval_sub,eval_X,eval_one,u,v,mul_zero,add_zero] at e
    have h2 := (mul_eq_zero.mp e).resolve_left (mul_pos hx (sub_pos.mpr hx')).ne'
    have d := congrArg derivative s
    rw [lower_deriv] at d
    have dr : L (a+1) (b+1) (derivative f) =
        -C ((m:ℝ)*(m+(a+1)+(b+1)-1))*derivative f := by
      rw [sub_eq_iff_eq_add.mp d]
      simp [derivative_mul];ring
    have hh : Mode (a+1) (b+1) m (derivative f) := by
      refine ⟨(natDegree_derivative_le _).trans (Nat.sub_le_iff_le_add.mpr h.deg),?_⟩
      unfold Q
      rw [dr];ring
    have r := eq_C_of_derivative_eq_zero (ih hh v h2)
    rw [r,eval_C] at u
    rw [r,u,map_zero]

lemma elliptic {A B D u v : ℝ} (det : 0<A*D-B^2)
    (z : A*u^2+2*B*u*v+D*v^2=0) : u=0 ∧ v=0 := by
  constructor
  · by_contra hu
    have e := mul_pos det (sq_pos_of_ne_zero hu)
    nlinarith only [e,sq_nonneg (B*u+D*v),congrArg (fun t => D*t) z]
  · by_contra hv
    have e := mul_pos det (sq_pos_of_ne_zero hv)
    nlinarith only [e,sq_nonneg (A*u+B*v),congrArg (fun t => A*t) z]

lemma nonzero {a b : ℝ} (hb : 0<b) (p k : ℕ) (x : ℝ) (hx : 0<x) (hx' : x<1)
    (det : 0 < (disc (mat a b p k)).eval x) :
    (jacobi_fisher_iterate a b p k).eval x ≠ 0 := by
  intro hz
  let P := shifted_jacobi_polynomial (p/2) b (a-1+(p%2:ℕ))
  have e := congrArg (fun z : ℝ[X] => z.eval x) (op3583_local_matrix_identity a b p k)
  simp only [disc,val,eval_mul,eval_sub,eval_add,eval_pow,eval_ofNat,hz,mul_zero] at det e
  obtain ⟨u,v⟩ := elliptic det e
  have nv : σ.eval x ≠ 0 := by
    simp only [σ,eval_mul,eval_sub,eval_X,eval_one]
    exact (mul_pos hx (sub_pos.mpr hx')).ne'
  have ep : P=0 := vanishing (initialMode a b p) hx hx' u ((mul_eq_zero.mp v).resolve_left nv)
  have hp : P.eval 1 = Ring.choose (↑(p/2:ℕ)+b) (p/2) := by
    unfold P shifted_jacobi_polynomial
    rw [eval_finsetSum,Finset.sum_eq_single 0]
    · simp
    · intro i _ ne; simp [zero_pow ne]
    simp
  rw [ep,eval_zero] at hp
  exact (pos_choose (p/2) b hb).ne hp

lemma right {a b : ℝ} (ha : 1/2≤a) (hb : 0<b) (p k : ℕ)
    (hp : 2≤p) (hk : k+4≤p) (x : ℝ) (hx : 0<x) (hx' : x≤1)
    (u : 0 ≤ barrier a b p k x) :
    0 ≤ (jacobi_fisher_iterate a b p k).eval x := by
  have z : 0 ≤ (a+b+k+1)*x-a := by
    by_contra! hn
    have t : 0 < (p:ℝ)-k-1 := by
      have r : (k:ℝ)+4≤p := by exact_mod_cast hk
      linarith
    have l : 0 ≤ 4*x*(1-x)*(((p:ℝ)-k-1)*(p+a+b+1)) := by
      have : 0 ≤ 1-x := sub_nonneg.mpr hx'
      have : 0<a := by linarith
      positivity
    unfold barrier JFWing.cover at u
    rw [max_eq_right (show 0 ≤ x-((a+b+k+1)*x-a) by linarith)] at u
    nlinarith only [l,u,mul_neg_of_pos_of_neg hx hn]
  apply jacobi_fisher_outside_nonneg a b ha hb p k hp (by omega) x ⟨hx.le,hx'⟩
  dsimp only
  rw [if_pos z]
  exact sub_nonneg.mp u

end
end JFSphere
set_option maxHeartbeats 2300000
set_option maxRecDepth 3000

open Polynomial Finset in
theorem op3583_local_determinant_criterion (a b : ℝ) (ha : 1/2≤a) (hb : 0<b)
    (p k : ℕ) (hp : 2≤p) (hk : k+4≤p)
    (det : ∀ t : ℝ, 0<t → t<1 → JFSphere.barrier a b p k t ≤ 0 →
      0 < (JFSphere.disc (JFSphere.mat a b p k)).eval t)
    (x : ℝ) (hx : x∈Set.Icc (0:ℝ) 1) :
    0 ≤ (jacobi_fisher_iterate a b p k).eval x := by
  have h0 := (jacobi_fisher_endpoints_nonneg a b (by linarith) hb p hp k (by omega)).1
  rcases hx.1.eq_or_lt with r|px
  · rwa [←r]
  by_contra! neg
  let f := jacobi_fisher_iterate a b p k
  let g := JFSphere.barrier a b p k
  have u : g x < 0 := by
    by_contra! e
    exact neg.not_ge (JFSphere.right ha hb p k hp hk x px hx.2 e)
  have v : 0 < g 1 := by
    have l : 0 < b+(k:ℝ)+1 := by positivity
    unfold g JFSphere.barrier JFWing.cover
    rw [mul_one,show a+b+(k:ℝ)+1-a=b+k+1 by ring,
      max_eq_left (show 1-(b+(k:ℝ)+1)≤0 by linarith [Nat.cast_nonneg (α:=ℝ) k])]
    simp only [sub_self,mul_zero,zero_mul,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    positivity
  have c : Continuous g := by
    unfold g JFSphere.barrier JFWing.cover
    fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hx.2 (f.continuous.max c).continuousOn
    (show (0:ℝ) ∈ Set.Icc (max (f.eval x) (g x)) (max (f.eval 1) (g 1)) from
      ⟨max_le neg.le u.le,v.le.trans (le_max_right _ _)⟩)
  change max (f.eval t) (g t)=0 at he
  have pp := px.trans_le ht.1
  have q : g t ≤ 0 := (le_max_right _ _).trans he.le
  have lt : t < 1 := ht.2.lt_of_ne (by intro e;rw [e] at q;exact v.not_ge q)
  apply JFSphere.nonzero hb p k t pp lt (det t pp lt q)
  apply le_antisymm ((le_max_left _ _).trans he.le)
  by_contra! n
  have d : 0 ≤ g t := le_of_not_gt (fun l => (max_lt n l).ne he)
  exact n.not_ge (JFSphere.right ha hb p k hp hk t pp ht.2 d)
