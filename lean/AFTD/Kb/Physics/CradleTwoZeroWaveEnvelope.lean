import AFTD.Prelude
import AFTD.Kb.Physics.CradleTentQuadrature
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# cradle_two_zero_wave_envelope

Topic: classical_mechanics   Node: c0a6a6add962

Provenance: helper lemma. OP-3551 campaign on uniform contrast for the inverse method of arXiv:2008.01685, Sections III–V. Split the quadrature into a local part and a tail controlled by its second moment. Impose the two interpolation constraints by factors 1−T_M(X)/T_M(1+cq) for c equal to 1 or 2, using the quadratic growth of the Chebyshev polynomial beyond one.

For M≥1, q>0 with M²q≥1 and any real function f bounded by one in absolute value, there are real polynomials P,Q of degrees at most 4M and less than 4M respectively, both vanishing at 1+q and 1+2q. The function p(x)=P(cos x)+Q(cos x)sin x is bounded by four in absolute value. At every x, if |f(y)−f(x)|≤ε whenever the chord between x and y has length ≤δ, with δ>0 and ε≥0, then |p(x)−f(x)|≤ε+48/(Mδ)²+3/(M²q).
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3200
namespace CradleLocalize
open Finset Real Polynomial Polynomial.Chebyshev
noncomputable section

lemma grow (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    let t (i : ℕ) := (T ℝ (i:ℤ)).eval (1+x)
    1+n^2*x ≤ t n ∧ (2*n+1)*x ≤ t (n+1)-t n := by
  intro t
  induction n with
  | zero => simp [t]
  | succ n ih =>
    have hr : t (n+1+1) = 2*(1+x)*t (n+1)-t n := by
      unfold t
      rw [show ((n+1+1:ℕ):ℤ) = (n:ℤ)+2 by omega,T_add_two]
      simp
    have he : 1+((n:ℝ)+1)^2*x ≤ t (n+1) := by linarith
    have ht : 1 ≤ t (n+1) := by nlinarith [mul_nonneg (sq_nonneg ((n:ℝ)+1)) hx]
    push_cast
    exact ⟨he,by linarith [mul_le_mul_of_nonneg_right ht hx]⟩

lemma lock (M : ℕ) (q : ℝ) (pq : 0 < q) (hm : 1 ≤ (M:ℝ)^2*q) :
    ∃ H : Polynomial ℝ, H.natDegree ≤ 2*M ∧ H.eval (1+q)=0 ∧ H.eval (1+2*q)=0 ∧
      ∀ x : ℝ, |H.eval (Real.cos x)-1| ≤ 3/((M:ℝ)^2*q) := by
  let P := T ℝ M
  let A := P.eval (1+q)
  let B := P.eval (1+2*q)
  let C₀ := (M:ℝ)^2*q
  have ha : C₀ ≤ A := by
    have h : 1+C₀ ≤ A := (grow M q pq.le).1
    linarith
  have hb : C₀ ≤ B := by
    have h : 1+(M:ℝ)^2*(2*q) ≤ B := (grow M (2*q) (by positivity)).1
    unfold C₀
    linarith
  have pc : 0 < C₀ := lt_of_lt_of_le zero_lt_one hm
  have pa := pc.trans_le ha
  have pb := pc.trans_le hb
  have hd (r : ℝ) : (1-C r*P).natDegree ≤ M :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp [P])))
  refine ⟨(1-C A⁻¹*P)*(1-C B⁻¹*P),natDegree_mul_le.trans
    (le_trans (Nat.add_le_add (hd _) (hd _)) (by omega)),?_,?_,?_⟩
  · rw [eval_mul,eval_sub,eval_one,eval_mul,eval_C,inv_mul_cancel₀ pa.ne',sub_self,zero_mul]
  · rw [eval_mul,eval_sub,eval_sub,eval_one,eval_mul,eval_mul,eval_C,eval_C,
      inv_mul_cancel₀ pb.ne',sub_self,mul_zero]
  intro x
  let y := P.eval (Real.cos x)
  have hy : |y| ≤ 1 := by unfold y P; rw [T_real_cos];exact Real.abs_cos_le_one _
  have hh (r : ℝ) (h : C₀ ≤ r) : |r⁻¹*y| ≤ 1/C₀ := by
    rw [abs_mul,abs_inv,abs_of_pos (pc.trans_le h),one_div]
    exact (mul_le_of_le_one_right (by have := pc.trans_le h; positivity) hy).trans ((by simpa only [one_div] using one_div_le_one_div_of_le pc h : r⁻¹ ≤ C₀⁻¹) |>.trans
      (by simp))
  have h1 := hh A ha
  have h2 := hh B hb
  have h3 : 1/C₀ ≤ 1 := by rw [div_le_iff₀ pc]; simpa using hm
  have h4 : |A⁻¹*y*(B⁻¹*y)| ≤ 1/C₀ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h2.trans h3)).trans h1
  simp only [eval_mul,eval_sub,eval_C,eval_one]
  change |(1-A⁻¹*y)*(1-B⁻¹*y)-1| ≤ 3/C₀
  rw [show 3/C₀=3*(1/C₀) by ring]
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp h1,abs_le.mp h2,abs_le.mp h4])

end
end CradleLocalize

theorem CradleLocalize.basic (M : ℕ) (pm : 1 ≤ M)
    (f : ℝ → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∃ P Q : Polynomial ℝ, P.natDegree ≤ 2*M ∧ Q.natDegree < 2*M ∧
      ∀ x : ℝ,
        let p := P.eval (Real.cos x) + Q.eval (Real.cos x)*Real.sin x
        let E := fun t : ℝ => Complex.exp (↑t*Complex.I)
        |p| ≤ 1 ∧ ∀ δ ε : ℝ, 0 < δ → 0 ≤ ε →
          (∀ y : ℝ, ‖E x-E y‖ ≤ δ → |f x-f y| ≤ ε) →
            |p-f x| ≤ ε + 48/((M:ℝ)*δ)^2 := by
  let J := Finset.Icc (-(M:ℤ)) (M:ℤ)
  let y := fun k : ℤ => -(2*Real.pi*((k:ℝ)/(2*M+1)))
  let E := fun x : ℝ => Complex.exp (↑x*Complex.I)
  obtain ⟨w,pw,sw,hw,hpoly⟩ := cradle_tent_quadrature M pm
  obtain ⟨P,Q,hp,hq,eq⟩ := hpoly (fun k => f (y k))
  have bound (x : ℝ) : |P.eval (Real.cos x) + Q.eval (Real.cos x)*Real.sin x| ≤ 1 := by
    rw [← eq]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum ?_).trans (sw x).le
    intro k _
    rw [abs_mul,abs_of_nonneg (pw x k)]
    exact mul_le_of_le_one_left (pw x k) (hf _)
  refine ⟨P,Q,hp,hq,?_⟩
  intro x
  refine ⟨bound x,?_⟩
  intro δ ε pd pe he
  have point (k : ℤ) :
      |(f (y k)-f x)*w x k| ≤ ε*w x k + 2/δ^2*(w x k * ‖E x-E (y k)‖^2) := by
    rw [abs_mul,abs_of_nonneg (pw x k),abs_sub_comm]
    by_cases h : ‖E x-E (y k)‖ ≤ δ
    · exact (mul_le_mul_of_nonneg_right (he _ h) (pw x k)).trans
        (le_add_of_nonneg_right (by have := pw x k; positivity))
    have ho : |f x-f (y k)| ≤ 2 := (abs_sub _ _).trans (by linarith [hf x,hf (y k)])
    have u : 2 ≤ 2/δ^2*‖E x-E (y k)‖^2 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      nlinarith
    apply le_trans (mul_le_mul_of_nonneg_right (ho.trans u) (pw x k))
    linarith only [mul_nonneg pe (pw x k)]
  have diff : P.eval (Real.cos x) + Q.eval (Real.cos x)*Real.sin x - f x =
      ∑ k ∈ J, (f (y k)-f x)*w x k := by
    simp only [sub_mul,sum_sub_distrib,← mul_sum,J,sw,mul_one]
    rw [eq]
  change |P.eval (Real.cos x) + Q.eval (Real.cos x)*Real.sin x - f x| ≤ _
  rw [diff]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine (sum_le_sum (fun k _ => point k)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,sw,mul_one]
  apply add_le_add_right
  have hh := hw x
  change (M:ℝ)^2 * (∑ k ∈ J, w x k * ‖E x-E (y k)‖^2) ≤ 24 at hh
  have pp : 0 < (M:ℝ) := by positivity
  field_simp
  linarith

theorem cradle_two_zero_wave_envelope (M : ℕ) (pm : 1 ≤ M)
    (q : ℝ) (pq : 0 < q) (hm : 1 ≤ (M:ℝ)^2*q)
    (f : ℝ → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∃ P Q : Polynomial ℝ, P.natDegree ≤ 4*M ∧ Q.natDegree < 4*M ∧
      P.eval (1+q)=0 ∧ P.eval (1+2*q)=0 ∧ Q.eval (1+q)=0 ∧ Q.eval (1+2*q)=0 ∧
      ∀ x : ℝ,
        let p := P.eval (Real.cos x) + Q.eval (Real.cos x)*Real.sin x
        let E := fun t : ℝ => Complex.exp (↑t*Complex.I)
        |p| ≤ 4 ∧ ∀ δ ε : ℝ, 0 < δ → 0 ≤ ε →
          (∀ y : ℝ, ‖E x-E y‖ ≤ δ → |f x-f y| ≤ ε) →
            |p-f x| ≤ ε + 48/((M:ℝ)*δ)^2 + 3/((M:ℝ)^2*q) := by
  obtain ⟨P,Q,hp,hq,app⟩ := CradleLocalize.basic M pm f hf
  obtain ⟨H,hd,h1,h2,hh⟩ := CradleLocalize.lock M q pq hm
  refine ⟨H*P,H*Q,Polynomial.natDegree_mul_le.trans (by omega),Polynomial.natDegree_mul_le.trans_lt (by omega),
    by rw [Polynomial.eval_mul,h1,zero_mul],by rw [Polynomial.eval_mul,h2,zero_mul],
    by rw [Polynomial.eval_mul,h1,zero_mul],by rw [Polynomial.eval_mul,h2,zero_mul],?_⟩
  intro x
  dsimp only
  rw [Polynomial.eval_mul,Polynomial.eval_mul,mul_assoc,← mul_add]
  obtain ⟨hx,he⟩ := app x
  let z := P.eval (Real.cos x)+Q.eval (Real.cos x)*Real.sin x
  let r := H.eval (Real.cos x)
  have hn : |r*z-z| ≤ 3/((M:ℝ)^2*q) := by
    rw [← sub_one_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans (hh x)
  constructor
  · have hu : 3/((M:ℝ)^2*q) ≤ 3 := by rw [div_le_iff₀ (by positivity)]; linarith
    change |r*z| ≤ 4
    have h' : |z| ≤ 1 := hx
    linarith only [abs_sub_abs_le_abs_sub (r*z) z,hn,hu,h']
  intro δ ε pd pe hg
  exact (abs_sub_le (r*z) z (f x)).trans (by rw [add_comm]; exact add_le_add (he δ ε pd pe hg) hn)
