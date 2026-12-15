import AFTD.Prelude
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.CradleGridProjection
import AFTD.Kb.Physics.CradleKernelNormalization
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique

/-!
# cradle_signed_reproducing_polynomial_stability

Topic: classical_mechanics   Node: a374ea0d1e83

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Let p have degree at most d, equal one at zero and be orthogonal to lower degrees on a finite real grid with nonnegative weights w. Let K reproduce evaluation at zero for the lower degrees and a>0 be the squared norm of p. Change weights to z≥w/2 and bound (w−z)² by w h, with h nonnegative. Assume the h-weighted energies of p and K are at most ea and e/a, and the signed sums of (w−z) times p² and pK are bounded in absolute value by ea and e, with 0≤e≤1/100. Then a polynomial similarly normalized and orthogonal for z exists and its squared norm and a bound each other within factor 1+40e, independently of the grid size and scale range.
-/

namespace CradleEdge
open Finset Polynomial CradleScale
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {w z h : Vec n}

theorem mixed (pw : ∀ i, 0 ≤ w i) (ph : ∀ i, 0 ≤ h i)
    (sq : ∀ i, (w i-z i)^2 ≤ w i*h i) (p q : Vec n) :
    |∑ i, (w i-z i)*p i*q i|^2 ≤ E h p * E w q := by
  have t (i) : |(w i-z i)*p i*q i| ≤
      Real.sqrt (h i*(p i)^2)*Real.sqrt (w i*(q i)^2) := by
    rw [←Real.sqrt_mul (mul_nonneg (ph i) (sq_nonneg _)),←Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    linarith only [mul_le_mul_of_nonneg_right (sq i) (mul_nonneg (sq_nonneg (p i)) (sq_nonneg (q i)))]
  refine (pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun i _ => t i))) 2).trans ?_
  have a := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (h i*(p i)^2))
    (fun i => Real.sqrt (w i*(q i)^2))
  simpa only [E,Real.sq_sqrt (mul_nonneg (ph _) (sq_nonneg _)),
    Real.sq_sqrt (mul_nonneg (pw _) (sq_nonneg _))] using a

end
end CradleEdge

open Finset Polynomial CradleScale

theorem cradle_signed_reproducing_polynomial_stability {n d : ℕ} {x w z h K : Fin (n+1) → ℝ}
    {p : Polynomial ℝ} {a e : ℝ}
    (pw : ∀ i, 0 ≤ w i) (ph : ∀ i, 0 ≤ h i)
    (lo : ∀ i, w i ≤ 2*z i) (sq : ∀ i, (w i-z i)^2 ≤ w i*h i)
    (dp : p.natDegree ≤ d) (p0 : p.eval 0 = 1) (op : CradleScale.ort x w p d)
    (rep : ∃ g : Polynomial ℝ, (g = 0 ∨ g.natDegree < d) ∧ ∀ i, g.eval (x i) = K i)
    (ker : ∀ f : Polynomial ℝ, f.natDegree < d →
      (∑ i, w i*f.eval (x i)*K i) = f.eval 0)
    (pa : 0 < a) (ep : CradleScale.E w (CradleScale.ev x p) = a)
    (pe : 0 ≤ e) (se : e ≤ 1/100)
    (hp : CradleScale.E h (CradleScale.ev x p) ≤ e*a)
    (hk : a*CradleScale.E h K ≤ e)
    (sp : |∑ i, (w i-z i)*p.eval (x i)^2| ≤ e*a)
    (sk : |∑ i, (w i-z i)*p.eval (x i)*K i| ≤ e) :
    ∃ q : Polynomial ℝ, q.eval 0 = 1 ∧ q.natDegree ≤ d ∧ CradleScale.ort x z q d ∧
      a ≤ (1+40*e)*CradleScale.E z (CradleScale.ev x q) ∧
      CradleScale.E z (CradleScale.ev x q) ≤ (1+40*e)*a := by
  have pz (i) : 0 ≤ z i := by linarith [pw i,lo i]
  obtain ⟨f,hf,oq⟩ := cradle_grid_projection (d:=d) x z pz p
  have r := ort_zero op f hf
  have l := ort_zero oq f hf
  have k : (∑ i, w i*f.eval (x i)*K i) = f.eval 0 := by
    rcases hf with e|e
    · simp [e]
    exact ker f e
  let B := E w (ev x f)
  let C := E z (ev x f)
  have bp : 0 ≤ B := CradleScale.ep pw _
  have cp : 0 ≤ C := CradleScale.ep pz _
  have bc : B ≤ 2*C := ec lo _
  have t : ∑ i, (w i-z i)*p.eval (x i)*f.eval (x i) = -C := by
    simp only [proj,eval_sub] at r l
    rw [show (∑ i, (w i-z i)*p.eval (x i)*f.eval (x i)) =
      (∑ i, w i*p.eval (x i)*f.eval (x i)) -
      (∑ i, z i*(p.eval (x i)-f.eval (x i))*f.eval (x i)) - C by
        unfold C E ev
        rw [←sum_sub_distrib,←sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring,r,l]; ring
  have c : C ≤ 2*e*a := by
    have b := CradleEdge.mixed pw ph sq (ev x p) (ev x f)
    unfold ev at b
    rw [t,sq_abs] at b
    have u := b.trans (mul_le_mul hp bc bp (mul_nonneg pe pa.le))
    change (-C)^2 ≤ e*a*(2*C) at u
    nlinarith only [u,cp,mul_nonneg pe pa.le]
  have small : |∑ i, (w i-z i)*K i*f.eval (x i)| ≤ 2*e := by
    have u := CradleEdge.mixed pw ph sq K (ev x f)
    have b : B ≤ 4*e*a := by linarith only [bc,c]
    have g := u.trans (mul_le_mul_of_nonneg_left b (CradleScale.ep ph K))
    have t' := mul_le_mul_of_nonneg_left hk pe
    change |∑ i, (w i-z i)*K i*f.eval (x i)|^2 ≤ E h K*(4*e*a) at g
    nlinarith only [g,t',pe]
  have bridge : (∑ i, z i*(p.eval (x i)-f.eval (x i))*K i) = 0 := by
    obtain ⟨g,hg,gv⟩ := rep
    simpa only [proj,eval_sub,gv] using ort_zero oq g hg
  have ff : |f.eval 0| ≤ 4*e := by
    have h : f.eval 0 =
        -(∑ i, (w i-z i)*p.eval (x i)*K i) + ∑ i, (w i-z i)*K i*f.eval (x i) := by
      rw [← k]
      have kz : (∑ i, w i*p.eval (x i)*K i) = 0 := by
        obtain ⟨g,hg,gv⟩ := rep
        simpa only [proj,gv] using ort_zero op g hg
      calc
        _ = -(∑ i, (w i-z i)*p.eval (x i)*K i) + (∑ i, (w i-z i)*K i*f.eval (x i)) +
            (∑ i, w i*p.eval (x i)*K i) - ∑ i, z i*(p.eval (x i)-f.eval (x i))*K i := by
          rw [←sum_neg_distrib,←sum_add_distrib,←sum_add_distrib,←sum_sub_distrib]
          exact sum_congr rfl fun i _ => by ring
        _ = _ := by rw [kz,bridge];ring
    rw [h]
    exact (abs_add_le _ _).trans (by rw [abs_neg];linarith)
  have e1 : E z (ev x (p-f)) = a - (∑ i, (w i-z i)*p.eval (x i)^2) - C := by
    rw [←ep]
    have h : E z (ev x (p-f)) = E w (ev x p) - (∑ i, (w i-z i)*p.eval (x i)^2) - C -
        2*(∑ i, z i*(p.eval (x i)-f.eval (x i))*f.eval (x i)) := by
      unfold C E ev
      rw [←sum_sub_distrib,←sum_sub_distrib,mul_sum,←sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [eval_sub];ring
    simp only [proj,eval_sub] at l
    rw [h,l];ring
  have eb : |E z (ev x (p-f))-a| ≤ 5*e*a := by
    rw [e1,abs_le]
    constructor <;> linarith only [(abs_le.mp sp).1,(abs_le.mp sp).2,c,cp,mul_nonneg pe pa.le]
  have ue : |(p-f).eval 0-1| ≤ 4*e := by simpa [p0] using ff
  obtain ⟨up,lo',hi'⟩ := cradle_kernel_normalization pa pe se ue eb
  let u := (p-f).eval 0
  let q := Polynomial.C u⁻¹*(p-f)
  have ne : u ≠ 0 := up.ne'
  have en : E z (ev x q) = E z (ev x (p-f))/u^2 := by
    rw [E,E,sum_div]
    apply sum_congr rfl
    intro i _
    unfold ev q
    rw [eval_mul,eval_C];field_simp
  refine ⟨q,?_,?_,?_,by rw [en];exact lo',by rw [en];exact hi'⟩
  · unfold q
    rw [eval_mul,eval_C];exact inv_mul_cancel₀ ne
  · apply (natDegree_C_mul_le _ _).trans
    exact natDegree_sub_le _ _ |>.trans (max_le dp (by rcases hf with h|h; simp [h]; exact h.le))
  intro g hg
  calc
    _ = u⁻¹*proj x z (p-f) g := by
      unfold proj q
      rw [mul_sum];exact sum_congr rfl fun i _ => by rw [eval_mul,eval_C];ring
    _ = 0 := by rw [oq g hg,mul_zero]
