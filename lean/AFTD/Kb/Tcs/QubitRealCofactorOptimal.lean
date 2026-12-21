import AFTD.Prelude
import AFTD.Kb.Tcs.QubitThreefoldPlaneBound
import AFTD.Kb.Tcs.QubitReadoutPencil
import AFTD.Kb.Tcs.QubitCofactorTiltObstruction
import AFTD.Kb.Tcs.QubitPovmNearCoordinateLower
import AFTD.Kb.Tcs.QubitMeasurementCoherence
import AFTD.Kb.Tcs.IsPovm
import AFTD.Kb.Tcs.QubitDiagonalReadoutOfCutBound
import AFTD.Kb.Tcs.MatrixIsometry

/-!
# qubit_real_cofactor_optimal

Topic: quantum   Node: 653bf369c9eb

Provenance: helper lemma. A step toward the Schur complement correction for OP-4063, proposed here following arXiv:2612.14414.

Suppose E is a three-outcome POVM on three complex dimensions. Each Eᵢ is real symmetric with rows (aᵢ,cᵢ,uᵢ), (cᵢ,bᵢ,vᵢ) and (uᵢ,vᵢ,dᵢ). Let hᵢ > 0 satisfy hᵢ²=aᵢbᵢ−cᵢ². Suppose G=Σ adj(Eᵢ)/hᵢ has zero entries in positions (0,2) and (1,2) in zero-based indexing and its leading block has quadratic form strictly below (Σ hᵢ)(x²+y²) on all nonzero real pairs (x,y). Then the sum of hᵢ equals the free coherence.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder MatrixOrder
open Matrix Finset PencilRead TrineRead
namespace QutritCofactor
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

def mat (a b c u v d : ℝ) : Three := !![(a:ℂ),c,u;c,b,v;u,v,d]

lemma herm (a b c u v d : ℝ) : (mat a b c u v d).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [mat]

lemma quad (a b c u v d : ℝ) (ha : 0 < a) (hb : 0 < a*b-c^2)
    (hd : 0 ≤ d*(a*b-c^2)+2*c*u*v-a*v^2-b*u^2) (x y z : ℝ) :
    0 ≤ a*x^2+b*y^2+d*z^2+2*c*x*y+2*u*x*z+2*v*y*z := by
  apply nonneg_of_mul_nonneg_right _ (mul_pos ha hb)
  rw [show a*(a*b-c^2)*(a*x^2+b*y^2+d*z^2+2*c*x*y+2*u*x*z+2*v*y*z)=
    (a*b-c^2)*(a*x+c*y+u*z)^2+((a*b-c^2)*y+(a*v-c*u)*z)^2+
      a*(d*(a*b-c^2)+2*c*u*v-a*v^2-b*u^2)*z^2 by ring]
  exact add_nonneg (add_nonneg (mul_nonneg hb.le (sq_nonneg _)) (sq_nonneg _))
    (mul_nonneg (mul_nonneg ha.le hd) (sq_nonneg _))

lemma ps (a b c u v d : ℝ) (ha : 0 < a) (hb : 0 < a*b-c^2)
    (hd : 0 ≤ d*(a*b-c^2)+2*c*u*v-a*v^2-b*u^2) :
    (mat a b c u v d).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg (herm _ _ _ _ _ _)
  intro x
  rw [Complex.nonneg_iff]
  simp [mat,dotProduct,mulVec,Fin.sum_univ_three]
  constructor
  · linarith only [quad a b c u v d ha hb hd (x 0).re (x 1).re (x 2).re,
      quad a b c u v d ha hb hd (x 0).im (x 1).im (x 2).im]
  · ring

def dot (x y : ℂ) := x.re*y.re+x.im*y.im

lemma comp (a b c u v d : ℝ) (Q : Pair) :
    (Qᴴ * mat a b c u v d * Q).det.re =
      (a*b-c^2)*‖g0 Q‖^2+(b*d-v^2)*‖g1 Q‖^2+(a*d-u^2)*‖g2 Q‖^2+
      2*(c*v-b*u)*dot (g0 Q) (g1 Q)+2*(c*u-a*v)*dot (g0 Q) (g2 Q)+
      2*(u*v-c*d)*dot (g1 Q) (g2 Q) := by
  have e : (Qᴴ * mat a b c u v d * Q).det =
      ((a*b-c^2:ℝ):ℂ)*(conj (g0 Q)*g0 Q)+
      ((b*d-v^2:ℝ):ℂ)*(conj (g1 Q)*g1 Q)+
      ((a*d-u^2:ℝ):ℂ)*(conj (g2 Q)*g2 Q)+
      ((c*v-b*u:ℝ):ℂ)*(conj (g0 Q)*g1 Q+conj (g1 Q)*g0 Q)+
      ((c*u-a*v:ℝ):ℂ)*(conj (g0 Q)*g2 Q+conj (g2 Q)*g0 Q)+
      ((u*v-c*d:ℝ):ℂ)*(conj (g1 Q)*g2 Q+conj (g2 Q)*g1 Q) := by
    simp [mat,det_fin_two,Matrix.mul_apply,Fin.sum_univ_three,g0,g1,g2,ReadCut.minor]
    ring
  rw [e]
  simp [dot,Complex.sq_norm,Complex.normSq_apply,-Complex.ofReal_mul,
    -Complex.ofReal_sub,-Complex.ofReal_pow]
  ring

lemma reBound (A B C f : ℝ) (p : ∀ x y : ℝ, 0 < x^2+y^2 →
    A*x^2+2*B*x*y+C*y^2 < f*(x^2+y^2)) (x y : ℂ) :
    A*‖x‖^2 + C*‖y‖^2 + 2*B*dot x y ≤ f*(‖x‖^2+‖y‖^2) := by
  have ph (s t : ℝ) : A*s^2+2*B*s*t+C*t^2 ≤ f*(s^2+t^2) := by
    rcases lt_or_ge 0 (s^2+t^2) with h|h
    · exact (p _ _ h).le
    · have hs : s=0 := by nlinarith [sq_nonneg t]
      have ht : t=0 := by nlinarith
      simp [hs,ht]
  simp [dot,Complex.sq_norm,Complex.normSq_apply]
  linarith only [ph x.re y.re,ph x.im y.im]

lemma root (x h : ℝ) (hp : 0 < h) (hx : 0 ≤ x) :
    2*Real.sqrt x ≤ h+x/h := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hp]
  nlinarith only [Real.sq_sqrt hx,sq_nonneg (Real.sqrt x-h)]

end
end QutritCofactor
open QutritCofactor

theorem qubit_real_cofactor_optimal (E : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (hE : is_povm 3 E)
    (a b c u v d h : Fin 3 → ℝ)
    (he : ∀ i, E i = !![(a i:ℂ),c i,u i;c i,b i,v i;u i,v i,d i])
    (hp : ∀ i, 0 < h i) (hh : ∀ i, h i^2=a i*b i-c i^2)
    (hx : (∑ i, (c i*v i-b i*u i)/h i) = 0)
    (hy : (∑ i, (c i*u i-a i*v i)/h i) = 0)
    (hz : ∀ x y : ℝ, 0 < x^2+y^2 →
      (∑ i, (b i*d i-v i^2)/h i)*x^2 + 2*(∑ i, (u i*v i-c i*d i)/h i)*x*y +
      (∑ i, (a i*d i-u i^2)/h i)*y^2 < (∑ i, h i)*(x^2+y^2)) :
    (∑ i, h i) = qubit_measurement_coherence E false := by
  have he' (i) : E i = QutritCofactor.mat (a i) (b i) (c i) (u i) (v i) (d i) := he i
  apply le_antisymm
  · refine le_trans (le_of_eq (sum_congr rfl ?_))
      (ReadAround.valueLe E false _ (iso 1 0 (by norm_num) 0) (by simp))
    intro i _
    rw [he i]
    simp [tilt,gain,det_fin_two,Matrix.mul_apply,Fin.sum_univ_three]
    rw [← pow_two,← hh,Real.sqrt_sq (hp i).le]
  · apply csSup_le
    · exact ⟨_,tilt 1 0 0,iso 1 0 (by norm_num) 0,by simp,rfl⟩
    rintro _ ⟨Q,hQ,_,rfl⟩
    have eq : (∑ i, (Qᴴ * E i * Q).det.re / h i) =
        (∑ i, h i)*‖g0 Q‖^2+(∑ i, (b i*d i-v i^2)/h i)*‖g1 Q‖^2+
        (∑ i, (a i*d i-u i^2)/h i)*‖g2 Q‖^2+
        2*(∑ i, (c i*v i-b i*u i)/h i)*dot (g0 Q) (g1 Q)+
        2*(∑ i, (c i*u i-a i*v i)/h i)*dot (g0 Q) (g2 Q)+
        2*(∑ i, (u i*v i-c i*d i)/h i)*dot (g1 Q) (g2 Q) := by
      simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [he',QutritCofactor.comp,← hh]
      have n := (hp i).ne'
      field_simp
    rw [hx,hy] at eq
    have bd := reBound _ _ _ _ hz (g1 Q) (g2 Q)
    have t : (∑ i, (Qᴴ * E i * Q).det.re / h i) ≤ ∑ i, h i := by
      linarith only [eq,bd,congrArg (fun s => (∑ i,h i)*s) (minorsNorm Q hQ)]
    have bnd := sum_le_sum (s:=univ) (fun i _ => QutritCofactor.root (Qᴴ * E i * Q).det.re
      (h i) (hp i) (Complex.nonneg_iff.mp ((hE.1 i).conjTranspose_mul_mul_same Q).det_nonneg).1)
    rw [← Finset.mul_sum,Finset.sum_add_distrib] at bnd
    linarith only [t,bnd]
