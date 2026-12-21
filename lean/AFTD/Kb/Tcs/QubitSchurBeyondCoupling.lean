import AFTD.Prelude
import AFTD.Kb.Tcs.QubitRealCofactorOptimal
import AFTD.Kb.Tcs.QubitReadoutSchurDeterminant
import AFTD.Kb.Tcs.QubitCofactorTiltObstruction
import AFTD.Kb.Tcs.QubitMeasurementCoherenceNonneg
import AFTD.Kb.Tcs.QubitMeasurementCoherence
import AFTD.Kb.Tcs.IsPovm
import AFTD.Kb.Tcs.QubitReadoutPencil

/-!
# qubit_schur_beyond_coupling

Topic: quantum   Node: 32150a345dc2

Provenance: original. Related work: OP-4063, proposed here after arXiv:2612.14414, Theorem 1 and Proposition 3, and quant-ph/0403092, Proposition 4. These concern exact recovery below the dimension threshold and fidelity at fixed encoding. The earlier coupling bound for this proposed question did not include residuals.

There is a three-outcome POVM E on three complex dimensions in the complex span of the identity and Hermitian A,B with respective leading blocks diag(1,−1) and [[0,1],[1,0]]. The first two effects have independent pairs of leading diagonal difference and upper off-diagonal coefficient. The first two coordinates attain the positive free coherence F. For every real unit pair (x,y) the squared norm of the first two entries of the last column of xA+yB is strictly less than two. Yet the readable coherence is at least 5F/6.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder MatrixOrder
open Matrix Finset PencilRead
namespace QutritCofactor
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

lemma residual (a b c s j : ℝ) (h : 0 < s*a-j^2)
    (g : (s*c)^2 < (s*a-j^2)*(s*b-j^2)) (x y : ℝ) (w : x^2+y^2=1) :
    j^2 ≤ s*(x^2*a+x*y*(c+c)+y^2*b) := by
  have t := CofactorTilt.pd h g x y (by linarith)
  linarith only [t,congrArg (fun u => j^2*u) w]

lemma matSpan (a b c u v d p q r s e w : ℝ) (hu : u=p*((a-b)/2)+q*c)
    (hv : v=r*((a-b)/2)+s*c) (hd : d=(a+b)/2+e*((a-b)/2)+w*c) :
    ∃ α β γ : ℂ, mat a b c u v d=α • (1:Three)+β • mat 1 (-1) 0 p r e+γ • mat 0 0 1 q s w := by
  refine ⟨((a+b)/2:ℝ),((a-b)/2:ℝ),c,?_⟩
  rw [hu,hv,hd]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [mat] <;> ring

lemma unitSum (a b c u v d : Fin 3 → ℝ)
    (ha : (∑ i,a i)=1) (hb : (∑ i,b i)=1) (hd : (∑ i,d i)=1)
    (hc : (∑ i,c i)=0) (hu : (∑ i,u i)=0) (hv : (∑ i,v i)=0) :
    ∑ i, mat (a i) (b i) (c i) (u i) (v i) (d i) = 1 := by
  ext j k : 1
  fin_cases j <;> fin_cases k <;>
    simp [Matrix.sum_apply,mat,← Complex.ofReal_sum,ha,hb,hd,hc,hu,hv]

lemma closedLower (Z F : ℝ) (hZ : 0 ≤ Z) (hF : 0 ≤ F)
    (z : (1999/1000)*F^2+(107/1000)^2 ≤ (1+1999/1000)*Z^2)
    (f : F ≤ 366/1000) : (5/6)*F ≤ Z := by
  apply le_of_sq_le_sq _ hZ
  nlinarith [pow_le_pow_left₀ hF f 2]

end
end QutritCofactor
open QutritCofactor

set_option maxHeartbeats 4800000
set_option maxRecDepth 5000

theorem qubit_schur_beyond_coupling :
    ∃ (E : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) (A B : Matrix (Fin 3) (Fin 3) ℂ),
      is_povm 3 E ∧ A.IsHermitian ∧ B.IsHermitian ∧
      (∀ i, ∃ a b d : ℂ, E i = a • (1 : Matrix (Fin 3) (Fin 3) ℂ) + b • A + d • B) ∧
      A 0 0 = 1 ∧ A 1 1 = -1 ∧ A 0 1 = 0 ∧ B 0 0 = 0 ∧ B 1 1 = 0 ∧ B 0 1 = 1 ∧
      (E 0 0 0 - E 0 1 1)*E 1 0 1 ≠ (E 1 0 0 - E 1 1 1)*E 0 0 1 ∧
      (∑ i, Real.sqrt (E i 0 0 * E i 1 1 - E i 0 1 * E i 1 0).re) =
        qubit_measurement_coherence E false ∧
      0 < qubit_measurement_coherence E false ∧
      (∀ x y : ℝ, x^2+y^2=1 →
        ‖(x:ℂ)*A 0 2+y*B 0 2‖^2 + ‖(x:ℂ)*A 1 2+y*B 1 2‖^2 < 2) ∧
      (5/6)*qubit_measurement_coherence E false ≤ qubit_measurement_coherence E true := by
  let a : Fin 3 → ℝ := ![8/429,5016453189182685419562462367/11720316188951356170517022976,2161767441638810336282339019/3906772062983785390172340992]
  let b : Fin 3 → ℝ := ![150615368/245838021,2422105086952035269933935065/15627088251935141560689363968,6242008956531995039556939502052173/26865261887049542808634437997495296]
  let c : Fin 3 → ℝ := ![0,1005615760983319325126658157/3906772062983785390172340992,-1005615760983319325126658157/3906772062983785390172340992]
  let u : Fin 3 → ℝ := ![5/221,582097046175099589040827929403/1648715194686473988864493034240,-10529771013702259932488110582251/28028158309670057810696381582080]
  let v : Fin 3 → ℝ := ![-411/980,1400502223036260926755942581651/6594860778745895955457972136960,1365301634172477070890206957421/6594860778745895955457972136960]
  let d : Fin 3 → ℝ := ![28/89,263/903,31676/80367]
  let h : Fin 3 → ℝ := ![34712/324753,71227530069531030298047133/7813544125967570780344681984,1950399061474480186887203555/7813544125967570780344681984]
  let p : ℝ := -31517695/413754432
  let q : ℝ := 305905859304928938809110095069318561779249/216643481582905758111262796946194185720320
  let r : ℝ := 863584843/611582720
  let s : ℝ := 4877798153988578001297409643419767677663/64045433469456302548729273305360573757440
  let e : ℝ := 5731183/1624594608
  let w : ℝ := -4807254430369831901489523584386210117/1685996917189743508856342727206902814592
  let σ : Fin 3 → ℝ := ![0,0,129/1000]
  let j : Fin 3 → ℝ := ![0,0,107/1000]
  let A := mat 1 (-1) 0 p r e
  let B := mat 0 0 1 q s w
  let E := fun i => mat (a i) (b i) (c i) (u i) (v i) (d i)
  let M := fun i => mat (a i) (b i) (c i) (u i) (v i) (d i-σ i)
  have ha : ∀ i, 0 < a i := by intro i; fin_cases i <;> norm_num [a,CofactorTilt.third]
  have hb : ∀ i, 0 < a i*b i-c i^2 := by
    intro i; fin_cases i <;> norm_num [a,b,c,CofactorTilt.third]
  have hE : is_povm 3 E := by
    constructor
    · intro i
      apply ps _ _ _ _ _ _ (ha i) (hb i)
      fin_cases i <;> norm_num [a,b,c,d,u,v,CofactorTilt.third]
    · apply unitSum a b c u v d <;> norm_num [a,b,c,d,u,v,Fin.sum_univ_three,CofactorTilt.third]
  have hM (i : Fin 3) : (M i).PosSemidef := by
    apply ps _ _ _ _ _ _ (ha i) (hb i)
    fin_cases i <;> norm_num [a,b,c,d,u,v,σ,CofactorTilt.third]
  have heq (i : Fin 3) : E i = M i + diagonal ![0,0,(σ i:ℂ)] := by
    ext x y : 1
    fin_cases x <;> fin_cases y <;> simp [E,M,mat]
  have hh (i : Fin 3) : h i^2=a i*b i-c i^2 := by
    fin_cases i <;> norm_num [a,b,c,h,CofactorTilt.third]
  have hp (i : Fin 3) : 0 < h i := by fin_cases i <;> norm_num [h,CofactorTilt.third]
  have hz : (∑ i, h i)=qubit_measurement_coherence E false := by
    refine qubit_real_cofactor_optimal E hE a b c u v d h (fun _ => rfl) hp hh ?_ ?_ ?_
    · norm_num [Fin.sum_univ_three,CofactorTilt.third,b,c,v,u,h]
    · norm_num [Fin.sum_univ_three,CofactorTilt.third,a,c,u,v,h]
    · intro x y hx
      refine CofactorTilt.deficit _ _ _ _ _ _ ?_ ?_ hx <;>
        norm_num [Fin.sum_univ_three,CofactorTilt.third,a,b,c,d,h,u,v]
  have hm : (∑ i, Real.sqrt (E i 0 0 * E i 1 1 - E i 0 1 * E i 1 0).re) =
      qubit_measurement_coherence E false := by
    rw [← hz]
    apply sum_congr rfl
    intro i _
    simp [E,mat]
    rw [← pow_two,← hh,Real.sqrt_sq (hp i).le]
  have sp (i : Fin 3) : ∃ α β γ : ℂ, E i = α • (1:Three)+β • A+γ • B := by
    apply matSpan
    all_goals fin_cases i <;> norm_num [a,b,c,d,u,v,p,q,r,s,e,w,CofactorTilt.third]
  refine ⟨E,A,B,hE,herm _ _ _ _ _ _,herm _ _ _ _ _ _,sp,
    by simp [A,mat],by simp [A,mat],by simp [A,mat],by simp [B,mat],by simp [B,mat],by simp [B,mat],
    ?_,hm,?_,?_,?_⟩
  · intro hf
    have hbad := congrArg Complex.re hf
    norm_num [E,mat,a,b,c] at hbad
  · rw [← hz]
    exact Finset.sum_pos (fun i _ => hp i) univ_nonempty
  · intro x y hw
    have hc := CofactorTilt.contraction p q r s (by norm_num [p,r]) (by norm_num [p,q,r,s]) x y hw
    simp [A,B,mat,Complex.sq_norm,Complex.normSq_apply]
    linarith only [hc]
  · have he := qubit_readout_schur_determinant E A B (herm _ _ _ _ _ _) (herm _ _ _ _ _ _)
      sp (by simp [A,mat]) (by simp [A,mat]) (by simp [A,mat])
      (by simp [B,mat]) (by simp [B,mat]) (by simp [B,mat])
      (δ:=1999/1000) (by norm_num) (by change p*s-q*r ≤ -(1999/1000); norm_num [p,q,r,s]) M σ j hM heq
      (by
        intro x y hw i
        simp [M,mat]
        fin_cases i
        · norm_num [j,σ]
        · norm_num [j,σ]
        · exact residual _ _ _ _ _ (by norm_num [σ,a,j,CofactorTilt.third])
            (by norm_num [σ,a,b,c,j,CofactorTilt.third]) x y hw) hm
    apply closedLower _ _ (qubit_measurement_coherence_nonneg E true)
      (qubit_measurement_coherence_nonneg E false)
    · simpa [j,Fin.sum_univ_three,CofactorTilt.third] using he
    · rw [← hz]
      norm_num [h,Fin.sum_univ_three,CofactorTilt.third]
