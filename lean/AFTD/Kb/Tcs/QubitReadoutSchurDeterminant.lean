import AFTD.Prelude
import AFTD.Kb.Tcs.QubitReadoutResidualPencil
import AFTD.Kb.Tcs.QubitReadoutCouplingDeterminant
import AFTD.Kb.Tcs.QubitMeasurementCoherenceUnitaryConj
import AFTD.Kb.Tcs.QubitMeasurementCoherence
import AFTD.Kb.Tcs.QubitReadoutPencil

/-!
# qubit_readout_schur_determinant

Topic: quantum   Node: e42d66f93f23

Provenance: original. Related work: OP-4063, proposed here after arXiv:2612.14414, Theorem 1 and Proposition 3, and quant-ph/0403092, Proposition 4. These concern exact recovery below the dimension threshold and fidelity at fixed encoding. The earlier coupling bound for this proposed question did not include residuals.

Write F and Z for qubit_measurement_coherence with the flag false and true, respectively. Let E be a triple of complex 3 by 3 matrices, each in the complex span of the identity and two Hermitian matrices A,B with respective leading blocks diag(1,−1) and [[0,1],[1,0]]. Assume Re(A₀₂) Re(B₁₂)−Re(B₀₂) Re(A₁₂) ≤ −δ for δ>0, indexing from zero. Suppose the sum of the square roots of the real parts of the leading 2 by 2 determinants of Eᵢ equals F(E). Write Eᵢ=Mᵢ+diag(0,0,σᵢ) with Mᵢ positive semidefinite and σᵢ real. Let dᵢ be real with dᵢ² ≤ σᵢ Re(v* Cᵢ v) for every real unit two-vector v, where Cᵢ is the leading block of Mᵢ. Then δ F(E)²+(Σᵢ dᵢ)² ≤ (1+δ) Z(E)².
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder MatrixOrder
open Matrix Finset PencilRead
namespace QutritResidual
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

lemma rotBottom (p q r s σ : ℝ) : push (rot p q r s) (bottom σ)=bottom σ := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [push,bottom,rot,Matrix.mul_apply,Fin.sum_univ_three]

lemma rotEntry (M : Three) (p q r s x y : ℝ) :
    entry (push (rot p q r s) M) x y = entry M (p*r*x-q*s*y) (q*r*x+p*s*y) := by
  simp [entry,push,rot,Matrix.mul_apply,Fin.sum_univ_three]
  ring

lemma rotCircle (p q r s x y : ℝ) (h : p^2+q^2=1) (hr : r^2=1) (hs : s^2=1)
    (hxy : x^2+y^2=1) : (p*r*x-q*s*y)^2+(q*r*x+p*s*y)^2=1 := by
  linear_combination (r^2*x^2+s^2*y^2)*h+x^2*hr+y^2*hs+hxy

end
end QutritResidual
open QutritResidual

theorem qubit_readout_schur_determinant (E : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (A B : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (spanE : ∀ i, ∃ a b d : ℂ, E i = a • (1 : Matrix (Fin 3) (Fin 3) ℂ) + b • A + d • B)
    (a0 : A 0 0 = 1) (a1 : A 1 1 = -1) (a2 : A 0 1 = 0)
    (b0 : B 0 0 = 0) (b1 : B 1 1 = 0) (b2 : B 0 1 = 1)
    {δ : ℝ} (hd : 0 < δ)
    (hdet : (A 0 2).re * (B 1 2).re - (B 0 2).re * (A 1 2).re ≤ -δ)
    (M : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) (σ d : Fin 3 → ℝ)
    (ps : ∀ i, (M i).PosSemidef)
    (eqM : ∀ i, E i = M i + diagonal ![0,0,(σ i:ℂ)])
    (hc : ∀ x y : ℝ, x^2+y^2=1 → ∀ i, d i^2 ≤ σ i*
      (x^2*(M i 0 0).re+x*y*((M i 0 1).re+(M i 1 0).re)+y^2*(M i 1 1).re))
    (hmax : (∑ i, Real.sqrt (E i 0 0 * E i 1 1 - E i 0 1 * E i 1 0).re) =
      qubit_measurement_coherence E false) :
    δ*(qubit_measurement_coherence E false)^2 + (∑ i, d i)^2 ≤
      (1+δ)*(qubit_measurement_coherence E true)^2 := by
  obtain ⟨x,y,hxy,hm,hb⟩ := balanced (A 0 2).re (B 0 2).re (A 1 2).re (B 1 2).re
    (by linarith)
  obtain ⟨p,q,hp,hx,hy⟩ := halfAngle x y hxy
  have k : bal (p^2-q^2) (2*p*q) ((A 0 2).re*x+(B 0 2).re*y)
      ((A 1 2).re*x+(B 1 2).re*y) = 0 := by rw [hx,hy]; exact hb
  let l := Real.sqrt (δ / 2)
  have hl : 0 < l := by unfold l; positivity
  have hδ : 2*l^2 = δ := by rw [show l^2 = δ / 2 from Real.sq_sqrt (by positivity)];ring
  obtain ⟨r,s,hr,hs,hu,hv⟩ := signs p q _ _ l hl hp (by linarith) k
  let U := rot p q r s
  have us : Uᴴ * U = 1 := rotUnit p q r s hp hr hs
  have uu := mul_eq_one_comm.mp us
  let F := fun i => push U (E i)
  have eq (b : Bool) : qubit_measurement_coherence F b = qubit_measurement_coherence E b := by
    simpa only [F,push,conjTranspose_conjTranspose] using
      qubit_measurement_coherence_unitary_conj Uᴴ (by rw [conjTranspose_conjTranspose];exact uu) E b
  have he : (∑ i, Real.sqrt (F i 0 0 * F i 1 1 - F i 0 1 * F i 1 0).re) =
      qubit_measurement_coherence F false := by
    rw [eq,← hmax]
    exact sum_congr rfl fun i _ =>
      congrArg (fun z : ℂ => Real.sqrt z.re) (minorSame (E i) p q r s hp hr hs)
  let T := combo A B x y
  have ta : T 0 0 = (x:ℂ) := by simp [T,combo,a0,b0]
  have tb : T 1 1 = -(x:ℂ) := by simp [T,combo,a1,b1]
  have tc : T 0 1 = (y:ℂ) := by simp [T,combo,a2,b2]
  have ht : T.IsHermitian := comboHerm A B hA hB x y
  have td : T 1 0 = (y:ℂ) := by rw [← ht.apply 1 0,tc];simp
  obtain ⟨h1,h2,h3,h4,h5⟩ := topPush p q r s x y hx hy hr hs hxy T ta tb tc td
  have te (i : Fin 3) : (T i 2).re = (A i 2).re*x+(B i 2).re*y := by
    simp [T,combo,mul_comm]
  rw [te,te] at h4 h5

  let N := fun i => push U (M i)
  have ps' (i : Fin 3) : (N i).PosSemidef := (ps i).conjTranspose_mul_mul_same _
  have eq' (i : Fin 3) : F i = N i + bottom (σ i) := by
    change push (rot p q r s) (E i) = push (rot p q r s) (M i) + bottom (σ i)
    rw [eqM]
    change push (rot p q r s) (M i+bottom (σ i))=_
    rw [show ∀ A B : Three, push U (A+B)=push U A+push U B from
      fun A B => by simp [push,Matrix.mul_add,Matrix.add_mul]]
    exact congrArg (push U (M i) + ·) (rotBottom p q r s _)
  have hc' (u v : ℝ) (hw : u^2+v^2=1) (i : Fin 3) : d i^2 ≤ σ i*entry (N i) u v := by
    unfold N U
    rw [rotEntry]
    exact hc _ _ (rotCircle p q r s u v hp hr hs hw) i
  have a := qubit_readout_residual_pencil F N (push U T) (push U (combo A B (-y) x))
    (pushHerm _ _ ht) (pushHerm _ _ (comboHerm A B hA hB _ _))
    (fun i => spanPush U A B us x y hxy (E i) (spanE i)) h1 h2 h3
    l hl (hu.trans_eq h4.symm) (hv.trans_eq h5.symm) σ d ps' eq' hc' he
  rw [hδ,eq,eq] at a
  exact a
