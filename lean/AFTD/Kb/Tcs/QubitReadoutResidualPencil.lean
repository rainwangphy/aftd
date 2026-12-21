import AFTD.Prelude
import AFTD.Kb.Tcs.QubitReadoutPencil
import AFTD.Kb.Tcs.QubitPovmSkewSupport
import AFTD.Kb.Tcs.QubitPovmNearCoordinateLower
import AFTD.Kb.Tcs.QubitMeasurementCoherenceNonneg
import AFTD.Kb.Tcs.QubitMeasurementCoherence
import AFTD.Kb.Tcs.QubitDiagonalReadoutOfCutBound
import AFTD.Kb.Tcs.Support

/-!
# qubit_readout_residual_pencil

Topic: quantum   Node: 5bf515db7f2c

Provenance: helper lemma. A step toward the Schur complement correction for OP-4063, proposed here following arXiv:2612.14414.

Write F and Z for qubit_measurement_coherence with the flag false and true, respectively. Let E be a triple of complex 3 by 3 matrices, each in the complex span of the identity and two Hermitian matrices T,D where the leading block of T is diag(1,−1). Assume k>0 is at most both Re T₀₂ and Re T₁₂, indexing from zero. Suppose the sum of the square roots of the real parts of the leading 2 by 2 determinants of Eᵢ equals F(E). Write Eᵢ=Mᵢ+diag(0,0,σᵢ) with Mᵢ positive semidefinite and σᵢ real. Let dᵢ be real with dᵢ² ≤ σᵢ Re(v* Cᵢ v) for every real unit two-vector v, where Cᵢ is the leading block of Mᵢ. Then 2k² F(E)²+(Σᵢ dᵢ)² ≤ (1+2k²) Z(E)².
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder MatrixOrder
open Matrix Finset PencilRead
namespace QutritResidual
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000

def bottom (σ : ℝ) : Three := diagonal ![0,0,(σ:ℂ)]

def entry (M : Three) (x y : ℝ) : ℝ :=
  x^2*(M 0 0).re+x*y*((M 0 1).re+(M 1 0).re)+y^2*(M 1 1).re

lemma updateTilt (M : Three) (σ x y : ℝ) (z : ℂ) :
    let Q := tilt x y z
    (Qᴴ * (M+bottom σ) * Q).det.re =
      (Qᴴ * M * Q).det.re + (gain z*‖z‖)^2 * (σ * entry M x y) := by
  intro Q
  have up : Qᴴ * bottom σ * Q =
      (!![0,0;0,(((gain z*‖z‖)^2*σ:ℝ):ℂ)]:Two) := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [Q,tilt,bottom,Matrix.mul_apply,Fin.sum_univ_three]
    rw [mul_pow,← Complex.ofReal_pow ‖z‖,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
    ring
  have val : ((Qᴴ * M * Q) 0 0).re = entry M x y := by
    simp [Q,tilt,entry,Matrix.mul_apply,Fin.sum_univ_three]
    ring
  rw [Matrix.mul_add,Matrix.add_mul,up,det_fin_two,det_fin_two]
  simp only [Matrix.add_apply,mul_add]
  simp [val,-Complex.ofReal_mul,-Complex.ofReal_pow]
  ring

lemma plus (a b c p q r : ℝ) (h : a^2+b^2 ≤ c^2) (g : p^2+q^2 ≤ r^2)
    (hc : 0 ≤ c) (hr : 0 ≤ r) : (a+p)^2+(b+q)^2 ≤ (c+r)^2 := by
  have e : (a*p+b*q)^2 ≤ (c*r)^2 := by
    rw [mul_pow]
    have k := mul_le_mul h g (by positivity) (sq_nonneg c)
    nlinarith only [k,sq_nonneg (a*q-b*p)]
  nlinarith only [e,h,g,mul_nonneg hc hr]

lemma sums (a b c : Fin 3 → ℝ) (h : ∀ i, a i^2+b i^2 ≤ c i^2) (hc : ∀ i, 0 ≤ c i) :
    (∑ i, a i)^2+(∑ i, b i)^2 ≤ (∑ i, c i)^2 := by
  simp only [Fin.sum_univ_three]
  exact plus _ _ _ _ _ _ (plus _ _ _ _ _ _ (h 0) (h 1) (hc 0) (hc 1))
    (h 2) (add_nonneg (hc 0) (hc 1)) (hc 2)

lemma nonnegArea (M : Fin 3 → Three) (Q : Pair) : 0 ≤ area M Q :=
  sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma splitArea (E M : Fin 3 → Three) (σ d : Fin 3 → ℝ)
    (ps : ∀ i, (M i).PosSemidef) (eq : ∀ i, E i=M i+bottom (σ i))
    (x y : ℝ) (z : ℂ) (he : ∀ i, d i^2 ≤ σ i*entry (M i) x y) :
    (area M (tilt x y z))^2+(gain z*‖z‖*(∑ i, d i))^2 ≤ (area E (tilt x y z))^2 := by
  rw [Finset.mul_sum]
  apply sums _ _ _ _ (fun i => Real.sqrt_nonneg _)
  intro i
  let Q := tilt x y z
  have g : 0 ≤ (Qᴴ * M i * Q).det.re :=
    (Complex.nonneg_iff.mp ((ps i).conjTranspose_mul_mul_same Q).det_nonneg).1
  rw [Real.sq_sqrt g,mul_pow,eq,updateTilt]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (he i) (sq_nonneg _)) _).trans
    (by rw [Real.sq_sqrt (add_nonneg g (mul_nonneg (sq_nonneg _) ((sq_nonneg _).trans (he i))))])

lemma support (E M : Fin 3 → Three) (σ d : Fin 3 → ℝ)
    (ps : ∀ i, (M i).PosSemidef) (eq : ∀ i, E i=M i+bottom (σ i))
    (hm : (∑ i, Real.sqrt (E i 0 0 * E i 1 1 - E i 0 1 * E i 1 0).re) =
      qubit_measurement_coherence E false)
    (x y : ℝ) (h : x^2+y^2=1) (z : ℂ) (he : ∀ i, d i^2 ≤ σ i*entry (M i) x y) :
    gain z*qubit_measurement_coherence E false ≤ area M (tilt x y z) := by
  obtain ⟨S,hs,h0,hS⟩ := qubit_povm_skew_support M ps (tilt 1 0 0)
  rw [valueSkew S hs 1 0 (by norm_num)] at h0
  have e : (S 0 1).re = qubit_measurement_coherence E false := by
    rw [← hm]
    simpa [gain,tilt,det_fin_two,Matrix.mul_apply,Fin.sum_univ_three,eq,bottom] using h0
  let v := ((x:ℂ) * S 0 2 + (y:ℂ) * S 1 2) * z
  have m (t : ℝ) : ReadCut.form S (tilt x y ((t:ℂ)*z)) ≤ qubit_measurement_coherence E false := by
    refine (hS _).trans (le_trans ?_ (ReadAround.valueLe E false _ (iso x y h ((t:ℂ)*z)) (by simp)))
    exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans
      (splitArea E M σ d ps eq x y ((t:ℂ)*z) he)) (nonnegArea E _)
  have a : v.re = 0 := by
    apply dropSlope _ (‖z‖^2) _ (sq_nonneg _) (qubit_measurement_coherence_nonneg E false)
    intro t
    have g := m t
    rw [valueSkew S hs x y h,e,mul_left_comm _ (t:ℂ),Complex.re_ofReal_mul,
      gain,inv_mul_le_iff₀ (by positivity),norm_mul,Complex.norm_real,Real.norm_eq_abs,
      mul_pow,sq_abs] at g
    exact g
  refine le_trans ?_ (hS _)
  rw [valueSkew S hs x y h,e]
  change _ ≤ gain z * (qubit_measurement_coherence E false + v.re)
  rw [a,add_zero]

lemma weighted (E M : Fin 3 → Three) (σ d : Fin 3 → ℝ)
    (ps : ∀ i, (M i).PosSemidef) (eq : ∀ i, E i=M i+bottom (σ i))
    (hm : (∑ i, Real.sqrt (E i 0 0 * E i 1 1 - E i 0 1 * E i 1 0).re) =
      qubit_measurement_coherence E false)
    (x y : ℝ) (h : x^2+y^2=1) (z : ℂ) (he : ∀ i, d i^2 ≤ σ i*entry (M i) x y) :
    (qubit_measurement_coherence E false)^2+‖z‖^2*(∑ i, d i)^2 ≤
      (1+‖z‖^2)*(area E (tilt x y z))^2 := by
  have h0 := support E M σ d ps eq hm x y h z he
  have hp := qubit_measurement_coherence_nonneg E false
  have g : 0 < gain z := by unfold gain;positivity
  have a := (add_le_add_left (pow_le_pow_left₀ (mul_nonneg g.le hp) h0 2) _).trans
    (splitArea E M σ d ps eq x y z he)
  have e : (gain z)^2*(1+‖z‖^2)=1 := by
    rw [gain,inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (pow_pos g 2)
  rw [← mul_assoc _ (1+‖z‖^2),e,one_mul]
  refine le_trans (le_of_eq ?_) a
  ring

lemma bound (F B Z u m : ℝ) (hm : 0 < m) (hu : 0 ≤ u) (hv : m*u ≤ 1)
    (hf : B^2 ≤ F^2) (h : F^2+u*B^2 ≤ (1+u)*Z^2) :
    m*F^2+B^2 ≤ (1+m)*Z^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < 1+u by positivity)
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 1+m by positivity),
    mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hf)]

end
end QutritResidual
open QutritResidual

theorem qubit_readout_residual_pencil (E M : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (T D : Matrix (Fin 3) (Fin 3) ℂ) (hT : T.IsHermitian) (hD : D.IsHermitian)
    (sp : ∀ i, ∃ a b c : ℂ, E i = a • (1 : Matrix (Fin 3) (Fin 3) ℂ) + b • T + c • D)
    (h1 : T 0 0 = 1) (h2 : T 1 1 = -1) (h3 : T 0 1 = 0)
    (k : ℝ) (hk : 0 < k) (ha : k ≤ (T 0 2).re) (hb : k ≤ (T 1 2).re)
    (σ d : Fin 3 → ℝ) (ps : ∀ i, (M i).PosSemidef)
    (eq : ∀ i, E i = M i + diagonal ![0,0,(σ i:ℂ)])
    (he : ∀ x y : ℝ, x^2+y^2=1 → ∀ i, d i^2 ≤ σ i*
      (x^2*(M i 0 0).re+x*y*((M i 0 1).re+(M i 1 0).re)+y^2*(M i 1 1).re))
    (hm : (∑ i, Real.sqrt (E i 0 0 * E i 1 1 - E i 0 1 * E i 1 0).re) =
      qubit_measurement_coherence E false) :
    (2*k^2) * (qubit_measurement_coherence E false)^2 + (∑ i, d i)^2 ≤
      (1+2*k^2)*(qubit_measurement_coherence E true)^2 := by
  obtain ⟨t,ht,hd⟩ := findAngle T hk ha hb h1 h2 hT
  obtain ⟨x,y,w⟩ := circle t ht
  obtain ⟨hu,hg⟩ := largeOff T hk ha hb _ _ x y w
  have hread := readable E T D hD sp (path T t) (iso _ _ w _) hT hd
    (diagonalCross T h1 h2 h3 hT _ _ hu)
  have test (z : ℂ) := weighted E M σ d ps eq hm _ _ w z (he _ _ w)
  have h0 := test 1
  have hmax := ReadAround.valueLe E false _ (iso _ _ w (1:ℂ)) (by simp)
  have hmax' := pow_le_pow_left₀ (nonnegArea E _) hmax 2
  rw [norm_one] at h0
  have hf : (∑ i, d i)^2 ≤ (qubit_measurement_coherence E false)^2 := by
    linarith only [hmax',h0]
  refine QutritResidual.bound _ _ _ _ _ (by positivity) (sq_nonneg _) hg hf ?_
  exact (test _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (nonnegArea E _) hread 2) (by positivity))
