import AFTD.Prelude
import AFTD.Kb.Tcs.QubitReadoutResidualPencil
import AFTD.Kb.Tcs.QubitReadoutUnequalPencil
import AFTD.Kb.Tcs.QubitMeasurementCoherenceUnitaryConj
import AFTD.Kb.Tcs.QubitMeasurementCoherence
import AFTD.Kb.Tcs.QubitReadoutCouplingDeterminant
import AFTD.Kb.Tcs.QubitReadoutPencil
import AFTD.Kb.Tcs.QubitDiagonalReadoutOfCutBound
import AFTD.Kb.Tcs.QubitPovmNearCoordinateLower
import AFTD.Kb.Tcs.QubitSkewCutPovmUpper
import AFTD.Kb.Tcs.RCLikeInstOrderClosed
import AFTD.Kb.Tcs.MatrixIsometry
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V

/-!
# qubit_readout_schur_unequal

Topic: quantum   Node: 3073d815dd67

Provenance: original. Related work: OP-4063, proposed here after arXiv:2612.14414, Theorem 1 and Proposition 3, and quant-ph/0403092, Proposition 4. These concern exact recovery below the dimension threshold and fidelity at fixed encoding. The earlier coupling bound for this proposed question did not include residuals.

Write F and Z for qubit_measurement_coherence with the flag false and true, respectively. Let E be a triple of complex 3 by 3 matrices, each in the complex span of the identity and two Hermitian matrices T,D where the leading block of T is diag(1,−1). Take p,q ≥ 0 with p³ ≤ |T₀₂| and q³ ≤ |T₁₂|, indexing from zero. Suppose the sum of the square roots of the real parts of the leading 2 by 2 determinants of Eᵢ equals F(E). Write Eᵢ=Mᵢ+diag(0,0,σᵢ) with Mᵢ positive semidefinite and σᵢ real. Let dᵢ be real with dᵢ² ≤ σᵢ Re(v* Cᵢ v) for every complex unit two-vector v, where Cᵢ is the leading block of Mᵢ. Then m F(E)²+(Σᵢ dᵢ)² ≤ (1+m) Z(E)² for m=(p²+q²)³/4, including m=0.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder MatrixOrder
open Matrix Finset PencilRead Filter Topology
namespace QutritResidual
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 4000
open PencilPower

lemma scaleBound (E M : Fin 3 → Three) (σ d : Fin 3 → ℝ)
    (ps : ∀ i, (M i).PosSemidef) (eq : ∀ i, E i=M i+bottom (σ i))
    (hm : (∑ i, Real.sqrt (E i 0 0 * E i 1 1 - E i 0 1 * E i 1 0).re) =
      qubit_measurement_coherence E false)
    (x y : ℝ) (hw : x^2+y^2=1) (he : ∀ i, d i^2 ≤ σ i*entry (M i) x y)
    (z : ℂ) (m : ℝ) (m0 : 0 ≤ m) (hv : m*‖z‖^2 ≤ 1) :
    m*(qubit_measurement_coherence E false)^2 + (∑ i, d i)^2 ≤
      (1+m)*(area E (tilt x y z))^2 := by
  have test (u : ℂ) := weighted E M σ d ps eq hm _ _ hw u he
  have h0 := test 1
  have hmax := ReadAround.valueLe E false _ (iso _ _ hw (1:ℂ)) (by simp)
  have hmax' := pow_le_pow_left₀ (nonnegArea E _) hmax 2
  rw [norm_one] at h0
  have hf : (∑ i, d i)^2 ≤ (qubit_measurement_coherence E false)^2 := by
    linarith only [hmax',h0]
  apply le_of_mul_le_mul_left _ (show 0 < 1+‖z‖^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left (test z) (show 0 ≤ 1+m by positivity),
    mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hf)]

lemma approxPower (E M : Fin 3 → Three) (σ d : Fin 3 → ℝ)
    (ps : ∀ i, (M i).PosSemidef) (eq : ∀ i, E i=M i+bottom (σ i))
    (he : ∀ x y : ℝ, x^2+y^2=1 → ∀ i, d i^2 ≤ σ i*entry (M i) x y)
    (hm : (∑ i, Real.sqrt (E i 0 0 * E i 1 1 - E i 0 1 * E i 1 0).re) =
      qubit_measurement_coherence E false)
    (T : Three) (hT : T.IsHermitian) (h1 : T 0 0 = 1) (h2 : T 1 1 = -1) (h3 : T 0 1 = 0)
    (p q : ℝ) (a : 0 ≤ p) (b : 0 ≤ q)
    (ha : p^3 ≤ (T 0 2).re) (hb : q^3 ≤ (T 1 2).re)
    (t : ℝ) (ht : 0 < t) :
    ∃ Q : Pair, Q.Isometry ∧ (Qᴴ * perturb T t * Q) 0 0 = (Qᴴ * perturb T t * Q) 1 1 ∧
      (Qᴴ * perturb T t * Q) 0 1 = 0 ∧
      ((p^2+q^2)^3/4)*(qubit_measurement_coherence E false)^2+(∑ i, d i)^2 ≤
      (1+(p^2+q^2)^3/4)*(area E Q)^2 := by
  let U := perturb T t
  have uh : U.IsHermitian := by
    have k : (!![0,0,1;0,0,1;1,1,0] : Three).IsHermitian := by
      unfold Matrix.IsHermitian
      ext i j : 1; fin_cases i <;> fin_cases j <;> simp
    simp only [U,perturb,Matrix.IsHermitian,conjTranspose_add,conjTranspose_smul,
      hT.eq,k.eq,Complex.star_def,Complex.conj_ofReal]
  have u1 : U 0 0 = 1 := by simp [U,perturb,h1]
  have u2 : U 1 1 = -1 := by simp [U,perturb,h2]
  have u3 : U 0 1 = 0 := by simp [U,perturb,h3]
  have u4 : (U 0 2).re = (T 0 2).re + t := by simp [U,perturb]
  have u5 : (U 1 2).re = (T 1 2).re + t := by simp [U,perturb]
  have ax : t ≤ (U 0 2).re := by linarith [show 0 ≤ p^3 by positivity]
  have bx : t ≤ (U 1 2).re := by linarith [show 0 ≤ q^3 by positivity]
  obtain ⟨s,hs,e⟩ := findAngle U ht ax bx u1 u2 uh
  obtain ⟨x,y,w⟩ := circle s hs
  have hz := (largeOff U ht ax bx _ _ x y w).1
  refine ⟨path U s,iso _ _ w _,e,diagonalCross U u1 u2 u3 uh _ _ hz,?_⟩
  apply scaleBound E M σ d ps eq hm _ _ w (he _ _ w) _ _ (by positivity)
  by_cases m : 0 < p^2+q^2
  · have g := tiltBound U p q _ _ a b m (by linarith) (by linarith) x y w hz

    have h0 := pow_le_pow_left₀ (Real.sqrt_nonneg _) g 2
    rw [Real.sq_sqrt (by positivity),gain,inv_pow,Real.sq_sqrt (by positivity),
      ← one_div,div_le_div_iff₀ (by positivity) (by positivity)] at h0
    linarith only [h0]
  · rw [show p^2+q^2=0 by nlinarith]
    norm_num

lemma realPower (E M : Fin 3 → Three) (σ d : Fin 3 → ℝ)
    (ps : ∀ i, (M i).PosSemidef) (eq : ∀ i, E i=M i+bottom (σ i))
    (he : ∀ x y : ℝ, x^2+y^2=1 → ∀ i, d i^2 ≤ σ i*entry (M i) x y)
    (hm : (∑ i, Real.sqrt (E i 0 0 * E i 1 1 - E i 0 1 * E i 1 0).re) =
      qubit_measurement_coherence E false)
    (T D : Three) (hT : T.IsHermitian) (hD : D.IsHermitian)
    (sp : ∀ i, ∃ a b d : ℂ, E i = a • (1:Three) + b • T + d • D)
    (h1 : T 0 0 = 1) (h2 : T 1 1 = -1) (h3 : T 0 1 = 0)
    (p q : ℝ) (a : 0 ≤ p) (b : 0 ≤ q)
    (ha : p^3 ≤ (T 0 2).re) (hb : q^3 ≤ (T 1 2).re) :
    ((p^2+q^2)^3/4)*(qubit_measurement_coherence E false)^2+(∑ i, d i)^2 ≤
      (1+(p^2+q^2)^3/4)*(qubit_measurement_coherence E true)^2 := by
  let L := ((p^2+q^2)^3/4)*(qubit_measurement_coherence E false)^2+(∑ i, d i)^2
  let R : ℝ × Pair → Two := fun t => t.2ᴴ * perturb T t.1 * t.2
  have hc : Continuous R := by unfold R perturb; fun_prop
  let K := {t : ℝ × Pair | R t 0 0 = R t 1 1 ∧ R t 0 1 = 0 ∧ L ≤ (1+(p^2+q^2)^3/4)*(area E t.2)^2}
  have hk : IsClosed K := by
    unfold K
    rw [Set.ofPred_and,Set.ofPred_and]
    exact (isClosed_eq (hc.matrix_elem _ _) (hc.matrix_elem _ _)).inter
      ((isClosed_eq (hc.matrix_elem _ _) continuous_const).inter
        (isClosed_le continuous_const (by unfold area; fun_prop)))
  by_contra! hn
  have h : ({0} : Set ℝ) ×ˢ {Q : Pair | Q.Isometry} ⊆ Kᶜ := by
    rintro ⟨t,Q⟩ ⟨(rfl : t = 0),hQ⟩ ht
    have r : R (0,Q) = Qᴴ * T * Q := by simp only [R, perturb, Complex.ofReal_zero, zero_smul, add_zero]
    exact hn.not_ge (ht.2.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (nonnegArea E Q) (readable E T D hD sp Q hQ hT
      (by rw [← r];exact ht.1) (by rw [← r];exact ht.2.1)) 2) (by positivity)))
  obtain ⟨W,V,wo,_,we,wk,sub⟩ :=
    generalized_tube_lemma isCompact_singleton (SkewApprox.framesCompact 3) hk.isOpen_compl h
  obtain ⟨t,g,hp⟩ := (((wo.eventually_mem (we rfl)).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi 0))).and self_mem_nhdsWithin).exists
  obtain ⟨Q,hQ,u⟩ := approxPower E M σ d ps eq he hm T hT h1 h2 h3 p q a b ha hb t hp
  exact sub (show (t,Q) ∈ W ×ˢ V from ⟨g,wk hQ⟩) u


end
end QutritResidual
open QutritResidual

theorem qubit_readout_schur_unequal (E : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (T D : Matrix (Fin 3) (Fin 3) ℂ)
    (hT : T.IsHermitian) (hD : D.IsHermitian)
    (sp : ∀ i, ∃ a b d : ℂ, E i = a • (1 : Matrix (Fin 3) (Fin 3) ℂ) + b • T + d • D)
    (h1 : T 0 0 = 1) (h2 : T 1 1 = -1) (h3 : T 0 1 = 0)
    (p q : ℝ) (a : 0 ≤ p) (b : 0 ≤ q)
    (ha : p^3 ≤ ‖T 0 2‖) (hb : q^3 ≤ ‖T 1 2‖)
    (M : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) (σ d : Fin 3 → ℝ)
    (ps : ∀ i, (M i).PosSemidef) (eqM : ∀ i, E i = M i + diagonal ![0,0,(σ i:ℂ)])
    (hc : ∀ x y : ℂ, conj x*x+conj y*y=1 → ∀ i, d i^2 ≤ σ i*
      (conj x * (M i 0 0 * x + M i 0 1 * y) + conj y * (M i 1 0 * x + M i 1 1 * y)).re)
    (hmax : (∑ i, Real.sqrt (E i 0 0 * E i 1 1 - E i 0 1 * E i 1 0).re) =
      qubit_measurement_coherence E false) :
    ((p^2+q^2)^3/4)*(qubit_measurement_coherence E false)^2+(∑ i, d i)^2 ≤
      (1+(p^2+q^2)^3/4)*(qubit_measurement_coherence E true)^2 := by
  obtain ⟨u,hu,eu⟩ := PencilPower.phase (T 0 2)
  obtain ⟨v,hv,ev⟩ := PencilPower.phase (T 1 2)
  let U : Three := Matrix.diagonal ![u,v,1]
  have us : Uᴴ * U = 1 := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [U,Matrix.mul_apply,Fin.sum_univ_three,hu,hv]
  have uu := mul_eq_one_comm.mp us
  let F := fun i => push U (E i)
  have eq (z : Bool) : qubit_measurement_coherence F z = qubit_measurement_coherence E z := by
    simpa only [F,push,conjTranspose_conjTranspose] using
      qubit_measurement_coherence_unitary_conj Uᴴ (by rw [conjTranspose_conjTranspose];exact uu) E z
  have he : (∑ i, Real.sqrt (F i 0 0 * F i 1 1 - F i 0 1 * F i 1 0).re) =
      qubit_measurement_coherence F false := by
    rw [eq,← hmax]
    refine sum_congr rfl (fun i _ => congrArg (fun z : ℂ => Real.sqrt z.re) ?_)
    simp [F,push,U]
    linear_combination (E i 0 0 * E i 1 1 - E i 0 1 * E i 1 0)*(conj v*v) * hu +
      (E i 0 0 * E i 1 1 - E i 0 1 * E i 1 0)*hv
  have hs (i : Fin 3) : ∃ x y z : ℂ, F i = x • (1:Three) + y • push U T + z • push U D := by
    obtain ⟨x,y,z,g⟩ := sp i
    refine ⟨x,y,z,?_⟩
    simp only [F,push,g,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,us]

  let N := fun i => push U (M i)
  have ps' (i : Fin 3) : (N i).PosSemidef := (ps i).conjTranspose_mul_mul_same _
  have eq' (i : Fin 3) : F i = N i + bottom (σ i) := by
    have aux : push U (bottom (σ i))=bottom (σ i) := by
      ext j k : 1
      fin_cases j <;> fin_cases k <;> simp [push,U,bottom]
    unfold F N
    rw [eqM,show ∀ A B : Three, push U (A+B)=push U A+push U B from
      fun A B => by simp [push,Matrix.mul_add,Matrix.add_mul]]
    exact congrArg (push U (M i) + ·) aux
  have hc' (x y : ℝ) (hxy : x^2+y^2=1) (i : Fin 3) : d i^2 ≤ σ i*entry (N i) x y := by
    have hx : conj (u*x)*(u*x)+conj (v*y)*(v*y)=1 := by
      have h : (x:ℂ)^2+(y:ℂ)^2=1 := by exact_mod_cast hxy
      rw [map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal]
      linear_combination (x:ℂ)^2*hu+(y:ℂ)^2*hv+h
    refine (hc _ _ hx i).trans_eq ?_
    congr 1
    simp [entry,N,U,push]
    ring
  rw [← eq,← eq]
  exact realPower F N σ d ps' eq' hc' he (push U T) (push U D) (pushHerm U T hT) (pushHerm U D hD)
    hs (by simp [push,U,h1,hu]) (by simp [push,U,h2,hv]) (by simp [push,U,h3]) p q a b
    (by simpa only [show push U T 0 2 = (‖T 0 2‖:ℂ) by simpa [push,U] using eu,Complex.ofReal_re] using ha)
    (by simpa only [show push U T 1 2 = (‖T 1 2‖:ℂ) by simpa [push,U] using ev,Complex.ofReal_re] using hb)
