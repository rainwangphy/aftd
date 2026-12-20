import AFTD.Prelude
import AFTD.Kb.Tcs.QubitReadoutCouplingDeterminant
import AFTD.Kb.Tcs.QubitReadoutPencil
import AFTD.Kb.Tcs.QubitMeasurementCoherenceUnitaryConj
import AFTD.Kb.Tcs.QubitMeasurementCoherenceNonneg
import AFTD.Kb.Tcs.QubitSkewCutPovmUpper
import AFTD.Kb.Tcs.IsPovm
import AFTD.Kb.Tcs.QubitMeasurementCoherence
import AFTD.Kb.Tcs.QubitDiagonalReadoutOfCutBound
import AFTD.Kb.Tcs.MatrixIsometry
import AFTD.Kb.Tcs.RCLikeInstOrderClosed
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V

/-!
# qubit_readout_unequal_pencil

Topic: quantum   Node: 0c2e2c2b5224

Provenance: helper lemma. Step toward the lower bound in OP-4063, proposed here after arXiv:2612.14414.

For a three-outcome POVM on three levels, suppose the leading two-dimensional coordinate plane attains the free optimum and all effects lie in the complex span of the identity and two Hermitian matrices T,D. Suppose the top left block of T is diagonal with entries 1 and minus 1. For nonnegative real p and q with positive s=p²+q², if the moduli of T₀₂ and T₁₂ are at least p³ and q³ respectively, then the readable coherence is at least sqrt(s³/(s³+4)) times the free coherence.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder MatrixOrder
open Matrix Finset PencilRead Filter Topology
namespace PencilPower
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 3200
lemma powerineq (p q x y : ℝ) (a : 0 ≤ p) (b : 0 ≤ q) (m : 0 < p^2+q^2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^2+y^2=1) :
    (p^2+q^2)^3 * (x*y)^2 ≤ (p^3*x+q^3*y)^2 := by
  have u : (p^2+q^2)^2*(x*y) ≤ (p^3*x+q^3*y)*(p*y+q*x) := by
    nlinarith only [mul_nonneg (mul_nonneg a b) (sq_nonneg (p*x-q*y))]
  have v : (p*y+q*x)^2 ≤ p^2+q^2 := by
    nlinarith [sq_nonneg (p*x-q*y),congrArg (fun t : ℝ => t*(p^2+q^2)) h]
  have w : ((p^2+q^2)^2*(x*y))^2 ≤ (p^3*x+q^3*y)^2 * (p^2+q^2) :=
    (pow_le_pow_left₀ (by positivity) u 2).trans
      (by rw [mul_pow];exact mul_le_mul_of_nonneg_left v (sq_nonneg _))
  apply le_of_mul_le_mul_right _ m
  refine le_trans (le_of_eq ?_) w
  ring

lemma tiltBound (T : Three) (p q x y : ℝ)
    (a : 0 ≤ p) (b : 0 ≤ q) (m : 0 < p^2+q^2)
    (ha : p^3 ≤ (T 0 2).re) (hb : q^3 ≤ (T 1 2).re)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^2+y^2=1) (hz : off T x y ≠ 0) :
    Real.sqrt ((p^2+q^2)^3/((p^2+q^2)^3+4)) ≤ gain (adjust T x y) := by
  have e : p^3*x+q^3*y ≤ ‖off T x y‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [off,Complex.add_re,Complex.re_ofReal_mul]
    nlinarith
  have g := (powerineq p q x y a b m hx hy h).trans (pow_le_pow_left₀ (by positivity) e 2)
  have l : (p^2+q^2)^3 * ‖adjust T x y‖^2 ≤ 4 := by
    rw [adjust,norm_div,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg hx,abs_of_nonneg hy,show ‖(2:ℂ)‖=2 by norm_num,
      div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [g]
  rw [gain,← Real.sqrt_inv]
  apply Real.sqrt_le_sqrt
  rw [le_inv_comm₀ (by positivity) (by positivity),inv_div,le_div_iff₀ (by positivity)]
  linarith

def perturb (T : Three) (t : ℝ) : Three :=
  T + (t:ℂ) • (!![0,0,1;0,0,1;1,1,0] : Three)

lemma approx (E : Fin 3 → Three) (hE : is_povm 3 E)
    (hmax : area E (tilt 1 0 0) = qubit_measurement_coherence E false)
    (T : Three) (hT : T.IsHermitian) (h1 : T 0 0 = 1) (h2 : T 1 1 = -1) (h3 : T 0 1 = 0)
    (p q : ℝ) (a : 0 ≤ p) (b : 0 ≤ q) (m : 0 < p^2+q^2)
    (ha : p^3 ≤ (T 0 2).re) (hb : q^3 ≤ (T 1 2).re)
    (t : ℝ) (ht : 0 < t) :
    ∃ Q : Pair, Q.Isometry ∧ (Qᴴ * perturb T t * Q) 0 0 = (Qᴴ * perturb T t * Q) 1 1 ∧
      (Qᴴ * perturb T t * Q) 0 1 = 0 ∧
      Real.sqrt ((p^2+q^2)^3/((p^2+q^2)^3+4)) * qubit_measurement_coherence E false ≤ area E Q := by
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
  have g := tiltBound U p q _ _ a b m (by linarith) (by linarith) x y w hz
  exact (mul_le_mul_of_nonneg_right g (qubit_measurement_coherence_nonneg E false)).trans
    (tiltLower E hE hmax _ _ w _)
lemma bound (E : Fin 3 → Three) (hE : is_povm 3 E)
    (T D : Three) (hT : T.IsHermitian) (hD : D.IsHermitian)
    (sp : ∀ i, ∃ a b d : ℂ, E i = a • (1:Three) + b • T + d • D)
    (h1 : T 0 0 = 1) (h2 : T 1 1 = -1) (h3 : T 0 1 = 0)
    (p q : ℝ) (a : 0 ≤ p) (b : 0 ≤ q) (m : 0 < p^2+q^2)
    (ha : p^3 ≤ (T 0 2).re) (hb : q^3 ≤ (T 1 2).re)
    (hmax : (∑ i, Real.sqrt (E i 0 0 * E i 1 1 - E i 0 1 * E i 1 0).re) =
      qubit_measurement_coherence E false) :
    Real.sqrt ((p^2+q^2)^3/((p^2+q^2)^3+4)) * qubit_measurement_coherence E false ≤
      qubit_measurement_coherence E true := by
  have he : area E (tilt 1 0 0) = qubit_measurement_coherence E false := by
    simpa [area,tilt,gain,Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_three] using hmax
  let L := Real.sqrt ((p^2+q^2)^3/((p^2+q^2)^3+4)) * qubit_measurement_coherence E false
  let R : ℝ × Pair → Two := fun t => t.2ᴴ * perturb T t.1 * t.2
  have hc : Continuous R := by unfold R perturb; fun_prop
  let K := {t : ℝ × Pair | R t 0 0 = R t 1 1 ∧ R t 0 1 = 0 ∧ L ≤ area E t.2}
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
    exact hn.not_ge (ht.2.2.trans (readable E T D hD sp Q hQ hT
      (by rw [← r];exact ht.1) (by rw [← r];exact ht.2.1)))
  obtain ⟨W,V,wo,_,we,wk,sub⟩ :=
    generalized_tube_lemma isCompact_singleton (SkewApprox.framesCompact 3) hk.isOpen_compl h
  obtain ⟨t,g,hp⟩ := (((wo.eventually_mem (we rfl)).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi 0))).and self_mem_nhdsWithin).exists
  obtain ⟨Q,hQ,u⟩ := approx E hE he T hT h1 h2 h3 p q a b m ha hb t hp
  exact sub (show (t,Q) ∈ W ×ˢ V from ⟨g,wk hQ⟩) u

lemma phase (x : ℂ) : ∃ w : ℂ, conj w*w=1 ∧ conj w*x = (‖x‖:ℂ) := by
  by_cases e : x = 0
  · exact ⟨1,by simp,by simp [e]⟩
  have h : (‖x‖:ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr e)
  have k : conj x*x = (‖x‖:ℂ)^2 := by
    rw [← Complex.normSq_eq_conj_mul_self,← Complex.sq_norm,Complex.ofReal_pow]
  refine ⟨x / (‖x‖:ℂ),?_,?_⟩ <;> rw [map_div₀,Complex.conj_ofReal] <;> field_simp <;>
    linear_combination k

end
end PencilPower

theorem qubit_readout_unequal_pencil (E : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (hE : is_povm 3 E) (T D : Matrix (Fin 3) (Fin 3) ℂ)
    (hT : T.IsHermitian) (hD : D.IsHermitian)
    (sp : ∀ i, ∃ a b d : ℂ, E i = a • (1 : Matrix (Fin 3) (Fin 3) ℂ) + b • T + d • D)
    (h1 : T 0 0 = 1) (h2 : T 1 1 = -1) (h3 : T 0 1 = 0)
    (p q : ℝ) (a : 0 ≤ p) (b : 0 ≤ q) (m : 0 < p^2+q^2)
    (ha : p^3 ≤ ‖T 0 2‖) (hb : q^3 ≤ ‖T 1 2‖)
    (hmax : (∑ i, Real.sqrt (E i 0 0 * E i 1 1 - E i 0 1 * E i 1 0).re) =
      qubit_measurement_coherence E false) :
    Real.sqrt ((p^2+q^2)^3/((p^2+q^2)^3+4)) * qubit_measurement_coherence E false ≤
      qubit_measurement_coherence E true := by
  obtain ⟨u,hu,eu⟩ := PencilPower.phase (T 0 2)
  obtain ⟨v,hv,ev⟩ := PencilPower.phase (T 1 2)
  let U : Three := Matrix.diagonal ![u,v,1]
  have us : Uᴴ * U = 1 := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [U,Matrix.mul_apply,Fin.sum_univ_three,hu,hv]
  have uu := mul_eq_one_comm.mp us
  let F := fun i => push U (E i)
  have hF : is_povm 3 F := by
    refine ⟨fun i => (hE.1 i).conjTranspose_mul_mul_same U,?_⟩
    simp only [F,push,← Matrix.sum_mul,← Matrix.mul_sum,hE.2,Matrix.mul_one,us]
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
  rw [← eq,← eq]
  exact PencilPower.bound F hF (push U T) (push U D) (pushHerm U T hT) (pushHerm U D hD)
    hs (by simp [push,U,h1,hu]) (by simp [push,U,h2,hv]) (by simp [push,U,h3]) p q a b m
    (by simpa only [show push U T 0 2 = (‖T 0 2‖:ℂ) by simpa [push,U] using eu,Complex.ofReal_re] using ha)
    (by simpa only [show push U T 1 2 = (‖T 1 2‖:ℂ) by simpa [push,U] using ev,Complex.ofReal_re] using hb)
    he
