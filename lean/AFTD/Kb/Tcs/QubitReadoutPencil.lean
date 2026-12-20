import AFTD.Prelude
import AFTD.Kb.Tcs.QubitPovmNearCoordinateLower
import AFTD.Kb.Tcs.QubitPovmSkewSupport
import AFTD.Kb.Tcs.QubitMeasurementCoherenceNonneg
import AFTD.Kb.Tcs.QubitMeasurementCoherence
import AFTD.Kb.Tcs.IsPovm
import AFTD.Kb.Tcs.QubitDiagonalReadoutOfCutBound
import AFTD.Kb.Tcs.RCLikeInstOrderClosed
import AFTD.Kb.Tcs.MatrixIsometry
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V

/-!
# qubit_readout_pencil

Topic: quantum   Node: e4e31e3382fa

Provenance: helper lemma. Step toward the lower bound in OP-4063, proposed here after arXiv:2612.14414.

Suppose a three-outcome POVM on three levels is in the complex span of the identity and two Hermitian matrices T and D. The first two coordinates attain its free coherence. If the top two by two block of T is diagonal with entries 1 and minus 1 and the first two entries of its last column have real parts at least k > 0, then its readable coherence is at least its free coherence times the reciprocal square root of 1 + 1/(2k²).
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder MatrixOrder
open Matrix Finset
namespace PencilRead
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
abbrev Three := Matrix (Fin 3) (Fin 3) ℂ
abbrev Two := Matrix (Fin 2) (Fin 2) ℂ
abbrev Pair := Matrix (Fin 3) (Fin 2) ℂ
def gain (z : ℂ) : ℝ := (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹
def tilt (x y : ℝ) (z : ℂ) : Pair :=
  !![(x:ℂ), -(y:ℂ) * (gain z : ℂ); (y:ℂ), (x:ℂ) * (gain z : ℂ); 0, z * (gain z : ℂ)]
def area (E : Fin 3 → Three) (Q : Pair) :=
  ∑ i, Real.sqrt (Qᴴ * E i * Q).det.re

lemma gainSq (z : ℂ) : ((gain z : ℂ))^2 * (1 + conj z * z) = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self,← Complex.sq_norm]
  norm_cast
  rw [gain,inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]

lemma iso (x y : ℝ) (h : x^2+y^2=1) (z : ℂ) : (tilt x y z).Isometry := by
  have g : (x:ℂ)^2+(y:ℂ)^2=1 := by exact_mod_cast h
  unfold Matrix.Isometry
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [tilt,Matrix.mul_apply,Fin.sum_univ_three] <;> try ring1
  · linear_combination g
  · linear_combination (gain z : ℂ)^2 * g + gainSq z

lemma valueSkew (S : Three) (hS : Sᵀ = -S) (x y : ℝ) (h : x^2+y^2=1) (z : ℂ) :
    ReadCut.form S (tilt x y z) =
      gain z * ((S 0 1).re + (((x:ℂ) * S 0 2 + (y:ℂ) * S 1 2) * z).re) := by
  have sw (i j : Fin 3) : S j i = -S i j := congrArg (fun M => M i j) hS
  have diag (i : Fin 3) : S i i = 0 := by linear_combination (sw i i) / 2
  have g : (x:ℂ)^2+(y:ℂ)^2=1 := by exact_mod_cast h
  rw [ReadAround.viaMatrix,← Complex.add_re,← Complex.re_ofReal_mul]
  apply congrArg Complex.re
  simp [tilt,Matrix.mul_apply,Fin.sum_univ_three,diag,sw 0 1]
  linear_combination S 0 1 * (gain z : ℂ) * g

lemma dropSlope (f d p : ℝ) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (h : ∀ t : ℝ, f + t * p ≤ Real.sqrt (1 + t^2 * d) * f) : p = 0 := by
  have a (t : ℝ) : t * p ≤ t^2 * (d * f) := by
    have k : Real.sqrt (1+t^2*d) ≤ 1+t^2*d := by
      rw [Real.sqrt_le_iff]
      have ht : 0 ≤ t^2*d := by positivity
      exact ⟨by linarith,by nlinarith [sq_nonneg (t^2*d)]⟩
    linarith [h t,mul_le_mul_of_nonneg_right k hf]
  let w := 1 + d * f
  have hw : 0 < w := by unfold w; positivity
  have v := a (p / w)
  field_simp at v
  unfold w at v
  nlinarith [sq_nonneg p]

lemma tiltLower (E : Fin 3 → Three) (hE : is_povm 3 E)
    (e : area E (tilt 1 0 0) = qubit_measurement_coherence E false)
    (x y : ℝ) (h : x^2+y^2=1) (z : ℂ) :
    gain z * qubit_measurement_coherence E false ≤ area E (tilt x y z) := by
  obtain ⟨S,hs,he,hS⟩ := qubit_povm_skew_support E hE.1 (tilt 1 0 0)
  rw [valueSkew S hs 1 0 (by norm_num)] at he
  have eq : (S 0 1).re = qubit_measurement_coherence E false := by
    rw [← e]
    simpa [gain,area] using he
  let v := ((x:ℂ) * S 0 2 + (y:ℂ) * S 1 2) * z
  have m (t : ℝ) : ReadCut.form S (tilt x y ((t:ℂ)*z)) ≤ qubit_measurement_coherence E false :=
    (hS _).trans (ReadAround.valueLe E false _ (iso x y h _) (by simp))
  have a : v.re = 0 := by
    apply dropSlope _ (‖z‖^2) _ (sq_nonneg _) (qubit_measurement_coherence_nonneg E false)
    intro t
    have g := m t
    rw [valueSkew S hs x y h,eq,mul_left_comm _ (t:ℂ),Complex.re_ofReal_mul,
      gain,inv_mul_le_iff₀ (by positivity),norm_mul,Complex.norm_real,Real.norm_eq_abs,
      mul_pow,sq_abs] at g
    exact g
  refine le_trans ?_ (hS _)
  rw [valueSkew S hs x y h,eq]
  change _ ≤ gain z * (qubit_measurement_coherence E false + v.re)
  rw [a,add_zero]

lemma readable (E : Fin 3 → Three) (T D : Three) (hD : D.IsHermitian)
    (spanE : ∀ i, ∃ a b d : ℂ, E i = a • (1:Three) + b • T + d • D)
    (Q : Pair) (hQ : Q.Isometry) (hT : T.IsHermitian)
    (diag : (Qᴴ * T * Q) 0 0 = (Qᴴ * T * Q) 1 1)
    (zero : (Qᴴ * T * Q) 0 1 = 0) :
    area E Q ≤ qubit_measurement_coherence E true := by
  let B := Qᴴ * D * Q
  have m : B.IsHermitian := by
    unfold Matrix.IsHermitian B
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,hD.eq,Matrix.mul_assoc]
  let U : Two := m.eigenvectorUnitary
  let V : Two := diagonal fun i => (m.eigenvalues i : ℂ)
  have hu : Uᴴ * U = 1 := by
    simpa [U,Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self m.eigenvectorUnitary
  have ev : Uᴴ * B * U = V := by
    have e : B = U * V * Uᴴ := by
      simpa [U,V,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def]
        using m.spectral_theorem
    rw [e]
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul,Matrix.mul_one]
  let K := Qᴴ * T * Q
  have hz : K 1 0 = 0 := by
    have h : K.IsHermitian := by
      unfold Matrix.IsHermitian K
      simp only [conjTranspose_mul,conjTranspose_conjTranspose,hT.eq,Matrix.mul_assoc]
    rw [← h.apply 1 0,show K 0 1 = 0 from zero,star_zero]
  have ex : K = K 1 1 • (1 : Two) := by
    change K 0 0 = K 1 1 at diag
    change K 0 1 = 0 at zero
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [diag,zero,hz]
  change Qᴴ * Q = 1 at hQ
  have h1 : (Q*U).Isometry := by
    unfold Matrix.Isometry
    simp only [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Qᴴ Q,hQ,Matrix.one_mul,hu]
  have h2 (M : Three) : (Q*U)ᴴ * M * (Q*U) = Uᴴ * (Qᴴ * M * Q) * U := by
    simp [Matrix.mul_assoc]
  have h3 (i : Fin 3) : ((Q*U)ᴴ * E i * (Q*U)) 0 1 = 0 := by
    obtain ⟨a,b,d,w⟩ := spanE i
    rw [h2,w]
    have e : Uᴴ * (Qᴴ * D * Q) * U = V := ev
    have f : Qᴴ * T * Q = K 1 1 • (1:Two) := ex
    simp only [Matrix.add_mul, Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      hQ,f,hu,e]
    simp [V]
  refine le_trans ?_ (ReadAround.valueLe E true _ h1 (fun _ => h3))
  unfold area
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  rw [h2,Matrix.det_mul,Matrix.det_mul,mul_right_comm,← Matrix.det_mul,hu,Matrix.det_one,one_mul]

def off (T : Three) (x y : ℝ) := (x:ℂ) * T 0 2 + (y:ℂ) * T 1 2
def adjust (T : Three) (x y : ℝ) := ((2:ℂ) * x * y) / off T x y
def sx (t : ℝ) := Real.sqrt (1-t)
def sy (t : ℝ) := Real.sqrt t
def path (T : Three) (t : ℝ) := tilt (sx t) (sy t) (adjust T (sx t) (sy t))

lemma circle (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ sx t ∧ 0 ≤ sy t ∧ sx t ^ 2 + sy t ^ 2 = 1 := by
  exact ⟨Real.sqrt_nonneg _,Real.sqrt_nonneg _,by
    rw [sx,sy,Real.sq_sqrt (sub_nonneg.mpr ht.2),Real.sq_sqrt ht.1];ring⟩

lemma largeOff (T : Three) {k : ℝ} (hk : 0 < k)
    (ha : k ≤ (T 0 2).re) (hb : k ≤ (T 1 2).re)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^2+y^2=1) :
    off T x y ≠ 0 ∧ 2 * k^2 * ‖adjust T x y‖^2 ≤ 1 := by
  have e : k * (x+y) ≤ ‖off T x y‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [off,Complex.add_re,Complex.re_ofReal_mul]
    nlinarith
  have hsum : 0 < x+y := by nlinarith
  have hp := (mul_pos hk hsum).trans_le e
  refine ⟨norm_pos_iff.mp hp,?_⟩
  have hd : 0 ≤ 2*x*y := by positivity
  have hu : 2*x*y ≤ 1 := by nlinarith [sq_nonneg (x-y)]
  have hv : 2*(2*x*y)^2 ≤ (x+y)^2 := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hu)]
  rw [adjust,norm_div,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg hx,abs_of_nonneg hy,show ‖(2:ℂ)‖=2 by norm_num,div_pow,
    ← mul_div_assoc,div_le_one (by positivity)]
  exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg k)] :
    2*k^2*(2*x*y)^2 ≤ (k*(x+y))^2) (pow_le_pow_left₀ (by positivity) e 2)

lemma diagonalCross (T : Three) (h1 : T 0 0 = 1) (h2 : T 1 1 = -1)
    (h3 : T 0 1 = 0) (h4 : T.IsHermitian)
    (x y : ℝ) (h : off T x y ≠ 0) :
    let Q := tilt x y (adjust T x y)
    (Qᴴ * T * Q) 0 1 = 0 := by
  have z : T 1 0 = 0 := by rw [← h4.apply, h3,star_zero]
  have e : off T x y * adjust T x y = 2 * x * y := mul_div_cancel₀ _ h
  unfold off at e
  dsimp only
  simp [tilt,Matrix.mul_apply,Fin.sum_univ_three,h1,h2,h3,z]
  linear_combination (gain (adjust T x y) : ℂ) * e

lemma findAngle (T : Three) {k : ℝ} (hk : 0 < k)
    (ha : k ≤ (T 0 2).re) (hb : k ≤ (T 1 2).re)
    (h1 : T 0 0 = 1) (h2 : T 1 1 = -1) (h4 : T.IsHermitian) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, ((path T t)ᴴ * T * path T t) 0 0 =
      ((path T t)ᴴ * T * path T t) 1 1 := by
  have cn : ContinuousOn (fun t => adjust T (sx t) (sy t)) (Set.Icc 0 1) := by
    apply ContinuousOn.div
    · unfold sx sy; fun_prop
    · unfold off sx sy; fun_prop
    intro t ht
    obtain ⟨x,y,z⟩ := circle t ht
    exact (largeOff T hk ha hb _ _ x y z).1
  have cq : ContinuousOn (path T) (Set.Icc 0 1) := by
    have cu : Continuous (fun p : ℝ × ℝ × ℂ => tilt p.1 p.2.1 p.2.2) := by
      have cg : Continuous gain := by
        unfold gain
        apply Continuous.inv₀ (by fun_prop)
        intro z; positivity
      apply continuous_matrix
      intro i j
      fin_cases i <;> fin_cases j <;> simp [tilt] <;> fun_prop
    exact cu.comp_continuousOn
      ((show ContinuousOn sx (Set.Icc 0 1) by unfold sx;fun_prop).prodMk
      ((show ContinuousOn sy (Set.Icc 0 1) by unfold sy;fun_prop).prodMk cn))
  let M := fun t => (path T t)ᴴ * T * path T t
  let f := fun t => (M t 0 0).re - (M t 1 1).re
  have cf : ContinuousOn f (Set.Icc 0 1) := by unfold f M; fun_prop
  have f0 : f 0 = 2 := by
    simp [f,M,path,sx,sy,adjust,tilt,Matrix.mul_apply,Fin.sum_univ_three,gain,h1,h2]
    norm_num
  have f1 : f 1 = -2 := by
    simp [f,M,path,sx,sy,adjust,tilt,Matrix.mul_apply,Fin.sum_univ_three,gain,h1,h2]
    norm_num
  obtain ⟨t,ht,a⟩ := intermediate_value_Icc' zero_le_one cf
    (show (0:ℝ) ∈ Set.Icc (f 1) (f 0) by rw [f0,f1];constructor <;> norm_num)
  have hh : (M t).IsHermitian := by
    unfold Matrix.IsHermitian M
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,h4.eq,Matrix.mul_assoc]
  have zi (i : Fin 2) : (M t i i).im = 0 := by
    have g := congrArg Complex.im (hh.apply i i)
    simp only [Complex.star_def,Complex.conj_im] at g
    linarith
  exact ⟨t,ht,Complex.ext (sub_eq_zero.mp a) ((zi 0).trans (zi 1).symm)⟩

end
end PencilRead
open PencilRead

theorem qubit_readout_pencil (E : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (hE : is_povm 3 E) (T D : Matrix (Fin 3) (Fin 3) ℂ)
    (hT : T.IsHermitian) (hD : D.IsHermitian)
    (spanE : ∀ i, ∃ a b d : ℂ, E i = a • (1 : Matrix (Fin 3) (Fin 3) ℂ) + b • T + d • D)
    (h1 : T 0 0 = 1) (h2 : T 1 1 = -1) (h3 : T 0 1 = 0)
    {k : ℝ} (hk : 0 < k) (ha : k ≤ (T 0 2).re) (hb : k ≤ (T 1 2).re)
    (hmax : (∑ i, Real.sqrt (E i 0 0 * E i 1 1 - E i 0 1 * E i 1 0).re) =
      qubit_measurement_coherence E false) :
    (Real.sqrt (1 + 1/(2*k^2)))⁻¹ * qubit_measurement_coherence E false ≤
      qubit_measurement_coherence E true := by
  have he : area E (tilt 1 0 0) = qubit_measurement_coherence E false := by
    simpa [area,tilt,gain,Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_three] using hmax
  obtain ⟨t,ht,hd⟩ := findAngle T hk ha hb h1 h2 hT
  obtain ⟨x,y,w⟩ := circle t ht
  obtain ⟨hu,hg⟩ := largeOff T hk ha hb _ _ x y w
  refine le_trans ?_ (readable E T D hD spanE (path T t) (iso _ _ w _) hT hd
    (diagonalCross T h1 h2 h3 hT _ _ hu))
  refine le_trans ?_ (tiltLower E hE he _ _ w _)
  apply mul_le_mul_of_nonneg_right _ (qubit_measurement_coherence_nonneg E false)
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  apply Real.sqrt_le_sqrt
  exact add_le_add le_rfl ((le_div_iff₀' (by positivity)).mpr hg)
