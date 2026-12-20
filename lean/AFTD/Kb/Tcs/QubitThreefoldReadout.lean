import AFTD.Prelude
import AFTD.Kb.Tcs.QubitThreefoldPlaneBound
import AFTD.Kb.Tcs.QubitReadoutCouplingDeterminant
import AFTD.Kb.Tcs.QubitReadoutPencil
import AFTD.Kb.Tcs.QubitMeasurementCoherence
import AFTD.Kb.Tcs.IsPovm
import AFTD.Kb.Tcs.QubitPovmNearCoordinateLower
import AFTD.Kb.Tcs.QubitDiagonalReadoutOfCutBound
import AFTD.Kb.Tcs.MatrixIsometry
import AFTD.Kb.Tcs.M

/-!
# qubit_threefold_readout

Topic: quantum   Node: c6ca726a5641

Provenance: original. Related work: OP-4063, proposed here after arXiv:2612.14414, Theorem 1 and Proposition 3, and quant-ph/0403092, Proposition 4. The question compares two optima for measurements at the threshold where perfect correction can fail.

Let t,r,j be real with 0 < t < 1, r > 0, r²t² = 1+t and 4j² = 3. Let A and B be the complex three by three matrices with rows [[1,0,r],[0,−1,0],[r,0,0]] and [[0,1,0],[1,0,−r],[0,−r,0]], respectively. Put x=(1,−1/2,−1/2), y=(0,j,−j) and E i = (I + t x i A + t y i B)/3, with indices 0,1,2. Then E is a POVM, E 0 times E 1 differs from E 1 times E 0, qubit_measurement_coherence E false is sqrt(1−t²), and qubit_measurement_coherence E true is sqrt(r²/(1+r²)) times sqrt(1−t²).
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder MatrixOrder
open Matrix Finset PencilRead
namespace TrineRead
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 4000
def ux : Fin 3 → ℝ := ![1,-1/2,-1/2]
def uy (j : ℝ) : Fin 3 → ℝ := ![0,j,-j]
def inst (r t j : ℝ) (i : Fin 3) : Three :=
  (1/3:ℂ) • (1:Three) + (((t*ux i/3 : ℝ):ℂ)) • AA r +
    (((t*uy j i/3 : ℝ):ℂ)) • BB r

def project (c x y : ℝ) : Matrix (Fin 2) (Fin 3) ℂ :=
  !![1,0,((c*x:ℝ):ℂ); 0,1,((-c*y:ℝ):ℂ)]
def block (t x y : ℝ) : Two :=
  !![1+(t:ℂ)*x,(t:ℂ)*y;(t:ℂ)*y,1-(t:ℂ)*x]

lemma axesData (j : ℝ) (hj : 4*j^2=3) (i : Fin 3) :
    (ux i)^2+(uy j i)^2=1 ∧ (ux i)^2-(uy j i)^2=ux i ∧
    2*ux i*uy j i = -uy j i := by
  fin_cases i <;> norm_num [ux,uy] <;> constructor <;> nlinarith

lemma factor (t r c x y : ℝ) (e : c*(1+t)=r*t) (f : c^2*(1+t)=1)
    (h : x^2+y^2=1) (g : x^2-y^2=x) (k : 2*x*y= -y) :
    (1/3:ℂ) • (1:Three) + (((t*x/3:ℝ):ℂ)) • AA r + (((t*y/3:ℝ):ℂ)) • BB r =
      (1/3:ℂ) • (project c x y)ᴴ * block t x y * project c x y := by
  have a : c*x + t*c*x*x - t*c*y*y = r*t*x := by linear_combination x*e + t*c*g
  have b : -c*y + 2*t*c*x*y = -r*t*y := by linear_combination -y*e + t*c*k
  have l : c^2*(x^2+y^2)+t*c^2*(x^3-3*x*y^2)=1 := by
    linear_combination f + c^2*(1+t)*h + t*c^2*x*g - t*c^2*y*k
  have aa : (c:ℂ)*x + t*(c:ℂ)*x*x - t*(c:ℂ)*y*y = (r:ℂ)*t*x := by exact_mod_cast a
  have bb : -(c:ℂ)*y + 2*t*(c:ℂ)*x*y = -(r:ℂ)*t*y := by exact_mod_cast b
  have ll : (c:ℂ)^2*((x:ℂ)^2+(y:ℂ)^2)+t*(c:ℂ)^2*((x:ℂ)^3-3*(x:ℂ)*y^2)=1 :=
    by exact_mod_cast l
  ext i m : 1
  fin_cases i <;> fin_cases m <;>
    simp [project,block,AA,BB,Matrix.mul_apply,Fin.sum_univ_two] <;> try ring1
  · linear_combination -aa/3
  · linear_combination -bb/3
  · linear_combination -aa/3
  · linear_combination -bb/3
  · linear_combination -ll/3

lemma detBlock (t x y : ℝ) (h : x^2+y^2=1) :
    (block t x y).det = (1:ℂ) - (t:ℂ)^2 := by
  have e : (x:ℂ)^2+(y:ℂ)^2=1 := by exact_mod_cast h
  simp [block,Matrix.det_fin_two]
  linear_combination -(t:ℂ)^2*e

lemma detProject (c j : ℝ) (i : Fin 3) (Q : Pair) :
    (project c (ux i) (uy j i) * Q).det =
      g0 Q - (c:ℂ)*dir j (g1 Q) (g2 Q) i := by
  fin_cases i <;> simp [project,Matrix.det_fin_two,Matrix.vecMul,dotProduct,Fin.sum_univ_three,dir,ux,uy,
    g0,g1,g2,ReadCut.minor] <;> ring

lemma detEffect (t r c j : ℝ) (hj : 4*j^2=3) (e : c*(1+t)=r*t) (f : c^2*(1+t)=1)
    (i : Fin 3) (Q : Pair) :
    (Qᴴ * inst r t j i * Q).det.re =
      (1-t^2)/9 * ‖g0 Q - (c:ℂ)*dir j (g1 Q) (g2 Q) i‖^2 := by
  obtain ⟨h,g,k⟩ := axesData j hj i
  let P := project c (ux i) (uy j i)
  let X := P * Q
  have he : Qᴴ * inst r t j i * Q = (1/3:ℂ) • (Xᴴ * block t (ux i) (uy j i) * X) := by
    unfold inst
    rw [factor _ _ _ _ _ e f h g k]
    simp only [X,P,conjTranspose_mul,Matrix.mul_assoc,Matrix.smul_mul,Matrix.mul_smul]
  rw [he,Matrix.det_smul,Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose,
    detBlock _ _ _ h]
  rw [← detProject]
  change _ = (1-t^2)/9 * ‖X.det‖^2
  have q : (starRingEnd ℂ) X.det * X.det = ((‖X.det‖^2 : ℝ):ℂ) := by
    rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  have w : ((1/3:ℂ) ^ Fintype.card (Fin 2)) *
      (star X.det * (1-(t:ℂ)^2) * X.det) =
      (((1-t^2)/9 * ‖X.det‖^2:ℝ):ℂ) := by
    rw [Fintype.card_fin,Complex.star_def,mul_right_comm, q]
    push_cast
    ring
  simpa only [Complex.ofReal_re] using congrArg Complex.re w
lemma areaEq (t r c j : ℝ) (hj : 4*j^2=3) (e : c*(1+t)=r*t) (f : c^2*(1+t)=1)
    (ht : 0 ≤ 1-t^2) (Q : Pair) :
    area (inst r t j) Q = Real.sqrt (1-t^2) * average j c (g0 Q) (g1 Q) (g2 Q) := by
  unfold area average
  have n : Real.sqrt ((1-t^2)/9) = Real.sqrt (1-t^2)/3 := by
    rw [Real.sqrt_div ht];norm_num
  simp_rw [detEffect t r c j hj e f,Real.sqrt_mul (show 0 ≤ (1-t^2)/9 by positivity),
    Real.sqrt_sq (norm_nonneg _),n]
  rw [← Finset.mul_sum]
  ring

lemma crossZero (r t j : ℝ) (ht : 0 < t) (hj : 4*j^2=3) (Q : Pair)
    (hQ : Q.Isometry) (hz : ∀ i, (Qᴴ * inst r t j i * Q) 0 1 = 0) :
    (Qᴴ * AA r * Q) 0 1 = 0 ∧ (Qᴴ * BB r * Q) 0 1 = 0 := by
  have a := hz 0
  have b := hz 1
  change Qᴴ * Q = 1 at hQ
  simp only [inst,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,hQ,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at a b
  simp [ux,uy] at a b
  have h : j ≠ 0 := by intro g; rw [g] at hj;norm_num at hj
  have z : (Qᴴ * AA r * Q) 0 1 = 0 := by
    exact a.resolve_left ht.ne'
  rw [z] at b
  simp only [mul_zero,zero_add] at b
  refine ⟨z,(mul_eq_zero.mp b).resolve_left ?_⟩
  exact div_ne_zero (mul_ne_zero (by exact_mod_cast ht.ne') (by exact_mod_cast h)) (by norm_num)

lemma upper (t r c j : ℝ) (hj : 4*j^2=3) (e : c*(1+t)=r*t) (f : c^2*(1+t)=1)
    (ht : 0 < t) (hu : 0 ≤ 1-t^2) (hc : 0 < c) (hr : 0 < r) (h1 : 1 ≤ r^2)
    (rel : c = r*(1-c^2)) (b : Bool) :
    qubit_measurement_coherence (inst r t j) b ≤
      Real.sqrt (1-t^2) * (if b then Real.sqrt (r^2 / (1+r^2)) else 1) := by
  refine Real.sSup_le ?_ (mul_nonneg (Real.sqrt_nonneg _) (by split <;> positivity))
  rintro _ ⟨Q,hQ,h,rfl⟩
  change area _ _ ≤ _
  rw [areaEq t r c j hj e f hu]
  exact mul_le_mul_of_nonneg_left
    (qubit_threefold_plane_bound j c r hj hc hr h1 rel Q hQ b (fun x => crossZero r t j ht hj Q hQ (h x)))
    (Real.sqrt_nonneg _)

lemma maxeq (t r c j : ℝ) (hj : 4*j^2=3) (e : c*(1+t)=r*t) (f : c^2*(1+t)=1)
    (ht : 0 < t) (hu : 0 ≤ 1-t^2) (hc : 0 < c) (hr : 0 < r) (h1 : 1 ≤ r^2)
    (rel : c = r*(1-c^2)) :
    qubit_measurement_coherence (inst r t j) false = Real.sqrt (1-t^2) := by
  apply le_antisymm
  · simpa using upper t r c j hj e f ht hu hc hr h1 rel false
  have l : area (inst r t j) (tilt 1 0 0) = Real.sqrt (1-t^2) := by
    rw [areaEq t r c j hj e f hu]
    simp [average,Fin.sum_univ_three,tilt,dir,g0,g1,g2,ReadCut.minor,gain]
    ring
  rw [← l]
  exact ReadAround.valueLe _ false _ (iso 1 0 (by norm_num) 0) (by simp)
lemma blockPos (t x y : ℝ) (ht : 0 < t) (hl : t < 1) (h : x^2+y^2=1) :
    (block t x y).PosSemidef := by
  have g : (x:ℂ)^2+(y:ℂ)^2=1 := by exact_mod_cast h
  let M := block 1 x y
  have e : block t x y = ((1-t:ℝ):ℂ) • (1:Two) + ((t/2:ℝ):ℂ) • (Mᴴ*M) := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [M,block,Matrix.mul_apply,Fin.sum_univ_two] <;> try ring1
    · linear_combination -(t:ℂ)/2*g
    · linear_combination -(t:ℂ)/2*g
  rw [e]
  exact (Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr hl.le,rfl⟩)).add
    ((posSemidef_conjTranspose_mul_self _).smul (Complex.nonneg_iff.mpr ⟨show 0 ≤ t/2 by positivity,rfl⟩))

lemma isMeasurement (t r c j : ℝ) (hj : 4*j^2=3) (e : c*(1+t)=r*t) (f : c^2*(1+t)=1)
    (ht : 0 < t) (hl : t < 1) : is_povm 3 (inst r t j) := by
  constructor
  · intro i
    obtain ⟨h,g,k⟩ := axesData j hj i
    unfold inst
    rw [factor _ _ _ _ _ e f h g k,Matrix.smul_mul,Matrix.smul_mul]
    exact ((blockPos _ _ _ ht hl h).conjTranspose_mul_mul_same _).smul (by rw [Complex.nonneg_iff];norm_num : (0:ℂ)≤1/3)
  · simp only [inst,Finset.sum_add_distrib,← Finset.sum_smul]
    rw [show (∑ _ : Fin 3, (1/3:ℂ)) = 1 by rw [Fin.sum_univ_three];norm_num,
      show (∑ i, ((t*ux i/3:ℝ):ℂ)) = 0 by simp [Fin.sum_univ_three,ux];ring,
      show (∑ i, ((t*uy j i/3:ℝ):ℂ)) = 0 by simp [Fin.sum_univ_three,uy];ring]
    simp

lemma noncomm (t r j : ℝ) (ht : 0 < t) (hr : 2 < r^2) (hj : 4*j^2=3) :
    inst r t j 0 * inst r t j 1 ≠ inst r t j 1 * inst r t j 0 := by
  intro h
  have a := congrArg (fun M => (M 0 1).re) h
  have e : t^2*j*(r^2-2) = 0 := by
    simp [inst,AA,BB,ux,uy,Matrix.mul_apply,Fin.sum_univ_three,Complex.mul_re,Complex.mul_im] at a
    linear_combination -9*a
  have g : j ≠ 0 := by intro z;rw [z] at hj;norm_num at hj
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ht.ne') g) (sub_ne_zero.mpr hr.ne')) e

lemma exactFamily (t r c j : ℝ) (hj : 4*j^2=3) (e : c*(1+t)=r*t) (f : c^2*(1+t)=1)
    (ht : 0 < t) (hl : t < 1) (hc : 0 < c) (hr : 0 < r) (h1 : 2 < r^2)
    (rel : c = r*(1-c^2)) :
    is_povm 3 (inst r t j) ∧
    inst r t j 0 * inst r t j 1 ≠ inst r t j 1 * inst r t j 0 ∧
    qubit_measurement_coherence (inst r t j) false = Real.sqrt (1-t^2) ∧
    qubit_measurement_coherence (inst r t j) true =
      Real.sqrt (r^2/(1+r^2)) * Real.sqrt (1-t^2) := by
  have hu : 0 ≤ 1-t^2 := by nlinarith
  have h2 : 1 ≤ r^2 := by linarith
  have hv := isMeasurement t r c j hj e f ht hl
  have he := maxeq t r c j hj e f ht hu hc hr h2 rel
  refine ⟨hv,noncomm t r j ht h1 hj,he,le_antisymm ?_ ?_⟩
  · simpa [mul_comm] using upper t r c j hj e f ht hu hc hr h2 rel true
  rw [← he]
  have a : (AA r).IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j : 1;fin_cases i <;> fin_cases j <;> simp [AA]
  have b : (BB r).IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j : 1;fin_cases i <;> fin_cases j <;> simp [BB]
  apply qubit_readout_coupling_determinant _ hv _ _ a b
    (fun i => ⟨_,_,_,rfl⟩) rfl rfl rfl rfl rfl rfl (by positivity) _
  · rw [he]
    have h : area (inst r t j) (tilt 1 0 0) = Real.sqrt (1-t^2) := by
      rw [areaEq t r c j hj e f hu]
      simp [average,Fin.sum_univ_three,tilt,dir,g0,g1,g2,ReadCut.minor,gain]
      ring
    simpa [area,tilt,gain,Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_three] using h
  · simp [AA,BB,sq]

end
end TrineRead
open TrineRead

theorem qubit_threefold_readout (t r j : ℝ) (ht : 0 < t) (hl : t < 1)
    (hr : 0 < r) (h : r^2*t^2 = 1+t) (hj : 4*j^2 = 3) :
    let A : Matrix (Fin 3) (Fin 3) ℂ := !![1,0,(r:ℂ); 0,-1,0; (r:ℂ),0,0]
    let B : Matrix (Fin 3) (Fin 3) ℂ := !![0,1,0; 1,0,-(r:ℂ); 0,-(r:ℂ),0]
    let x : Fin 3 → ℝ := ![1,-1/2,-1/2]
    let y : Fin 3 → ℝ := ![0,j,-j]
    let E := fun i : Fin 3 => (1/3:ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
      (((t*x i/3:ℝ):ℂ)) • A + (((t*y i/3:ℝ):ℂ)) • B
    is_povm 3 E ∧ E 0 * E 1 ≠ E 1 * E 0 ∧
    qubit_measurement_coherence E false = Real.sqrt (1-t^2) ∧
    qubit_measurement_coherence E true =
      Real.sqrt (r^2/(1+r^2)) * Real.sqrt (1-t^2) := by
  let c := r*t/(1+t)
  have e : c * (1+t) = r*t := div_mul_cancel₀ _ (by positivity)
  have f : c^2 * (1+t) = 1 := by unfold c; field_simp; linarith
  have a : 2 < r^2 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ t^2 by positivity)
    rw [h]
    nlinarith
  have g : c = r*(1-c^2) := by
    apply mul_right_cancel₀ (show 1+t ≠ 0 by positivity)
    linear_combination e + r*f
  exact exactFamily t r c j hj e f ht hl (by unfold c; positivity) hr a g
