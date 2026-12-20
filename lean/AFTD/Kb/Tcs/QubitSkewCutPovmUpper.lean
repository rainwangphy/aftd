import AFTD.Prelude
import AFTD.Kb.Tcs.QubitDiagonalReadoutOfCutBound
import AFTD.Kb.Tcs.MatrixCoordinateCutRatio
import AFTD.Kb.Tcs.MatrixCoordinateCut
import AFTD.Kb.Tcs.QubitMeasurementCoherence
import AFTD.Kb.Tcs.IsPovm
import AFTD.Kb.Tcs.MatrixIsometry
import AFTD.Kb.Tcs.RCLikeInstOrderClosed
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.M

/-!
# qubit_skew_cut_povm_upper

Topic: quantum   Node: 5e73ecf27800

Provenance: original. Related work: OP-4063, proposed here after arXiv:2612.14414, Corollary 2 and Proposition 3. Upper direction of the conjectured comparison.

For every nonzero complex n by n matrix S with Sᵀ = −S and every ε > 0 there exists an n-outcome POVM on complex n-space with positive unconstrained qubit coherence F whose zero-error readable coherence Z satisfies Z/F < matrix_coordinate_cut_ratio S + ε.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder
namespace SkewApprox
open Matrix Finset ReadCut Filter Topology
noncomputable section
set_option maxHeartbeats 900000
variable {n : ℕ}
abbrev Par (n : ℕ) := ℝ × Mat n × Mat n
def e (i : Fin n) : Mat n := diagonal fun j => if j = i then 1 else 0
def effect (p : Par n) (i : Fin n) : Mat n :=
  p.2.1ᴴ * e i * p.2.1 + ((p.1 : ℂ) • p.2.2)ᴴ * e i * ((p.1 : ℂ) • p.2.2)
def score (p : Par n) (Q : Code n) : ℝ :=
  ∑ i, ‖(p.2.1 * Q) i 0 * (p.2.2 * Q) i 1 - (p.2.1 * Q) i 1 * (p.2.2 * Q) i 0‖
def atZero (S : Mat n) : Par n := (0,1,S)
def good (p : Par n) (Q : Code n) := ∀ i, (Qᴴ * effect p i * Q) 0 1 = 0
lemma contScore : Continuous (fun z : Par n × Code n => score z.1 z.2) := by
  unfold score
  fun_prop
lemma closedGood : IsClosed {z : Par n × Code n | good z.1 z.2} := by
  simp only [good,Set.setOf_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_eq _ continuous_const
  unfold effect
  fun_prop
lemma eSum : (∑ i : Fin n, e i) = 1 := by
  ext j k
  by_cases h : j = k <;> simp [Matrix.sum_apply,e,diagonal_apply,Matrix.one_apply,h]
lemma ePos (i : Fin n) : (e i).PosSemidef := by
  apply PosSemidef.diagonal
  intro j
  by_cases h : j = i <;> simp [h]
lemma normalize (p : Par n)
    (h : p.2.1ᴴ * p.2.1 + ((p.1 : ℂ) • p.2.2)ᴴ * ((p.1 : ℂ) • p.2.2) = 1) :
    is_povm n (effect p) := by
  constructor
  · intro i
    exact ((ePos i).conjTranspose_mul_mul_same _).add ((ePos i).conjTranspose_mul_mul_same _)
  · simp only [effect,sum_add_distrib,← Matrix.sum_mul,← Matrix.mul_sum,eSum,Matrix.mul_one,h]
lemma entry (R : Mat n) (Q : Code n) (i : Fin n) (a b : Fin 2) :
    (Qᴴ * (Rᴴ * e i * R) * Q) a b = conj ((R*Q) i a) * (R*Q) i b := by
  rw [show Qᴴ * (Rᴴ * e i * R) * Q = (R*Q)ᴴ * e i * (R*Q) by simp [Matrix.mul_assoc]]
  simp [Matrix.mul_apply,e,diagonal_apply]
  left; exact sum_congr rfl fun _ _ => mul_comm _ _
end
end SkewApprox
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
namespace SkewApprox
open Matrix Finset ReadCut Filter Topology
noncomputable section
set_option maxHeartbeats 900000
variable {n : ℕ}
lemma compressed (p : Par n) (Q : Code n) (i : Fin n) (a b : Fin 2) :
    (Qᴴ * effect p i * Q) a b =
      conj ((p.2.1 * Q) i a) * (p.2.1 * Q) i b +
      conj ((p.1:ℂ) * (p.2.2 * Q) i a) * ((p.1:ℂ) * (p.2.2 * Q) i b) := by
  simp only [effect,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,entry,Matrix.smul_mul,
    Matrix.smul_apply,smul_eq_mul]
lemma gramDet (a b c d : ℂ) (s : ℝ) :
    Real.sqrt ((conj a * a + conj (s*c) * (s*c)) * (conj b * b + conj (s*d) * (s*d)) -
      (conj a * b + conj (s*c) * (s*d)) * (conj b * a + conj (s*d) * (s*c))).re =
      |s| * ‖a*d-b*c‖ := by
  have h : (conj a * a + conj (s*c) * (s*c)) * (conj b * b + conj (s*d) * (s*d)) -
      (conj a * b + conj (s*c) * (s*d)) * (conj b * a + conj (s*d) * (s*c)) =
      (Complex.normSq ((s:ℂ)*(a*d-b*c)) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [map_mul,map_sub]
    ring
  rw [h,Complex.ofReal_re,← Complex.norm_def,norm_mul,Complex.norm_real,Real.norm_eq_abs]
lemma value (p : Par n) (Q : Code n) :
    (∑ i, Real.sqrt (Qᴴ * effect p i * Q).det.re) = |p.1| * score p Q := by
  rw [score,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [det_fin_two,compressed,gramDet]
lemma goodZero (S : Mat n) (Q : Code n) (h : good (atZero S) Q) :
    ∀ i, Q i 0 = 0 ∨ Q i 1 = 0 := by
  intro i
  simpa [compressed,atZero] using h i
lemma framesCompact (n : ℕ) : IsCompact {Q : Code n | Q.Isometry} := by
  apply (isCompact_closedBall (0 : Code n) 1).of_isClosed_subset
  · unfold Matrix.Isometry
    exact isClosed_eq (by fun_prop) continuous_const
  intro Q hQ
  rw [Metric.mem_closedBall, dist_zero_right]
  have e := Matrix.l2_opNorm_conjTranspose_mul_self Q
  rw [show Qᴴ*Q=1 from hQ,norm_one] at e
  nlinarith
def cuts (S : Mat n) := univ.sup' univ_nonempty (fun A => ‖matrix_coordinate_cut S A‖)
lemma cuts_pos (S : Mat n) : 0 ≤ cuts S :=
  le_trans (norm_nonneg (matrix_coordinate_cut S ∅)) (le_sup' (fun A => ‖matrix_coordinate_cut S A‖) (mem_univ _))
def colV (Q : Code n) (a : Fin 2) : V n := WithLp.toLp 2 (fun i => Q i a)
lemma colUnit (Q : Code n) (h : Q.Isometry) (a : Fin 2) : ‖colV Q a‖ = 1 := by
  have w := congrArg (fun M => M a a) (show Qᴴ * Q = 1 from h)
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq,one_pow]
  apply Complex.ofReal_injective
  simpa only [Complex.sq_norm,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_one,colV,PiLp.toLp_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.one_apply_eq,Complex.star_def] using w
lemma cutBound (S : Mat n) (Q : Code n) (h : Q.Isometry) (a b : Fin 2)
    (d : ∀ i, Q i a = 0 ∨ Q i b = 0) :
    (∑ i, ‖Q i a‖ * ‖(S * Q) i b‖) ≤ cuts S := by
  classical
  let A := univ.filter fun i => Q i a ≠ 0
  let T := matrix_coordinate_cut S A
  have ht : ‖T‖ ≤ cuts S := le_sup' (fun B => ‖matrix_coordinate_cut S B‖) (mem_univ A)
  have e (i : Fin n) : ‖Q i a‖ * ‖(S * Q) i b‖ =
      ‖colV Q a i‖ * ‖L T (colV Q b) i‖ := by
    simp only [L,Matrix.ofLp_toEuclideanCLM,colV,WithLp.ofLp_toLp,PiLp.toLp_apply,
      Matrix.mulVec,dotProduct,Matrix.mul_apply]
    by_cases hi : Q i a = 0
    · simp [hi]
    congr 2
    refine sum_congr rfl fun j _ => ?_
    rcases d j with h|h <;> simp [T,matrix_coordinate_cut,A,hi,h]
  simp_rw [e]
  apply (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
  rw [← EuclideanSpace.norm_eq,← EuclideanSpace.norm_eq,colUnit Q h,one_mul]
  exact ((L T).le_opNorm (colV Q b)).trans (by rw [colUnit Q h,mul_one];exact ht)
lemma zeroUpper (S : Mat n) (Q : Code n) (h : Q.Isometry) (g : good (atZero S) Q) :
    score (atZero S) Q ≤ 2 * cuts S := by
  simp only [score,atZero,Matrix.one_mul]
  apply (sum_le_sum (fun i _ => norm_sub_le _ _)).trans
  simp only [norm_mul,sum_add_distrib,two_mul]
  have d := goodZero _ _ g
  exact add_le_add (cutBound S Q h 0 1 d) (cutBound S Q h 1 0 fun i => (d i).symm)
lemma swap (S : Mat n) (hs : Sᵀ = -S) (x y : Fin n → ℂ) :
    y ⬝ᵥ (S *ᵥ x) = -(x ⬝ᵥ (S *ᵥ y)) := by
  have h := vecMul_transpose S y
  rw [hs,vecMul_neg] at h
  rw [dotProduct_mulVec,← h,dotProduct_neg,dotProduct_comm,neg_neg]
lemma zeroLower (S : Mat n) (hs : Sᵀ = -S) (Q : Code n) :
    2 * form S Q ≤ score (atZero S) Q := by
  let x := fun i => Q i 0
  let y := fun i => Q i 1
  have h : form S Q = (x ⬝ᵥ (S *ᵥ y)).re := by
    simp only [form,x,y,dotProduct,mulVec,Finset.mul_sum,Complex.re_sum,mul_left_comm,
      mul_comm,mul_assoc]
  have e : (∑ i, (Q i 0 * (S * Q) i 1 - Q i 1 * (S * Q) i 0)) =
      x ⬝ᵥ (S *ᵥ y) - y ⬝ᵥ (S *ᵥ x) := by
    rw [sum_sub_distrib]
    rfl
  simp only [score,atZero,Matrix.one_mul]
  apply le_trans _ (norm_sum_le _ _)
  apply le_trans _ (Complex.re_le_norm _)
  rw [e,swap S hs x y,h,Complex.sub_re,Complex.neg_re]
  linarith
lemma zeroOrtho (S : Mat n) (hs : Sᵀ = -S) (v : V n) :
    ∑ j, L S v j * v j = 0 := by
  have h := swap S hs v.ofLp v.ofLp
  have e : v.ofLp ⬝ᵥ (S *ᵥ v.ofLp) = 0 := by
    linear_combination h / 2
  rw [dotProduct_comm] at e
  simpa only [L,Matrix.ofLp_toEuclideanCLM,dotProduct] using e
lemma frameUnit (u v : V n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : ∑ j, u j * v j = 0) : (frame u v).Isometry := by
  have k : ∑ j, conj (v j) * conj (u j) = 0 := by
    simpa [mul_comm] using congrArg (starRingEnd ℂ) h
  unfold Matrix.Isometry
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [frame,Matrix.mul_apply,Matrix.one_apply,mul_comm (u _) (conj (u _)),
      conjprod u hu,conjprod v hv,h,k]
lemma freeWitness (S : Mat n) (hs : Sᵀ = -S) (v : V n) (hv : ‖v‖ = 1) (w : 0 < ‖L S v‖) :
    ∃ Q : Code n, Q.Isometry ∧ 2 * ‖L S v‖ ≤ score (atZero S) Q := by
  let u := (((‖L S v‖)⁻¹ : ℝ) : ℂ) • L S v
  have hu : ‖u‖ = 1 := by
    simp only [u,Complex.ofReal_inv]
    exact norm_smul_inv_norm (norm_pos_iff.mp w)
  have e : ∑ j, u j * v j = 0 := by
    simp only [u,PiLp.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,zeroOrtho S hs v,mul_zero]
  refine ⟨frame u v,frameUnit u v hu hv e,le_trans ?_ (zeroLower S hs _)⟩
  rw [frame_inner]
  have b : (inner ℂ u (L S v)).re = ‖L S v‖ := by
    unfold u
    rw [inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul]
    have ht : (inner ℂ (L S v) (L S v)).re = ‖L S v‖ ^ 2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
    rw [ht]
    field_simp
  rw [b]
def partT (S : Mat n) (s : ℝ) := ((s:ℂ)^2) • (Sᴴ * S)
def base (S : Mat n) (s : ℝ) := (1 : Mat n) + partT S s
def curve (S : Mat n) (s : ℝ) : Par n :=
  (2*s,(1-partT S s) * (base S s)⁻¹,S * (base S s)⁻¹)
@[simp] lemma baseZero (S : Mat n) : base S 0 = 1 := by simp [base,partT]
@[simp] lemma curveZero (S : Mat n) : curve S 0 = atZero S := by
  simp [curve,atZero,partT]
lemma contBase (S : Mat n) : Continuous (base S) := by unfold base partT; fun_prop
lemma contCurve (S : Mat n) : ContinuousAt (curve S) 0 := by
  have hi : ContinuousAt (fun s => (base S s)⁻¹) 0 := by
    refine (continuousAt_matrix_inv (base S 0) ?_).comp (contBase S).continuousAt
    simp only [baseZero,Matrix.det_one]
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ one_ne_zero
  have hp : Continuous (partT S) := by unfold partT; fun_prop
  exact (continuousAt_const.mul continuousAt_id).prodMk_nhds
    (((continuousAt_const.sub hp.continuousAt).mul hi).prodMk_nhds (continuousAt_const.mul hi))
lemma ident (S : Mat n) (s : ℝ) :
    (1-partT S s)ᴴ * (1-partT S s) + (((2*s:ℝ):ℂ) • S)ᴴ * (((2*s:ℝ):ℂ) • S) =
      (base S s)ᴴ * base S s := by
  have t : (partT S s)ᴴ = partT S s := by simp [partT,Complex.star_def]
  have v : (((2*s:ℝ):ℂ) • S)ᴴ * (((2*s:ℝ):ℂ) • S) =
      partT S s + partT S s + (partT S s + partT S s) := by
    rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    simp only [Complex.star_def,Complex.conj_ofReal,partT,← add_smul]
    congr 1
    push_cast
    ring
  rw [v,base,conjTranspose_sub,conjTranspose_add,conjTranspose_one,t]
  noncomm_ring
lemma povmCurve (S : Mat n) (s : ℝ) (h : (base S s).det ≠ 0) :
    is_povm n (effect (curve S s)) := by
  apply normalize
  have u := mul_nonsing_inv (base S s) (isUnit_iff_ne_zero.mpr h)
  let N := (base S s)⁻¹
  have t (W : Mat n) : (W*N)ᴴ*(W*N)=Nᴴ*(Wᴴ*W)*N := by simp [Matrix.mul_assoc]
  change ((1-partT S s) * N)ᴴ * ((1-partT S s) * N) +
    (((2*s:ℝ):ℂ) • (S*N))ᴴ * (((2*s:ℝ):ℂ) • (S*N)) = 1
  rw [← Matrix.smul_mul,t,t,← Matrix.add_mul,← Matrix.mul_add,ident,← t]
  unfold N
  rw [u,conjTranspose_one,Matrix.one_mul]
lemma nearby (S : Mat n) (b : ℝ) (hb : 2*cuts S < b) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ Q : Code n, Q.Isometry → good (curve S s) Q → score (curve S s) Q < b := by
  let U := {z : Par n × Code n | good z.1 z.2}ᶜ ∪ {z | score z.1 z.2 < b}
  have ho : IsOpen U := closedGood.isOpen_compl.union (isOpen_lt contScore continuous_const)
  have hp : ({atZero S} : Set (Par n)) ×ˢ {Q : Code n | Q.Isometry} ⊆ U := by
    rintro ⟨p,Q⟩ ⟨(rfl : p = atZero S),h⟩
    exact or_iff_not_imp_left.mpr fun g => (zeroUpper S Q h (not_not.mp g)).trans_lt hb
  obtain ⟨W,V,wo,_,ws,vq,sub⟩ :=
    generalized_tube_lemma isCompact_singleton (framesCompact n) ho hp
  have hw : curve S 0 ∈ W := by rw [curveZero];exact ws rfl
  filter_upwards [(contCurve S).eventually (wo.eventually_mem hw)] with s hs Q hQ g
  exact (sub (show (curve S s,Q) ∈ W ×ˢ V from ⟨hs,vq hQ⟩)).resolve_left (fun u => u g)
lemma select (S : Mat n) (hs : Sᵀ = -S) (a : ℝ) (ha : 0 < a) (h : cuts S < a * ‖S‖) :
    ∃ Q : Code n, Q.Isometry ∧ 2 * cuts S < a * score (atZero S) Q := by
  have u : cuts S/a < ‖L S‖ := by
    rw [L,l2_opNorm_toEuclideanCLM]
    exact (div_lt_iff₀' ha).mpr h
  have e : ∃ v : V n, ‖v‖ = 1 ∧ cuts S/a < ‖L S v‖ := by
    by_contra! t
    exact u.not_ge (ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg (cuts_pos _) ha.le) t)
  obtain ⟨v,hv,hg⟩ := e
  obtain ⟨Q,hQ,hf⟩ := freeWitness S hs v hv ((div_nonneg (cuts_pos _) ha.le).trans_lt hg)
  exact ⟨Q,hQ,by linarith [(div_lt_iff₀' ha).mp hg,mul_le_mul_of_nonneg_left hf ha.le]⟩
lemma freeLe (p : Par n) (Q : Code n) (hQ : Q.Isometry) :
    |p.1| * score p Q ≤ qubit_measurement_coherence (effect p) false := by
  have z : Continuous (fun R : Code n => (p,R)) := continuous_const.prodMk continuous_id
  have y := (contScore (n:=n)).comp z
  change Continuous (fun R : Code n => score p R) at y
  have hc : Continuous (fun R : Code n => |p.1| * score p R) := continuous_const.mul y
  obtain ⟨C,hC⟩ := (framesCompact n).bddAbove_image (f:=fun R => |p.1| * score p R) hc.continuousOn
  apply le_csSup
  · refine ⟨C,?_⟩
    rintro _ ⟨R,hr,_,rfl⟩
    rw [value]
    exact hC ⟨R,hr,rfl⟩
  exact ⟨Q,hQ,by simp,(value _ _).symm⟩
lemma readLe (p : Par n) (b : ℝ) (hb : 0 ≤ b)
    (g : ∀ Q : Code n, Q.Isometry → good p Q → score p Q < b) :
    qubit_measurement_coherence (effect p) true ≤ |p.1| * b := by
  apply Real.sSup_le _ (mul_nonneg (abs_nonneg _) hb)
  rintro _ ⟨Q,hQ,h,rfl⟩
  rw [value]
  exact mul_le_mul_of_nonneg_left (g Q hQ (h rfl)).le (abs_nonneg _)
lemma obtainPOVM (S : Mat n) (hs : Sᵀ = -S) (a : ℝ) (ha : 0 < a)
    (h : cuts S < a * ‖S‖) :
    ∃ E : Fin n → Mat n, is_povm n E ∧ 0 < qubit_measurement_coherence E false ∧
      qubit_measurement_coherence E true / qubit_measurement_coherence E false < a := by
  obtain ⟨Q,hQ,hfree⟩ := select S hs a ha h
  obtain ⟨b,hb,hb'⟩ := exists_between hfree
  have bpos : 0 < b := (mul_nonneg (by norm_num) (cuts_pos S)).trans_lt hb
  have z : ContinuousAt (fun s : ℝ => (curve S s,Q)) 0 := (contCurve S).prodMk_nhds continuousAt_const
  have y := (contScore (n:=n)).continuousAt.comp z
  change ContinuousAt (fun s : ℝ => score (curve S s) Q) 0 at y
  have ct : ContinuousAt (fun s => a * score (curve S s) Q) 0 := continuousAt_const.mul y
  have big : ∀ᶠ s : ℝ in 𝓝 0, b < a * score (curve S s) Q :=
    ct.eventually (lt_mem_nhds (by simpa only [curveZero] using hb'))
  have detok : ∀ᶠ s : ℝ in 𝓝 0, (base S s).det ≠ 0 :=
    (contBase S).matrix_det.continuousAt.eventually_ne (by simp)
  have all := (nearby S b hb).and (big.and detok)
  obtain ⟨s,⟨u,v,w⟩,sp⟩ := ((all.filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))).and
    self_mem_nhdsWithin).exists
  let p := curve S s
  have hp : 0 < |p.1| := abs_pos.mpr (ne_of_gt (mul_pos (by norm_num) (show 0<s from sp)))
  have pos : 0 < score p Q := pos_of_mul_pos_right (bpos.trans v) ha.le
  have g := freeLe p Q hQ
  have f := (mul_pos hp pos).trans_le g
  refine ⟨effect p,povmCurve S s w,f,(div_lt_iff₀ f).mpr ?_⟩
  apply (readLe p b bpos.le u).trans_lt
  exact (mul_lt_mul_of_pos_left v hp).trans_le (by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left g ha.le)
end
end SkewApprox
open SkewApprox

theorem qubit_skew_cut_povm_upper {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ)
    (hn : S ≠ 0) (hs : Sᵀ = -S) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Fin n → Matrix (Fin n) (Fin n) ℂ, is_povm n E ∧
      0 < qubit_measurement_coherence E false ∧
      qubit_measurement_coherence E true / qubit_measurement_coherence E false <
        matrix_coordinate_cut_ratio S + ε := by
  have h : 0 ≤ cuts S / ‖S‖ := div_nonneg (cuts_pos S) (norm_nonneg S)
  apply obtainPOVM S hs _ (add_pos_of_nonneg_of_pos h hε)
  exact (div_lt_iff₀ (norm_pos_iff.mpr hn)).mp (lt_add_of_pos_right _ hε)
