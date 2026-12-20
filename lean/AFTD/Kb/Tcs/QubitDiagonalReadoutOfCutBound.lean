import AFTD.Prelude
import AFTD.Kb.Tcs.MatrixCoordinateCutRatio
import AFTD.Kb.Tcs.MatrixCoordinateCut
import AFTD.Kb.Tcs.MatrixIsometry
import AFTD.Kb.Tcs.QubitDiagonalCompressionDeterminant
import AFTD.Kb.Tcs.QubitMeasurementCoherence
import AFTD.Kb.Tcs.RCLikeNormSqEqConjMulSelf
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.M

/-!
# qubit_diagonal_readout_of_cut_bound

Topic: quantum   Node: 520513097d7c

Provenance: original. Related work: OP-4063, proposed here. Related work includes the scalar compression threshold in arXiv:2612.14414, Theorem 1 and Corollary 2, and the feedback fidelity formula in quant-ph/0403092, Proposition 4.

Let n be any natural number and c a nonnegative real number. Assume c ≤ matrix_coordinate_cut_ratio S for every nonzero complex n by n matrix S satisfying Sᵀ = −S for ordinary transpose. For every real n by n array p with entries in [0,1], let E i be the complex diagonal matrix with entries p i j. Then c times qubit_measurement_coherence E false is at most qubit_measurement_coherence E true. No normalization of the column sums of p is required.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexInnerProductSpace
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
namespace ReadCut
noncomputable section
variable {n : ℕ}
abbrev Code (n : ℕ) := Matrix (Fin n) (Fin 2) ℂ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev V (n : ℕ) := EuclideanSpace ℂ (Fin n)
def minor (Q : Code n) (j k : Fin n) : ℂ :=
  Q j 0 * Q k 1 - Q j 1 * Q k 0
def term (p : Fin n → ℝ) (Q : Code n) (a : Fin n × Fin n) :=
  p a.1 * p a.2 * Complex.normSq (minor Q a.1 a.2)
def D (p : Fin n → ℝ) (Q : Code n) :=
  (Qᴴ * Matrix.diagonal (fun k => (p k : ℂ)) * Q).det.re
def eff (p : Fin n → Fin n → ℝ) (i : Fin n) :=
  Matrix.diagonal fun k => (p i k : ℂ)
lemma posTerm {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) (Q : Code n) (a : Fin n × Fin n) :
    0 ≤ term p Q a :=
  mul_nonneg (mul_nonneg (hp _) (hp _)) (Complex.normSq_nonneg _)
lemma sumterm (p : Fin n → ℝ) (Q : Code n) :
    (∑ a, term p Q a) = 2 * D p Q := by
  rw [Fintype.sum_prod_type]
  exact (qubit_diagonal_compression_determinant p Q).symm
lemma posD {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) (Q : Code n) : 0 ≤ D p Q := by
  have h := sum_nonneg (s := univ) fun j _ => posTerm hp Q j
  rw [sumterm] at h
  linarith
lemma upper {p : Fin n → ℝ} (hp : ∀ j, p j ∈ Set.Icc (0:ℝ) 1)
    (Q : Code n) (hQ : Q.Isometry) : D p Q ≤ 1 := by
  have h : D (fun _ => 1) Q = 1 := by
    change Qᴴ * Q = 1 at hQ
    simp [D, Matrix.diagonal_one, hQ]
  have t (a : Fin n × Fin n) : term p Q a ≤ term (fun _ => 1) Q a := by
    unfold term
    rw [one_mul,one_mul]
    exact mul_le_of_le_one_left (Complex.normSq_nonneg _)
      (mul_le_one₀ (hp _).2 (hp _).1 (hp _).2)
  have s := sum_le_sum (s := univ) fun a _ => t a
  rw [sumterm, sumterm, h] at s
  linarith
lemma Znonneg (p : Fin n → Fin n → ℝ) : 0 ≤ qubit_measurement_coherence (eff p) true := by
  apply Real.sSup_nonneg
  rintro _ ⟨Q,_,_,rfl⟩
  exact sum_nonneg fun _ _ => Real.sqrt_nonneg _
lemma Zge {p : Fin n → Fin n → ℝ} (hp : ∀ i j, p i j ∈ Set.Icc (0:ℝ) 1)
    (Q : Code n) (hQ : Q.Isometry) (hr : ∀ i, (Qᴴ * eff p i * Q) 0 1 = 0) :
    (∑ i, Real.sqrt (D (p i) Q)) ≤ qubit_measurement_coherence (eff p) true := by
  unfold qubit_measurement_coherence
  refine le_csSup ?_ ⟨Q,hQ,fun _ => hr,rfl⟩
  refine ⟨∑ _i : Fin n, (1:ℝ), ?_⟩
  rintro _ ⟨U,hu,_,rfl⟩
  exact sum_le_sum fun i _ => Real.sqrt_le_one.mpr (upper (hp i) U hu)
def form (S : Mat n) (R : Code n) : ℝ :=
  ∑ j, ∑ k, (S j k * (R j 0 * R k 1)).re
lemma twice (S : Mat n) (hs : Sᵀ = -S) (R : Code n) :
    2 * form S R = ∑ a : Fin n × Fin n, (S a.1 a.2 * minor R a.1 a.2).re := by
  rw [Fintype.sum_prod_type, two_mul]
  unfold form
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have h : S k j = -S j k := congrArg (fun M => M j k) hs
  rw [← Complex.add_re, h]
  apply congrArg Complex.re
  simp only [minor]
  ring
def part (p : Fin n → ℝ) (Q : Code n) : Mat n :=
  Matrix.of fun j k => ((p j * p k / Real.sqrt (D p Q) : ℝ) : ℂ) * conj (minor Q j k)
lemma part_skew (p : Fin n → ℝ) (Q : Code n) : (part p Q)ᵀ = -part p Q := by
  ext j k : 1
  have h : minor Q k j = -minor Q j k := by unfold minor; ring
  simp [part, h, mul_comm (p k : ℂ) (p j : ℂ)]
def cross (p : Fin n → ℝ) (Q R : Code n) (a : Fin n × Fin n) :=
  p a.1 * p a.2 * (conj (minor Q a.1 a.2) * minor R a.1 a.2).re
lemma twice_part (p : Fin n → ℝ) (Q R : Code n) :
    2 * form (part p Q) R = (∑ a, cross p Q R a) / Real.sqrt (D p Q) := by
  rw [twice _ (part_skew p Q), sum_div]
  refine sum_congr rfl fun a _ => ?_
  simp only [part, Matrix.of_apply, mul_assoc, Complex.re_ofReal_mul, cross]
  ring
lemma exact_part (p : Fin n → ℝ) (Q : Code n) :
    form (part p Q) Q = Real.sqrt (D p Q) := by
  have h := twice_part p Q Q
  have t (a : Fin n × Fin n) : cross p Q Q a = term p Q a := by
    simp [cross,term,← Complex.normSq_eq_conj_mul_self]
  simp_rw [t] at h
  rw [sumterm, mul_div_assoc, Real.div_sqrt] at h
  linarith
lemma cs {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) (Q R : Code n) :
    form (part p Q) R ≤ Real.sqrt (D p R) := by
  have t (a : Fin n × Fin n) :
      cross p Q R a ≤ Real.sqrt (term p Q a) * Real.sqrt (term p R a) := by
    have h := mul_nonneg (hp a.1) (hp a.2)
    unfold cross term
    rw [Real.sqrt_mul h, Real.sqrt_mul h, ← Complex.norm_def, ← Complex.norm_def,
      mul_mul_mul_comm, Real.mul_self_sqrt h]
    apply mul_le_mul_of_nonneg_left _ h
    exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
  have h := (sum_le_sum (s := univ) fun a _ => t a).trans
    (Real.sum_sqrt_mul_sqrt_le univ (posTerm hp Q) (posTerm hp R))
  rw [sumterm,sumterm,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), mul_mul_mul_comm,
    Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [twice_part]
  rcases (Real.sqrt_nonneg (D p Q)).eq_or_lt with e|e
  · rw [← e,div_zero]; positivity
  apply (div_le_iff₀ e).mpr
  exact h.trans_eq (by ring)
def dual (p : Fin n → Fin n → ℝ) (Q : Code n) : Mat n := ∑ i, part (p i) Q
lemma skew (p : Fin n → Fin n → ℝ) (Q : Code n) : (dual p Q)ᵀ = -dual p Q := by
  simp [dual, Matrix.transpose_sum, part_skew]
lemma eval_dual (p : Fin n → Fin n → ℝ) (Q R : Code n) :
    form (dual p Q) R = ∑ i, form (part (p i) Q) R := by
  simp only [form, dual, Matrix.sum_apply, sum_mul, Complex.re_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm
def X (Q : Code n) : V n := WithLp.toLp 2 fun j => conj (Q j 0)
def Y (Q : Code n) : V n := WithLp.toLp 2 fun j => Q j 1
def frame (u v : V n) : Code n := Matrix.of fun j => ![conj (u j), v j]
def L (S : Mat n) := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) S
lemma form_inner (S : Mat n) (Q : Code n) :
    form S Q = (inner ℂ (X Q) (L S (Y Q))).re := by
  simp only [L, X, Y, PiLp.inner_apply, RCLike.inner_apply, Matrix.ofLp_toEuclideanCLM,
    WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, PiLp.toLp_apply, Complex.conj_conj,
    form, sum_mul, mul_sum, Complex.re_sum, mul_comm, mul_left_comm, mul_assoc]
lemma frame_inner (S : Mat n) (u v : V n) :
    form S (frame u v) = (inner ℂ u (L S v)).re := by
  have hu : X (frame u v) = u := by ext j; simp [X,frame]
  have hv : Y (frame u v) = v := by ext j; simp [Y,frame]
  rw [form_inner, hu, hv]
lemma norms (Q : Code n) (hQ : Q.Isometry) : ‖X Q‖ = 1 ∧ ‖Y Q‖ = 1 := by
  have t (k : Fin 2) : (∑ j, ‖Q j k‖ ^ 2) = 1 := by
    apply Complex.ofReal_injective
    have h := congrArg (fun M => M k k) (show Qᴴ * Q = 1 from hQ)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.star_def] at h
    simpa only [Complex.sq_norm, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_one] using h
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [EuclideanSpace.norm_sq_eq, X, t]
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [EuclideanSpace.norm_sq_eq, Y, t]
lemma norm_lower (S : Mat n) (Q : Code n) (hQ : Q.Isometry) : form S Q ≤ ‖S‖ := by
  obtain ⟨hx,hy⟩ := norms Q hQ
  rw [form_inner]
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [hx,one_mul]
  exact ((L S).le_opNorm (Y Q)).trans_eq (by rw [hy, mul_one]; rfl)
lemma conjprod (u : V n) (h : ‖u‖ = 1) : (∑ j, conj (u j) * u j) = 1 := by
  have e := congrArg Complex.ofReal (show (∑ j, ‖u j‖ ^ 2) = 1 by
    rw [← EuclideanSpace.norm_sq_eq,h,one_pow])
  simpa only [Complex.sq_norm, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_one] using e
lemma good (u v : V n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : ∀ j, u j = 0 ∨ v j = 0) :
    (frame u v).Isometry := by
  have off (j : Fin n) : u j * v j = 0 := mul_eq_zero.mpr (h j)
  have off' (j : Fin n) : conj (v j) * conj (u j) = 0 := by
    rw [mul_comm, ← map_mul, off, map_zero]
  unfold Matrix.Isometry
  ext i k : 1
  fin_cases i <;> fin_cases k <;>
    simp [frame, Matrix.mul_apply, Matrix.one_apply, off, off', mul_comm (u _ ) (conj (u _)),
      conjprod u hu, conjprod v hv]
lemma read (u v : V n) (h : ∀ j, u j = 0 ∨ v j = 0) (p : Fin n → ℝ) :
    ((frame u v)ᴴ * Matrix.diagonal (fun j => (p j : ℂ)) * frame u v) 0 1 = 0 := by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun j _ => ?_
  rcases h j with e|e <;> simp [Matrix.mul_diagonal, frame, e]
lemma bilinear {p : Fin n → Fin n → ℝ} (hp : ∀ i j, p i j ∈ Set.Icc (0:ℝ) 1)
    (Q : Code n) (u v : V n) (h : ∀ j, u j = 0 ∨ v j = 0) :
    form (dual p Q) (frame u v) ≤ qubit_measurement_coherence (eff p) true * ‖u‖ * ‖v‖ := by
  by_cases hu : u = 0
  · simp [frame_inner,hu]
  by_cases hv : v = 0
  · simp [frame_inner,hv]
  let x : V n := ((‖u‖⁻¹ : ℝ) : ℂ) • u
  let y : V n := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hx : ‖x‖ = 1 := by simp only [x,Complex.ofReal_inv]; exact norm_smul_inv_norm hu
  have hy : ‖y‖ = 1 := by simp only [y,Complex.ofReal_inv]; exact norm_smul_inv_norm hv
  have hd (j : Fin n) : x j = 0 ∨ y j = 0 := by
    rcases h j with e|e <;> simp [x,y,e]
  have hm : form (dual p Q) (frame x y) ≤ qubit_measurement_coherence (eff p) true := by
    rw [eval_dual]
    refine le_trans (sum_le_sum fun i _ => cs (fun k => (hp i k).1) Q (frame x y)) ?_
    exact Zge hp _ (good x y hx hy hd) fun i => read x y hd (p i)
  rw [frame_inner] at hm ⊢
  simp only [x,y,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.re_ofReal_mul] at hm
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hv),inv_mul_le_iff₀ (norm_pos_iff.mpr hu)] at hm
  exact hm.trans_eq (by ring)
def mask (A : Finset (Fin n)) (x : V n) : V n :=
  WithLp.toLp 2 fun j => if j ∈ A then x j else 0
lemma contract (A : Finset (Fin n)) (x : V n) : ‖mask A x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun j _ => ?_
  by_cases h : j ∈ A <;> simp [mask,h,sq_nonneg]
lemma cut_eval (S : Mat n) (A : Finset (Fin n)) (x y : V n) :
    form (matrix_coordinate_cut S A) (frame x y) = form S (frame (mask A x) (mask Aᶜ y)) := by
  unfold form
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases hj : j ∈ A <;> by_cases hk : k ∈ A <;>
    simp [matrix_coordinate_cut, frame, mask, hj,hk]
lemma cut_le {p : Fin n → Fin n → ℝ} (hp : ∀ i j, p i j ∈ Set.Icc (0:ℝ) 1)
    (Q : Code n) (A : Finset (Fin n)) :
    ‖matrix_coordinate_cut (dual p Q) A‖ ≤ qubit_measurement_coherence (eff p) true := by
  let T := L (matrix_coordinate_cut (dual p Q) A)
  change ‖T‖ ≤ _
  refine T.opNorm_le_bound (Znonneg p) fun y => ?_
  let x := T y
  have hd (j : Fin n) : mask A x j = 0 ∨ mask Aᶜ y j = 0 := by
    by_cases h : j ∈ A <;> simp [mask,h]
  have h := bilinear hp Q _ _ hd
  rw [← cut_eval,frame_inner] at h
  change (inner ℂ x x).re ≤ _ at h
  have he : (inner ℂ x x).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [he, sq] at h
  change ‖x‖ ≤ _
  by_cases hx : x = 0
  · rw [hx, norm_zero]; exact mul_nonneg (Znonneg p) (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  refine h.trans ?_
  rw [mul_right_comm _ ‖y‖ ‖x‖]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (contract A x) (Znonneg p)) (contract Aᶜ y)
    (norm_nonneg _) (mul_nonneg (Znonneg p) (norm_nonneg _))
end
end ReadCut
open ReadCut

theorem qubit_diagonal_readout_of_cut_bound {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hcut : ∀ S : Matrix (Fin n) (Fin n) ℂ, S ≠ 0 → Sᵀ = -S → c ≤ matrix_coordinate_cut_ratio S)
    (p : Fin n → Fin n → ℝ) (hp : ∀ i j, p i j ∈ Set.Icc (0:ℝ) 1) :
    let E := fun i => Matrix.diagonal (fun j => (p i j : ℂ))
    c * qubit_measurement_coherence E false ≤ qubit_measurement_coherence E true := by
  change c * qubit_measurement_coherence (eff p) false ≤ qubit_measurement_coherence (eff p) true
  rcases hc.eq_or_lt with h|h
  · rw [← h,zero_mul]; exact Znonneg p
  apply (le_div_iff₀' h).mp
  refine Real.sSup_le ?_ (div_nonneg (Znonneg p) h.le)
  rintro _ ⟨Q,hQ,_,rfl⟩
  apply (le_div_iff₀' h).mpr
  have hS : form (dual p Q) Q = ∑ i, Real.sqrt (D (p i) Q) := by
    simp only [eval_dual, exact_part]
  change c * (∑ i, Real.sqrt (D (p i) Q)) ≤ _
  rw [← hS]
  refine (mul_le_mul_of_nonneg_left (norm_lower _ Q hQ) hc).trans ?_
  by_cases hz : dual p Q = 0
  · rw [hz,norm_zero,mul_zero]; exact Znonneg p
  have hle := (le_div_iff₀ (norm_pos_iff.mpr hz)).mp (hcut _ hz (skew p Q))
  exact hle.trans (Finset.sup'_le _ _ fun A _ => cut_le hp Q A)
