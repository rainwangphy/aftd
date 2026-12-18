import AFTD.Prelude
import AFTD.Kb.Tcs.QubitTracelessFrameHilbertSchmidtBessel
import AFTD.Kb.Tcs.QubitMinimumDiagonalIsotropicVariation
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.V

/-!
# qubit_local_minimum_kernel_variation

Topic: quantum   Node: 800e158f806e

Provenance: helper lemma. OP-3544, IN-2261. Theorem 1 and equations (3) and (7) of arXiv:2612.14414 give a zero-loss guarantee for at most n−2 Hermitian matrices and use local variations of the loss. The paper does not give the worst loss at a local minimum in the critical dimension. Companion estimates for the critical local minima result. Experiment 67078.

At a local minimum Q of the qubit compression loss for n−1 Hermitian matrices, take a variation Y with QᴴY=0 and each compression derivative scalar, expressed by QSpur.test A Q Y=0. Then the sum of the second order coefficients QSpur.chord at zero on the indicated unitary path is nonnegative.
-/

namespace QSpur
open Matrix Complex Finset Module
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

def vel (B : Matrix (Fin n) (Fin n) ℂ) (Q Y : Plane n) :=
  Yᴴ * B * Q + Qᴴ * B * Y
def cut (X : Two) := ((X 0 0-X 1 1).re,X 0 1)
def target (n : ℕ) := Two × (Fin (n-1) → ℝ × ℂ)

def test (A : Family n) (Q : Plane n) :
    Plane n →ₗ[ℝ] Two × (Fin (n-1) → ℝ × ℂ) where
  toFun Y := (Qᴴ*Y,fun i => cut (vel (A i) Q Y))
  map_add' Y Z := by
    simp only [vel,cut,conjTranspose_add, Matrix.add_mul,Matrix.mul_add,Matrix.add_apply,
      Prod.mk_add_mk, Pi.add_def,add_re,sub_re]
    congr 1
    funext
    apply Prod.ext <;> simp <;> abel
  map_smul' r Y := by
    simp only [vel, cut, RingHom.id_apply, conjTranspose_smul,star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, ← smul_add, Matrix.smul_apply, Prod.smul_mk,Pi.smul_def,← smul_sub,
      Complex.real_smul,← mul_sub,Complex.re_ofReal_mul,smul_eq_mul]
    <;> rfl

def dotProj (X : Fin k → Plane n) : Plane n →ₗ[ℝ] (Fin k → ℝ) where
  toFun Y := fun i => dotR (X i) Y
  map_add' Y Z := by funext i; simp [dot_add]
  map_smul' r Y := by funext i; simp [dot_smul']

lemma step_exists (A : Family n) (Q : Plane n) (X : Fin k → Plane n) (hk : k+5< n) :
    ∃ Y : Plane n, en Y = 1 ∧ test A Q Y = 0 ∧ ∀ i, dotR (X i) Y = 0 := by
  let g := (test A Q).prod (dotProj X)
  have h : LinearMap.ker g ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp only [Plane,Two,finrank_prod,finrank_matrix,finrank_pi_fintype,Complex.finrank_real_complex,
      finrank_self,Fintype.card_fin,sum_const,card_univ,smul_eq_mul]
    omega
  obtain ⟨Z,hZ,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have h0 := LinearMap.mem_ker.mp hZ
  let r := (Real.sqrt (en Z))⁻¹
  have p := en_pos Z hne
  refine ⟨r • Z,?_,?_⟩
  · rw [en_smul,show r=(Real.sqrt (en Z))⁻¹ from rfl,inv_pow, Real.sq_sqrt p.le,inv_mul_cancel₀ p.ne']
  have hf : g (r • Z) = 0 := by rw [map_smul,h0,smul_zero]
  exact ⟨congrArg Prod.fst hf, fun i => congrFun (congrArg Prod.snd hf) i⟩

lemma pick (A : Family n) (Q : Plane n) (k : ℕ) (hk : k+5≤n) :
    ∃ Y : Fin k → Plane n, ON Y ∧ ∀ i, test A Q (Y i) = 0 := by
  induction k with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨X,hX,hf⟩ := ih (by omega)
    obtain ⟨y,hy,he,ho⟩ := step_exists A Q X (by omega)
    refine ⟨Fin.cons y X,?_,?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · simpa [en] using hy
      · simp [dot_comm y,ho,Ne.symm (Fin.succ_ne_zero _)]
      · simp [ho]
      · simp [hX _ _]
    · intro i
      cases i using Fin.cases <;> simp [he,hf]

lemma vel_id (B : Matrix (Fin n) (Fin n) ℂ) (hB : Bᴴ=B)
    (Q Y : Plane n) (h : cut (vel B Q Y) = 0) : tl (vel B Q Y) = 0 := by
  let X := vel B Q Y
  have hX : Xᴴ=X := by
    simp only [X,vel,conjTranspose_add,conjTranspose_mul,conjTranspose_conjTranspose,hB,
      Matrix.mul_assoc,add_comm]
  have a : (X 0 0-X 1 1).re = 0 := congrArg Prod.fst h
  have b : X 0 1 = 0 := congrArg Prod.snd h
  have hh (i j : Fin 2) : conj (X j i) = X i j := congrFun (congrFun hX i) j
  have c : X 1 0 = 0 := by rw [← hh,b,map_zero]
  have d : X 1 1 = X 0 0 := by
    apply Complex.ext
    · rw [sub_re] at a; linarith
    have b0 := congrArg Complex.im (hh 0 0)
    have b1 := congrArg Complex.im (hh 1 1)
    simp only [conj_im] at b0 b1
    linarith
  change tl X = 0
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [tl,Matrix.trace,Fin.sum_univ_two,b,c,d] <;> ring
end
end QSpur

namespace QSpur
open Matrix Complex Finset Filter Topology
open scoped ComplexConjugate Matrix.Norms.Elementwise
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
local notation "SqN" => Matrix (Fin n) (Fin n) ℂ
def gen (Q Y : Plane n) := Y * Qᴴ - Q * Yᴴ
lemma gen_skew (Q Y : Plane n) : (gen Q Y)ᴴ = -(gen Q Y) := by simp [gen]
lemma gen1 (Q Y : Plane n) (h : Qᴴ*Q=1) (e : Qᴴ*Y=0) : gen Q Y * Q = Y := by
  have a : Yᴴ*Q=0 := by simpa using congrArg Matrix.conjTranspose e
  rw [gen,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,h,a]
  simp
lemma gen2 (Q Y : Plane n) (h : Qᴴ*Q=1) (e : Qᴴ*Y=0) :
    gen Q Y * gen Q Y * Q = -(Q*(Yᴴ*Y)) := by
  rw [Matrix.mul_assoc,gen1 Q Y h e,gen,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,e]
  simp

lemma gen_delta (Q Y : Plane n) (h : Qᴴ*Q=1) (e : Qᴴ*Y=0) (B : SqN) :
    Qᴴ * QIsotropic.delta (gen Q Y) B * Q = vel B Q Y + vel B Q Y := by
  let C := gen Q Y
  have hx : Qᴴ*(C+C)ᴴ = Yᴴ+Yᴴ := by
    rw [← conjTranspose_mul,Matrix.add_mul,gen1 Q Y h e,conjTranspose_add]
  have hz : (C+C)*Q = Y+Y := by rw [Matrix.add_mul,gen1 Q Y h e]
  rw [QIsotropic.delta,Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc Qᴴ _ B,
    hx, Matrix.mul_assoc Qᴴ (B*(C+C)) Q,Matrix.mul_assoc B _ Q,hz]
  simp only [vel,Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

lemma dencont (C : SqN) : ContinuousAt (fun t => (QIsotropic.den C t)⁻¹) (0:ℝ) := by
  have e : ContinuousAt (QIsotropic.den C) 0 := by unfold QIsotropic.den; fun_prop
  apply (continuousAt_matrix_inv (QIsotropic.den C 0) _).comp e
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (by simp [QIsotropic.den])

def pathQ (Q Y : Plane n) (t : ℝ) := QIsotropic.path (gen Q Y) t * Q
lemma pathQ_ok (Q Y : Plane n) (h : Qᴴ*Q=1) (t : ℝ) : (pathQ Q Y t)ᴴ * pathQ Q Y t = 1 := by
  rw [pathQ,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Qᴴ,QIsotropic.unit _ (gen_skew Q Y),
    Matrix.mul_one,h]
lemma pathQ_cont (Q Y : Plane n) : Tendsto (pathQ Q Y) (𝓝 0) (𝓝 Q) := by
  have ht := dencont (gen Q Y)
  have hc : ContinuousAt (pathQ Q Y) 0 := by
    unfold pathQ QIsotropic.path QIsotropic.first
    fun_prop
  simpa [pathQ,QIsotropic.path] using hc.tendsto

def shift (B C : SqN) (Q : Plane n) (t : ℝ) :=
  tl (Qᴴ*QIsotropic.err C B t*Q)
def chord (B C : SqN) (Q : Plane n) (t : ℝ) :=
  2 * dotR (tl (Qᴴ * B * Q)) (shift B C Q t) + t^2 * en (shift B C Q t)
lemma chord_cts (B C : SqN) (Q : Plane n) : ContinuousAt (chord B C Q) 0 := by
  have hd := dencont C
  have he : ContinuousAt (QIsotropic.err C B) 0 := by
    unfold QIsotropic.err QIsotropic.first QIsotropic.second
    fun_prop
  have h : ContinuousAt (shift B C Q) 0 := by
    unfold shift tl Matrix.trace
    simp only [diag_apply]
    fun_prop
  unfold chord en dotR Matrix.trace
  simp only [diag_apply]
  fun_prop

lemma line (Q Y : Plane n) (hq : Qᴴ*Q=1) (e : Qᴴ*Y=0) (B : SqN)
    (hv : tl (vel B Q Y) = 0) (t : ℝ) :
    loss ((pathQ Q Y t)ᴴ * B * pathQ Q Y t) =
      loss (Qᴴ*B*Q) + t^2 * chord B (gen Q Y) Q t := by
  let C := gen Q Y
  have eq : (pathQ Q Y t)ᴴ * B * pathQ Q Y t =
      Qᴴ*((QIsotropic.path C t)ᴴ*B*QIsotropic.path C t)*Q := by
    rw [pathQ,conjTranspose_mul]
    simp only [C,Matrix.mul_assoc]
  rw [eq,QIsotropic.expand _ B (gen_skew Q Y) t]
  simp only [loss, Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    gen_delta Q Y hq e,tl_add,tl_smul,hv, add_zero,smul_zero]
  rw [en_add,en_cmul,← Complex.ofReal_pow, dot_cmul]
  simp only [chord,shift,map_pow,normSq_ofReal]
  ring

lemma curvature (A : Family n) (Q Y : Plane n)
    (ha : ∀ i, (A i).IsHermitian) (hq : Qᴴ*Q=1) (ht : test A Q Y = 0)
    (hl : ∀ᶠ V in 𝓝 Q, Vᴴ*V=1 → qubit_compression_loss A Q ≤ qubit_compression_loss A V) :
    0 ≤ ∑ i, chord (A i) (gen Q Y) Q 0 := by
  have e : Qᴴ*Y=0 := congrArg Prod.fst ht
  let g := fun t => ∑ i, chord (A i) (gen Q Y) Q t
  have hc : ContinuousAt g 0 := by
    unfold ContinuousAt g
    exact tendsto_finsetSum _ (fun i _ => (chord_cts (A i) _ Q).tendsto)
  have dev (t : ℝ) : qubit_compression_loss A (pathQ Q Y t) =
      qubit_compression_loss A Q + t^2*g t := by
    unfold g
    rw [asSum,asSum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => line Q Y hq e _ (vel_id _ (ha i).eq Q Y
      (congrFun (congrArg Prod.snd ht) i)) t
  apply ge_of_tendsto (hc.continuousWithinAt (s:={0}ᶜ) : Tendsto _ _ _)
  have hm := (pathQ_cont Q Y).eventually hl
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hm] with t nt h
  have a := h (pathQ_ok Q Y hq t)
  rw [dev] at a
  have hn : t ≠ 0 := nt
  exact nonneg_of_mul_nonneg_right (by linarith only [a] : 0 ≤ t^2*g t) (by positivity)
end
end QSpur

theorem qubit_local_minimum_kernel_variation {n : ℕ} (A : QSpur.Family n) (Q Y : QSpur.Plane n)
    (ha : ∀ i, (A i).IsHermitian) (hq : Q.conjTranspose*Q=1) (ht : QSpur.test A Q Y = 0)
    (hl : ∀ᶠ V in nhds Q, V.conjTranspose*V=1 → qubit_compression_loss A Q ≤ qubit_compression_loss A V) :
    0 ≤ ∑ i, QSpur.chord (A i) (QSpur.gen Q Y) Q 0 := by exact QSpur.curvature A Q Y ha hq ht hl
