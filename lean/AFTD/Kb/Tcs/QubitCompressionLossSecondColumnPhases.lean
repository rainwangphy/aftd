import AFTD.Prelude
import AFTD.Kb.Tcs.QubitPhaseQuadraticMean
import AFTD.Kb.Tcs.QubitCompressionLossOffDiagonalUpperBound
import AFTD.Kb.Tcs.QubitCompressionLossDiagonalFamilyGe
import AFTD.Kb.Tcs.QubitCompressionLossUnitaryConj
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.C

/-!
# qubit_compression_loss_second_column_phases

Topic: quantum   Node: a93093736493

Provenance: helper lemma. OP-3544. Part of the conditional second-column argument for qubit_compression_loss_critical_dimension_uniform_gain, using arXiv:2612.14414 Eq. (3).

Fix a coordinate x and a probability vector p vanishing there. For any Hermitian family there is an orthonormal two-frame with first column the x coordinate vector and second column of squared moduli p. Twice its summed loss is bounded by the sum for each observable of the squared difference between the diagonal entry at x and the p-weighted diagonal mean, the p-weighted off-diagonal second moment with weights p_i p_k, and four times the p-weighted squared norm of column x.
-/

namespace QFiber
open Matrix Complex Finset QAverage
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
variable {n m : ℕ}
abbrev Sq (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Ph (d : ℕ) := Fin d → Fin 4
abbrev Frame (d : ℕ) := Matrix (Fin d) (Fin 2) ℂ

def score (B : Sq n) (x : Fin n) (p : Fin n → ℝ) :=
    normSq (B x x - ∑ i, (p i : ℂ) * B i i) +
    (∑ i, ∑ j, if i=j then 0 else p i * p j * normSq (B i j)) +
    4 * ∑ i, p i * normSq (B i x)
def entry (p : Fin n → ℝ) (z : Ph n) (i : Fin n) := (Real.sqrt (p i):ℂ) * phase z i
def Q (x : Fin n) (p : Fin n → ℝ) (z : Ph n) : Frame n :=
    Matrix.of fun i j => if j=0 then (if i=x then 1 else 0) else entry p z i
def off (B : Sq n) (p : Fin n → ℝ) : Sq n :=
    Matrix.of fun i j => if i=j then 0 else
      (Real.sqrt (p i):ℂ) * (Real.sqrt (p j):ℂ) * B i j

lemma unitary {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (s : ∑ i, p i=1)
    {x : Fin n} (hx : p x=0) (z : Ph n) : (Q x p z)ᴴ * Q x p z = 1 := by
  have h (i : Fin n) : conj (entry p z i) * entry p z i = (p i:ℂ) := by
    rw [← normSq_eq_conj_mul_self]
    simp [entry,normSq_mul,phase_one,normSq_ofReal,Real.mul_self_sqrt (hp i)]
  have t : entry p z x=0 := by simp [entry,hx]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Q,Matrix.mul_apply,ite_mul,mul_ite,t,← starRingEnd_apply,h,← ofReal_sum,s,
      Matrix.one_apply]

lemma value (B : Sq n) (x : Fin n) {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (z : Ph n) :
    ((Q x p z)ᴴ * B * Q x p z) 1 1 =
    (∑ i, (p i:ℂ) * B i i) + Z (off B p) z := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply,conjTranspose_apply,Q,Matrix.of_apply,one_ne_zero,
    if_false,← starRingEnd_apply,Z,mul_sum]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [show (p i:ℂ)*B i i = ∑ j, if i=j then (p j:ℂ)*B j j else 0 by simp,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases ij : i=j
  · subst j
    have c : conj (phase z i) * phase z i = 1 := by
      rw [← normSq_eq_conj_mul_self,phase_one,ofReal_one]
    have t : (Real.sqrt (p i):ℂ)*Real.sqrt (p i) = (p i:ℂ) := by
      rw [← ofReal_mul,Real.mul_self_sqrt (hp i)]
    simp only [entry,off,Matrix.of_apply,if_true,mul_zero,add_zero,map_mul,conj_ofReal]
    linear_combination
      (B i i * (p i:ℂ)) * c + (conj (phase z i)*phase z i*B i i)*t
  simp only [entry,off,Matrix.of_apply,if_neg ij,zero_add,map_mul,conj_ofReal,chi]
  ring

lemma energy (B : Sq n) {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (∑ i, ∑ j, normSq (off B p i j)) =
      ∑ i, ∑ j, if i=j then 0 else p i * p j * normSq (B i j) := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases ij : i=j
  · simp [off,ij]
  simp [off,ij,normSq_mul,normSq_ofReal,Real.mul_self_sqrt (hp i),Real.mul_self_sqrt (hp j)]

lemma shifted (M : Sq n) (hm : ∀ i, M i i = 0) (t : ℂ) :
    (∑ z, normSq (t - Z M z)) =
    (num n:ℝ)*(normSq t + ∑ i, ∑ j, normSq (M i j)) := by
  simp only [normSq_sub,sum_sub_distrib,sum_add_distrib,← mul_sum,← Complex.re_sum,
    ← map_sum,QMoment.centered _ hm,parseval _ hm,sum_const,card_univ,nsmul_eq_mul]
  simp [num,mul_add]

lemma crossed (B : Sq n) (x : Fin n) {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (∑ z, normSq (((Q x p z)ᴴ * B * Q x p z) 1 0)) =
      (num n:ℝ) * ∑ i, p i * normSq (B i x) := by
  let v := fun i => (Real.sqrt (p i):ℂ) * B i x
  have e (z : Ph n) : ((Q x p z)ᴴ * B * Q x p z) 1 0 = QMoment.lin v z := by
    rw [Matrix.mul_assoc]
    simp [QMoment.lin,Q,Matrix.mul_apply,entry,mul_ite,v,← starRingEnd_apply,
      mul_comm,mul_left_comm,mul_assoc]
  have h (i : Fin n) : normSq (v i) = p i * normSq (B i x) := by
    simp [v,normSq_mul,normSq_ofReal,Real.mul_self_sqrt (hp i)]
  simp_rw [e,← h]
  apply Complex.ofReal_injective
  simp only [ofReal_mul,ofReal_sum,QMoment.lin_split,sum_add_distrib,
    QMoment.centered _ (show ∀ i, QMoment.row v i i=0 by simp [QMoment.row]),
    add_zero,sum_const,card_univ,nsmul_eq_mul,ofReal_natCast,num]

def part (B : Sq n) (Q : Frame n) :=
    let C := Qᴴ * B * Q
    normSq (C 0 0 - C 1 1)/2 + normSq (C 0 1) + normSq (C 1 0)

lemma low (B : Sq n) (h : B.IsHermitian) (x : Fin n)
    {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (z : Ph n) :
    2 * part B (Q x p z) =
      normSq ((B x x - ∑ i, (p i:ℂ) * B i i) - Z (off B p) z) +
      4 * normSq (((Q x p z)ᴴ * B * Q x p z) 1 0) := by
  let C := (Q x p z)ᴴ * B * Q x p z
  have e : Cᴴ = C := by simp [C,h.eq,Matrix.mul_assoc]
  have c : conj (C 1 0) = C 0 1 := congrFun (congrFun e 0) 1
  have d : C 0 0 = B x x := by simp [C,Q,Matrix.mul_apply,mul_ite,ite_mul]
  change 2 * (normSq (C 0 0 - C 1 1)/2 + normSq (C 0 1) + normSq (C 1 0)) = _
  rw [d,← c,normSq_conj]
  unfold C
  rw [value B x hp,← sub_sub]
  ring

lemma single_mean (B : Sq n) (h : B.IsHermitian) (x : Fin n)
    {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (∑ z, 2 * part B (Q x p z)) = (num n:ℝ)*score B x p := by
  simp_rw [low B h x hp]
  rw [sum_add_distrib,shifted _ (by intro i; simp [off]),energy _ hp,← mul_sum,crossed _ _ hp]
  unfold score
  ring

lemma all_mean (A : Fin m → Sq n) (ha : ∀ j, (A j).IsHermitian) (x : Fin n)
    {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (∑ z, 2 * qubit_compression_loss A (Q x p z)) = (num n:ℝ)*∑ i, score (A i) x p := by
  have t (z : Ph n) : qubit_compression_loss A (Q x p z) = ∑ i, part (A i) (Q x p z) := by
    simp only [qubit_compression_loss,in1920_tl_normsq,part]
  simp_rw [t,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => single_mean _ (ha i) x hp
end
end QFiber

theorem qubit_compression_loss_second_column_phases {n m : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (ha : ∀ j, (A j).IsHermitian)
    (x : Fin n) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (s : ∑ i, p i=1) (hx : p x=0) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Q.conjTranspose * Q = 1 ∧
      (∀ i, Q i 0 = if i=x then 1 else 0) ∧ (∀ i, Complex.normSq (Q i 1) = p i) ∧
      2 * qubit_compression_loss A Q ≤
      ∑ j, (Complex.normSq (A j x x - ∑ i, (p i : ℂ) * A j i i) +
        (∑ i, ∑ k, if i=k then 0 else p i * p k * Complex.normSq (A j i k)) +
        4 * ∑ i, p i * Complex.normSq (A j i x)) := by
  let y := ∑ j, QFiber.score (A j) x p
  have ex : ∃ z : QFiber.Ph n, 2 * qubit_compression_loss A (QFiber.Q x p z) ≤ y := by
    by_contra! h
    have v := Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty (fun z _ => h z)
    rw [QFiber.all_mean A ha x hp,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at v
    exact (lt_irrefl _) v
  obtain ⟨z,h⟩ := ex
  refine ⟨QFiber.Q x p z,QFiber.unitary hp s hx z,fun i => by simp [QFiber.Q],?_,h⟩
  intro i
  simp [QFiber.Q,QFiber.entry,Complex.normSq_mul,Complex.normSq_ofReal,QAverage.phase_one,
    Real.mul_self_sqrt (hp i)]
