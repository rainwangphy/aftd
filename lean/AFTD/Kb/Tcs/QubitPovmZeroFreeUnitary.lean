import AFTD.Prelude
import AFTD.Kb.Tcs.QubitPovmNearCoordinateLower
import AFTD.Kb.Tcs.QubitPovmSkewSupport
import AFTD.Kb.Tcs.QubitDiagonalReadoutOfCutBound
import AFTD.Kb.Tcs.QubitSkewCutPovmUpper
import AFTD.Kb.Tcs.IsPovm
import AFTD.Kb.Tcs.QubitMeasurementCoherence
import AFTD.Kb.Tcs.MatrixIsometry
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.G

/-!
# qubit_povm_zero_free_unitary

Topic: quantum   Node: 48d7f7759487

Provenance: helper lemma. Step toward the lower bound in OP-4063, proposed here after arXiv:2612.14414.

For any n-outcome POVM E on complex n-space with zero free qubit coherence there exists a complex n by n unitary U such that E i is U* times the ith coordinate projector times U for each i.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexInnerProductSpace ComplexOrder MatrixOrder
open Matrix Finset ReadCut Filter Topology
namespace ReadAround
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
variable {n : ℕ}

def axes (j k : Fin n) : ReadCut.Code n :=
  Matrix.of fun i => ![if i = j then 1 else 0, if i = k then 1 else 0]

lemma axesIso (j k : Fin n) (h : j ≠ k) : (axes j k).Isometry := by
  unfold Matrix.Isometry
  ext a b : 1
  fin_cases a <;> fin_cases b <;> simp [axes,Matrix.mul_apply,h,Ne.symm h]

lemma vanishMinor (E : Ops n) (hf : qubit_measurement_coherence E false = 0)
    (i : Fin n) (B : Mat n) (e : E i = Bᴴ * B) (a b j k : Fin n) :
    B a j * B b k = B a k * B b j := by
  by_cases hj : j = k
  · rw [hj]
  let Q := axes j k
  have v := valueLe E false Q (axesIso j k hj) (by simp)
  rw [hf] at v
  have h : Real.sqrt (Qᴴ * E i * Q).det.re ≤ 0 :=
    le_trans (Finset.single_le_sum (f:=fun r => Real.sqrt (Qᴴ * E r * Q).det.re)
      (fun _ _ => Real.sqrt_nonneg _) (mem_univ i)) v
  rw [e,← wedge] at h
  have d : D (fun _ => 1) (B*Q) = 0 := by
    have p := posD (p:=fun _ => 1) (fun _ => zero_le_one) (B*Q)
    exact (Real.sqrt_eq_zero p).mp (le_antisymm h (Real.sqrt_nonneg _))
  have g := sumterm (fun _ => 1) (B*Q)
  rw [d,mul_zero] at g
  have z := (Finset.sum_eq_zero_iff_of_nonneg
    (fun s _ => posTerm (p:=fun _ => 1) (fun _ => zero_le_one) (B*Q) s)).mp g (a,b) (mem_univ _)
  simpa [term,minor,Q,axes,Matrix.mul_apply,sub_eq_zero] using z

lemma gramRow (B : Mat n)
    (m : ∀ a b j k, B a j * B b k = B a k * B b j) :
    ∃ u : W n, ∀ j k, (Bᴴ * B) j k = conj (u j) * u k := by
  by_cases hz : ∀ a j, B a j = 0
  · exact ⟨0,fun j k => by simp [Matrix.mul_apply,hz]⟩
  push Not at hz
  obtain ⟨b,l,h⟩ := hz
  let r (j : Fin n) := B b j / B b l
  have br (a j : Fin n) : B a j = B a l * r j := by
    unfold r
    rw [← mul_div_assoc,eq_div_iff h]
    exact m _ _ _ _
  let d := ∑ a, Complex.normSq (B a l)
  have hd : 0 ≤ d := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  have he : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = ∑ a, conj (B a l) * B a l := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt hd]
    simp only [d,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]
  refine ⟨fun j => (Real.sqrt d : ℂ) * r j,fun j k => ?_⟩
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,map_mul,
    Complex.conj_ofReal]
  rw [mul_mul_mul_comm,he,Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [br a j,br a k,map_mul]
  ring

end
end ReadAround
open ReadAround

theorem qubit_povm_zero_free_unitary {n : ℕ} (E : Fin n → Matrix (Fin n) (Fin n) ℂ)
    (hE : is_povm n E) (hf : qubit_measurement_coherence E false = 0) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, U.conjTranspose * U = 1 ∧
      ∀ i, E i = U.conjTranspose *
        Matrix.diagonal (fun j : Fin n => if j = i then (1 : ℂ) else 0) * U := by
  have a (i : Fin n) : ∃ u : W n, ∀ j k, E i j k = conj (u j) * u k := by
    obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hE.1 i).nonneg
    rw [Matrix.star_eq_conjTranspose] at hB
    rw [hB]
    exact gramRow B (vanishMinor E hf i B hB)
  choose u hu using a
  let U : Mat n := Matrix.of u
  have g (i : Fin n) : E i = Uᴴ * SkewApprox.e i * U := by
    ext j k : 1
    rw [hu]
    simp [SkewApprox.e,Matrix.mul_apply,U,diagonal_apply,ite_mul,mul_ite]
  refine ⟨U,?_,g⟩
  have t := hE.2
  simp only [g,← Matrix.sum_mul,← Matrix.mul_sum,SkewApprox.eSum,Matrix.mul_one] at t
  exact t
