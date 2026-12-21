import AFTD.Prelude
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy

/-!
# flat_transverse_centered_bound

Topic: quantum   Node: 0178ed009bf1

Provenance: helper lemma. Helper for OP-4076, flat_observable_sharp_transverse_response. Reuses the channel identity from qubit_spherical_commutator_energy and the projection calculation of flat_observable_two_sided_energy.

Let A be a trace orthonormal family of r by r Hermitian matrices with flat squared signal c. Suppose c+1/r≤1/8. Let C be a nonzero Hermitian family with ∑ AᵢCᵢ=0 and N=∑‖Cᵢ‖² in Hilbert–Schmidt norm. Write P for trace projection onto A. If the sum of Re Tr(Cⱼ P(AⱼAᵢ) Cᵢ) over i,j is at least −N/r, then (1−2c)N+2∑ᵢⱼ Re Tr(Cⱼ Aᵢ Aⱼ Cᵢ) > 2N/r.
-/

open scoped Matrix
open Matrix Finset QUniform FlatAction
namespace FlatResidual
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A B C : Fam r m} {c : ℝ} {X : Mat r}

def act (A B : Fam r m) : Fam r m := fun j => ∑ i, A i * A j * B i
def cost (B : Fam r m) : ℝ := ∑ i, energy (B i)
def dotR (B C : Fam r m) : ℝ := ∑ i, (B i * C i).trace.re
def form (A B : Fam r m) (c : ℝ) :=
    (1-2*c) * cost B + 2 * dotR B (act A B)
def block (A C : Fam r m) : Fam r m := fun j => ∑ i, part A (A j * A i) * C i

lemma cost_pos (hn : B ≠ 0) : 0 < cost B := by
  obtain ⟨i,hi⟩ : ∃ i, B i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  exact sum_pos' (fun a _ => ep _) ⟨i,mem_univ i,en hi⟩

lemma cost_eq (hb : ∀ i, (B i).IsHermitian) : cost B = dotR B B := by
  simp only [cost,dotR,energy,fun i => (hb i).eq]

lemma dot_comm (B C : Fam r m) : dotR B C = dotR C B := by
  exact sum_congr rfl fun i _ => congrArg Complex.re (trace_mul_comm (B i) (C i))

lemma symm_act (ha : ∀ i, (A i).IsHermitian)
    (hb : ∀ i, (B i).IsHermitian) (hc : ∀ i, (C i).IsHermitian) :
    dotR B (act A C) = dotR C (act A B) := by
  simp only [dotR,act,Matrix.mul_sum,trace_sum,Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hh (Z : Mat r) : Z.trace.re = Zᴴ.trace.re := by
    simp [trace_conjTranspose]
  rw [hh (B j * _),conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,
    (ha i).eq,(ha j).eq,(hb j).eq,(hc i).eq]
  simp only [Matrix.mul_assoc]

lemma act_square (h : flat A c)
    (hg : ∀ i j, (A i * A j).trace = if i=j then 1 else 0)
    (hz : ∑ i, A i * C i = 0) (j : Fin m) :
    act A (act A C) j = (c:ℂ) • C j - block A C j := by
  have e : act A (act A C) j = ∑ i, avg A (A j * A i) * C i := by
    simp only [act,avg,Matrix.mul_sum,Matrix.sum_mul]
    rw [sum_comm]
    simp only [Matrix.mul_assoc]
  rw [e,block]
  simp_rw [fun i => eq_sub_of_add_eq (channel h (A j * A i))]
  simp only [Matrix.sub_mul,Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,sum_sub_distrib,
    ← smul_sum,sum_add_distrib,hg,ite_smul,one_smul,zero_smul,ite_mul,Matrix.zero_mul,Finset.sum_ite_eq,
    mem_univ,if_true,Matrix.mul_assoc,← Matrix.mul_sum,hz,Matrix.mul_zero,zero_add]

lemma act_cost (ha : ∀ i, (A i).IsHermitian) (hc : ∀ i, (C i).IsHermitian) :
    cost (act A C) = dotR C (act A (act A C)) := by
  have step (B : Fam r m) :
      (∑ i, ((act A C i)ᴴ * B i).trace.re) = dotR C (act A B) := by
    simp only [dotR,act,Matrix.mul_sum,Matrix.sum_mul,Matrix.conjTranspose_sum,
      conjTranspose_mul,fun i => (hc i).eq,fun i => (ha i).eq,trace_sum,Complex.re_sum]
    rw [sum_comm]
    simp only [Matrix.mul_assoc]
  exact step _
  
lemma sq_bound (B C : Fam r m) (hc : ∀ i, (C i).IsHermitian) :
    0 ≤ cost C + 6 * dotR C B + 9 * cost B := by
  simp only [cost,dotR,Finset.mul_sum,← sum_add_distrib]
  refine sum_nonneg fun i _ => ?_
  have h := ep (C i + (3:ℂ) • B i)
  have e : ((B i)ᴴ * C i).trace.re = (C i * B i).trace.re := by
    have h' := trace_conjTranspose (C i * B i)
    rw [conjTranspose_mul,(hc i).eq] at h'
    simp [h']
  simp only [energy,conjTranspose_add,conjTranspose_smul,(hc i).eq,star_ofNat,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_smul,
    smul_eq_mul,Complex.add_re,Complex.mul_re,e] at h ⊢
  norm_num at h
  linarith

end
end FlatResidual

theorem flat_transverse_centered_bound {r m : ℕ} {A C : Fam r m} {c : ℝ}
    (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i * A j).trace = if i=j then 1 else 0)
    (h : flat A c) (hc : ∀ i, (C i).IsHermitian)
    (hz : ∑ i, A i * C i = 0) (hn : C ≠ 0)
    (hpos : 0 ≤ FlatResidual.dotR C (FlatResidual.block A C) +
      (1 / (r:ℝ)) * FlatResidual.cost C)
    (hsmall : c + 1/(r:ℝ) ≤ 1/8) :
    2/(r:ℝ) * FlatResidual.cost C < FlatResidual.form A C c := by
  have hsq := FlatResidual.sq_bound (FlatResidual.act A C) C hc
  have eq : FlatResidual.cost (FlatResidual.act A C) =
      c * FlatResidual.cost C - FlatResidual.dotR C (FlatResidual.block A C) := by
    rw [FlatResidual.act_cost ha hc, FlatResidual.cost_eq hc]
    simp only [FlatResidual.dotR,FlatResidual.act_square h hg hz,Matrix.mul_sub,
      Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,Complex.sub_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      sum_sub_distrib,Finset.mul_sum]
  rw [eq] at hsq
  have hct := FlatResidual.cost_pos hn
  have he := mul_le_mul_of_nonneg_right hsmall hct.le
  unfold FlatResidual.form
  simp only [div_eq_mul_inv] at hpos he ⊢
  linarith only [hsq,hpos,hct,he]
