import AFTD.Prelude
import AFTD.Kb.Tcs.FlatTransverseResponseOfCompression
import AFTD.Kb.Tcs.FlatTransverseCenteredBound
import AFTD.Kb.Tcs.FlatObservableSignedDivisibility
import AFTD.Kb.Tcs.FlatObservableTripleEnergy
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.V

/-!
# flat_transverse_signed_triangle

Topic: quantum   Node: acc734a2b36b

Provenance: helper lemma. Helper for OP-4076 on flat observables. Uses the channel identities of OP-3544 and triple trace energy from OP-4066.

Let r≥2 and let A be a trace-orthonormal family of traceless Hermitian r by r matrices with flat squared signal c>0, each pair commuting or anticommuting. Let P denote the projection onto their complex span for the trace inner product. For every Hermitian family C of the same size, twice the sum over i,j of Re Tr(Cᵢ P(Aᵢ Aⱼ) Cⱼ) is at least −(rc²+3c−1) times the sum of the squared Hilbert–Schmidt norms of Cᵢ.
-/

open scoped Matrix
open Matrix Finset QUniform FlatAction FlatResidual
namespace TransSigned
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A B C : Fam r m} {c : ℝ} {X : Mat r}

def weight (A : Fam r m) (i j k : Fin m) : ℝ :=
  Complex.normSq (A k * (A i * A j)).trace

lemma weight_rot (A : Fam r m) (i j k) :
    weight A i j k = weight A j k i := by
  unfold weight
  rw [trace_mul_cycle',trace_mul_cycle']

lemma rotate (w : Fin m → Fin m → Fin m → ℝ)
    (hw : ∀ i j k, w i j k = w j k i)
    (f : Fin m → Fin m → Fin m → ℝ) :
    ∑ i, ∑ j, ∑ k, w i j k * f i j k = ∑ i, ∑ j, ∑ k, w i j k * f j k i := by
  conv_rhs =>
    arg 2; ext i
    arg 2; ext j
    arg 2; ext k
    rw [hw i j k]
  rw [sum_comm (f := fun i j => ∑ k, w j k i * f j k i)]
  exact sum_congr rfl fun i _ => sum_comm

lemma rel (hr : 2 ≤ r) (hp : 0 < c) (h : flat A c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hb : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i)) (i j : Fin m) :
    part A (A i * A j) = (((r : ℝ) * ∑ k, weight A i j k : ℝ) : ℂ) • (A i * A j) := by
  have sq := FlatSigns.square hr hp h ht hg hb
  have rn : (r:ℂ) ≠ 0 := by exact_mod_cast (show r≠0 by omega)
  let Z := A i * A j
  obtain ⟨v,hv⟩ : ∃ v : ℂ, part A Z = v • Z := by
    by_cases ne : i=j
    · subst j
      refine ⟨0,?_⟩
      simp [Z,sq,part,ht]
    have s (k : Fin m) : A k * Z * A k =
        (FlatSigns.sign A k i * FlatSigns.sign A k j * (r:ℂ)⁻¹) • Z := by
      rw [show Z=A i*A j by rfl,← Matrix.mul_assoc,FlatSigns.law hb k i,Matrix.smul_mul,
        Matrix.mul_assoc (A i),FlatSigns.law hb k j,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_assoc,sq,Matrix.mul_smul,Matrix.mul_one,
        Matrix.mul_smul,smul_smul,smul_smul,mul_assoc]
    have e := channel h Z
    rw [show Z.trace=0 by simp [Z,hg,ne],zero_smul,add_zero,avg] at e
    simp only [s,← sum_smul] at e
    exact ⟨_,by rw [eq_sub_of_add_eq' e,← sub_smul]⟩
  have norm : (Zᴴ * Z).trace = (r:ℂ)⁻¹ := by
    unfold Z
    rw [conjTranspose_mul,(ha j).eq,(ha i).eq,Matrix.mul_assoc,← Matrix.mul_assoc (A i),
      sq,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,trace_smul,hg,if_pos rfl,
      smul_eq_mul,mul_one]
  have e := FlatThird.test_part ha Z
  rw [hv,Matrix.mul_smul,trace_smul,norm,smul_eq_mul] at e
  rw [show A i*A j = Z from rfl,hv]
  congr 1
  unfold Z at e
  simp only [weight,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,← e]
  field_simp

def row (A C : Fam r m) (i j : Fin m) : ℝ :=
  energy (C i) + 2*r*(C i * (A i * A j * C j)).trace.re

lemma triangle (ha : ∀ i, (A i).IsHermitian)
    (sq : ∀ i, A i * A i = (r:ℂ)⁻¹ • (1:Mat r)) (hr : 2 ≤ r)
    (hc : ∀ i, (C i).IsHermitian) (i j k : Fin m) :
    0 ≤ row A C i j + row A C j k + row A C k i := by
  let V (i) := A i*C i
  have step (i j) : (r:ℝ)*((V i)ᴴ*V j).trace.re =
      r*(C i*(A i * A j * C j)).trace.re := by
    simp only [V,conjTranspose_mul,(hc i).eq,(ha i).eq,Matrix.mul_assoc]
  have sym (i j) : ((V i)ᴴ*V j).trace.re = ((V j)ᴴ*V i).trace.re := by
    have e := trace_conjTranspose ((V i)ᴴ*V j)
    rw [conjTranspose_mul,conjTranspose_conjTranspose] at e
    simp [e]
  have diag (i) : (r:ℝ)*((V i)ᴴ*V i).trace.re = energy (C i) := by
    unfold V
    rw [conjTranspose_mul,(ha i).eq,Matrix.mul_assoc,← Matrix.mul_assoc (A i),sq,
      Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,trace_smul,smul_eq_mul]
    simp only [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.re_ofReal_mul,energy]
    rw [← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast (show r≠0 by omega)),one_mul]
  have he := mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (ep (V i + V j + V k))
  simp only [energy,conjTranspose_add,Matrix.add_mul,trace_add,
      Complex.add_re,mul_add,sym j i,sym k j,sym i k,diag,step] at he
  unfold row energy
  linarith only [he]


lemma total (hr : 2 ≤ r) (hp : 0 < c) (h : flat A c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hb : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i)) (C : Fam r m) :
    (∑ i, ∑ j, ∑ k, weight A i j k * row A C i j) =
      ((r:ℝ)*c^2+3*c-1)*FlatResidual.cost C + 2*dotR C (block A C) := by
  simp only [row,mul_add,sum_add_distrib,← Finset.sum_mul,weight,FlatThird.energy h ha ht hg,
    ← Finset.mul_sum,FlatResidual.cost]
  congr 1
  simp only [dotR,block,trace_sum,Complex.re_sum,Finset.mul_sum,
    rel hr hp h ha ht hg hb,Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,
    Complex.re_ofReal_mul,weight]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [← Finset.mul_sum]; ring

end
end TransSigned
open TransSigned

theorem flat_transverse_signed_triangle {r m : ℕ} {A C : Fam r m} {c : ℝ}
    (hr : 2 ≤ r) (hp : 0 < c) (h : flat A c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hb : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i))
    (hc : ∀ i, (C i).IsHermitian) :
    0 ≤ ((r:ℝ)*c^2+3*c-1)*FlatResidual.cost C + 2*dotR C (block A C) := by
  have sq := FlatSigns.square hr hp h ht hg hb
  have nonneg : 0 ≤ ∑ i, ∑ j, ∑ k, weight A i j k *
      (row A C i j + row A C j k + row A C k i) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ =>
      mul_nonneg (Complex.normSq_nonneg _) (triangle ha sq hr hc i j k)
  simp only [mul_add,sum_add_distrib] at nonneg
  have e1 := rotate (weight A) (weight_rot A) (fun i j _ => row A C i j)
  have e2 := rotate (weight A) (weight_rot A) (fun _ j k => row A C j k)
  rw [← TransSigned.total hr hp h ha ht hg hb]
  linarith only [e1,e2,nonneg]
