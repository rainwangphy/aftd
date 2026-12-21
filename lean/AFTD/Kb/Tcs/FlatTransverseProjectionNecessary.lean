import AFTD.Prelude
import AFTD.Kb.Tcs.FlatTransverseSignedSplit
import AFTD.Kb.Tcs.FlatTransverseResponseOfCompression
import AFTD.Kb.Tcs.FlatTransversePair
import AFTD.Kb.Tcs.FlatTransverseEnergy
import AFTD.Kb.Tcs.FlatTransverseJordanEquality
import AFTD.Kb.Tcs.FlatTransverseCenteredBound
import AFTD.Kb.Tcs.FlatTransverseTraceIdentity
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.M

/-!
# flat_transverse_projection_necessary

Topic: quantum   Node: 4d49835f3d06

Provenance: original. Related work: OP-4076. Theorem 2 of arXiv:2610.36076 concerns fixed Pauli selections. The signed obstruction in the knowledge base requires pairwise commutation or anticommutation.

Let A be a flat family of m traceless trace-orthonormal Hermitian r by r matrices with constant c, where r>0, cr>1 and (cr+1)²=r. Write P for trace projection onto A and use the Hilbert–Schmidt norm. For a real a, let the test at a mean that 4(1+2/r)(rc²+3c−1) ‖PX‖² ≤ a∑ᵢ ‖P(AᵢX+XAᵢ)‖² for every traceless Hermitian X. The gap means that for every B satisfying flat_transverse_pair A B c we have 2c∑ᵢ Re Tr(BᵢBᵢ) ≤ 4 flat_transverse_energy A B. Then the gap implies the test at 4−2c+2/r.
-/

open scoped Matrix Kronecker
open Matrix Finset QUniform FlatAction FlatResidual
namespace ProjectionGap
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A B C : Fam r m} {c : ℝ} {X Y : Mat r}

def massJ (A : Fam r m) (X : Mat r) : ℝ :=
  FlatResidual.cost (proj A (jac A X (2/r)))
def penalty (c r : ℝ) := 2*(2/r)*(c*(r+2)-(1+2/r))

lemma split (hr : 0 < (r:ℝ)) (htc : 1 < c*r) (hsq : (c*r+1)^2 = r)
    (hab : flat_transverse_pair A B c) :
    ∃ (X : Mat r) (C : Fam r m), X.IsHermitian ∧ X.trace = 0 ∧
      (∀ i, (C i).IsHermitian) ∧ (∀ i, (C i).trace=0) ∧
      contract A C = 0 ∧ B-C = jac A X (2/r) ∧
      form A B c = form A C c + FlatResidual.cost (proj A C) -
        penalty c r * energy (part A X) := by
  obtain ⟨ha,ht,hg,hf,hb,hb0,ho,hcom⟩ := hab
  have h : flat A c := by intro x; simpa only [QUniform.f,Matrix.mul_one] using hf x
  obtain ⟨hd,he,_,_⟩ := FlatResidual.params hr htc hsq
  have hz : (contract A B).IsHermitian := by
    rw [sum_sub_distrib,sub_eq_zero] at hcom
    exact (contract_star ha hb).trans hcom.symm
  have hz0 : (contract A B).trace = 0 := by simp [contract,trace_sum,ho]
  let g : ℝ := 2/(r:ℝ)
  have gg : g*r = 2 := div_mul_cancel₀ _ hr.ne'
  obtain ⟨X,hx,hx0,hj⟩ := split_exists h ht ha hg _ hz hz0 g hd he
  let C := B - jac A X g
  have hh : B-C = jac A X g := by unfold C; abel
  have hc (i) : (C i).IsHermitian := (hb i).sub (jac_star ha hx g i)
  have hc0 (i) : (C i).trace = 0 := by
    rw [show C i = B i - jac A X g i from rfl,trace_sub,hb0,jac_trace gg,sub_zero]
  have hct : contract A C = 0 := by
    unfold C contract
    simp only [Pi.sub_apply,Matrix.mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr hj.symm
  refine ⟨X,C,hx,hx0,hc,hc0,hct,hh,?_⟩
  have hgap := gap h ht hg ha hx g hb hb0 hc hc0 ho hh hct
  rw [adjust h ht hg ha hx hx0 g hj.symm,← mul_assoc] at hgap
  exact hgap

lemma jac_sym (ht : ∀ i, (A i).trace=0) (X : Mat r) (g : ℝ) (i j : Fin m) :
    (A j * jac A X g i).trace = (A i * jac A X g j).trace := by
  simp only [jac,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,trace_sub,trace_smul,ht,
    smul_zero,sub_zero,FlatJordan.test]
  rw [add_comm]

lemma trial (hr : 0 < (r:ℝ)) (h : flat A c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hx : X.IsHermitian) (hx0 : X.trace=0) :
    let J := jac A X (2/r)
    flat_transverse_pair A (J-proj A J) c := by
  intro J
  let U := proj A J
  have hj : ∀ i, (J i).IsHermitian := jac_star ha hx _
  have hu (i) : (U i).IsHermitian := by
    rw [Matrix.IsHermitian,show U i=part A (J i) by rfl,part_star ha,(hj i).eq]
  have comm : ∑ i, A i * U i = ∑ i, U i * A i := by
    simp only [U,proj,part,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show (A i * J j).trace = (A j * J i).trace from jac_sym ht X _ j i]
  have herm : (contract A J).IsHermitian := by
    rw [show J=jac A X (2/r) from rfl,jac_contract h ht hx0,Matrix.IsHermitian]
    simp [conjTranspose_sub,conjTranspose_smul,hx.eq,part_star ha]
  have e : ∑ i, A i * J i = ∑ i, J i * A i := herm.eq.symm.trans (contract_star ha hj)
  have gg : 2/(r:ℝ)*r=2 := div_mul_cancel₀ _ hr.ne'
  refine ⟨ha,ht,hg,?_,fun i => (hj i).sub (hu i),?_,?_,?_⟩
  · intro x
    simpa only [QUniform.f,Matrix.mul_one] using h x
  · intro i
    simp only [J,proj,Pi.sub_apply,trace_sub,jac_trace gg,part_trace ht,sub_zero]
  · intro i j
    simp only [proj,Pi.sub_apply,Matrix.mul_sub,trace_sub,part_coeff hg,sub_self]
  · change ∑ i, (A i * (J-U) i - (J-U) i * A i) = 0
    simp only [Pi.sub_apply,Matrix.mul_sub,Matrix.sub_mul,sum_sub_distrib,comm,e,sub_self]

lemma weighted (ha : ∀ i, (A i).IsHermitian) (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (a g : ℝ) :
    0 ≤ a^2 * energy (part A (X-Y)) + g^2 * energy (part A Y) -
      a*g*(energy (part A X) - energy (part A Y) - energy (part A (X-Y))) := by
  let D := part A (X-Y)
  let E := part A Y
  have de : part A X = D+E := by rw [show D=part A (X-Y) from rfl,part_sub]; simp [E]
  have hs : Dᴴ = D := by rw [show D=part A (X-Y) from rfl,part_star ha,(hx.sub hy).eq]
  have ht : Eᴴ = E := by rw [show E=part A Y from rfl,part_star ha,hy.eq]
  have e := ep ((a:ℂ) • D - (g:ℂ) • E)
  rw [de]
  change 0 ≤ a^2 * energy D + g^2 * energy E - a*g*(energy (D+E) - energy E - energy D)
  simp only [energy,conjTranspose_sub,conjTranspose_add,conjTranspose_smul,hs,ht,Complex.star_def,
    Complex.conj_ofReal,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,trace_sub,trace_add,trace_smul,smul_eq_mul,Complex.sub_re,
    Complex.add_re,Complex.re_ofReal_mul] at e ⊢
  linarith

lemma numeric {a g d x y z M N : ℝ} (ha : 0 < a) (hg : 0 < g) (hd : 0 < d)
    (hn : N+2*d*z ≤ M) (he : 2*g*d*y ≤ a*N)
    (h : 0 ≤ a^2*z+g^2*y-a*g*(x-y-z)) :
    2*g*d*x ≤ (a+g)*M := by
  apply le_of_mul_le_mul_left _ ha
  linarith only [mul_le_mul_of_nonneg_left hn (mul_nonneg ha.le (add_pos ha hg).le),
    mul_le_mul_of_nonneg_left he (add_pos ha hg).le,mul_nonneg hd.le h]

lemma necessary (hr : 0 < (r:ℝ)) (htc : 1 < c*r) (hsq : (c*r+1)^2=r)
    (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    {a : ℝ} (hpos : 0 < a)
    (upper : ∀ C : Fam r m, (∀ i, (C i).IsHermitian) → (∀ i, (C i).trace=0) →
      contract A C=0 → form A C c ≤ (a-1)*FlatResidual.cost C)
    (good : ∀ B : Fam r m, flat_transverse_pair A B c →
      2*c*(∑ i, (B i*B i).trace.re) ≤ 4*flat_transverse_energy A B)
    (hx : X.IsHermitian) (hx0 : X.trace=0) :
    penalty c r * energy (part A X) ≤ (a+2/r) * massJ A X := by
  let g := 2/(r:ℝ)
  let J := jac A X g
  let U := proj A J
  let B := J-U
  have hab : flat_transverse_pair A B c := trial hr h ha ht hg hx hx0
  obtain ⟨Y,C,hy,hy0,hC,hC0,hz,hj,hgap⟩ := split hr htc hsq hab
  have hb := good B hab
  have gg : g*r=2 := div_mul_cancel₀ _ hr.ne'
  have hn : 0 < g := div_pos (by norm_num) hr
  obtain ⟨h1,h2,_,_⟩ := FlatResidual.params hr htc hsq
  have hu (i) : (U i).IsHermitian := by
    rw [Matrix.IsHermitian,show U i=part A (J i) from rfl,part_star ha,(jac_star ha hx g i).eq]
  have hj' : U-(-C) = jac A (X-Y) g := by
    have hs : jac A (X-Y) g = J - jac A Y g := by
      ext i : 1
      simp only [J,jac,Pi.sub_apply,Matrix.mul_sub,Matrix.sub_mul,trace_sub,mul_sub,sub_smul]
      abel
    rw [hs,← hj]
    unfold B
    abel
  have hz' : contract A (-C)=0 := by simp [contract] at hz ⊢; exact hz
  have he := TransSigned.pyth h ht hg ha hu (C:=-C) (fun i => (hC i).neg) (by simp [hC0])
    (hx.sub hy) (by simp [hx0,hy0]) gg hj' hz'
  have neg : FlatResidual.cost (-C) = FlatResidual.cost C := by simp [FlatResidual.cost,energy]
  rw [neg] at he
  obtain ⟨_,_,_,_,hB,_,ho,_⟩ := hab
  rw [form_energy ha hB hg ho] at hgap
  refine numeric (N:=FlatResidual.cost C) hpos hn h2 ?_ ?_ (weighted ha hx hy a g)
  · change FlatResidual.cost C + _ ≤ FlatResidual.cost U
    rw [he]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) h1.le) (ep _))
  · unfold penalty at hgap
    linarith only [hgap,hb,upper C hC hC0 hz,proj_le ha hg C]


lemma strict_projection (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (ho : ∀ i j, (A i * B j).trace = 0)
    (hx : X.IsHermitian) (hc : ∀ i, (C i).IsHermitian) (hc0 : ∀ i, (C i).trace=0)
    (hz : contract A C=0) (hj : B-C=jac A X (2/r)) (hn : C ≠ 0) :
    FlatResidual.cost (proj A C) < FlatResidual.cost C := by
  apply (proj_le ha hg C).lt_of_ne
  intro e
  have hu : FlatResidual.cost (C-proj A C) = 0 := by
    have hs (i : Fin m) : energy ((C-proj A C) i) = energy (C i) - energy (proj A C i) :=
      projnorm ha hg (C i)
    simp only [FlatResidual.cost,hs,sum_sub_distrib] at e ⊢
    rw [e,sub_self]
  have eq : C=proj A C := sub_eq_zero.mp (by
    by_contra ne
    exact (cost_pos ne).ne' hu)
  have hcB : dotR C B = 0 := by
    conv_lhs => arg 1; rw [eq]
    simp [dotR,proj,part,Matrix.sum_mul,trace_sum,ho]
  have hv := TransSigned.jac_dot ha hc hc0 hx (2/r)
  rw [← hj,dot_sub_r,hcB,← cost_eq hc,hz,Matrix.zero_mul,trace_zero] at hv
  simp at hv
  exact (cost_pos hn).ne' hv

lemma sufficient (hr : 0 < (r:ℝ)) (htc : 1 < c*r) (hsq : (c*r+1)^2=r)
    {a : ℝ} (hpos : 1 < a)
    (lower : ∀ C : Fam r m, (∀ i, (C i).IsHermitian) → (∀ i, (C i).trace=0) →
      contract A C=0 → (a-1)*FlatResidual.cost C ≤ form A C c)
    (hm : ∀ X : Mat r, X.IsHermitian → X.trace=0 →
      penalty c r * energy (part A X) ≤ a * massJ A X)
    (hab : flat_transverse_pair A B c) :
    2*c*(∑ i, (B i * B i).trace.re) ≤ 4 * flat_transverse_energy A B ∧
    (4 * flat_transverse_energy A B = 2*c*(∑ i, (B i * B i).trace.re) ↔
      ∃ X : Mat r, X.IsHermitian ∧ X.trace = 0 ∧ (∀ i, (A i * X).trace = 0) ∧
        (∀ i j, ((A i * A j + A j * A i) * X).trace = 0) ∧
        ∀ i, B i = A i * X + X * A i) := by
  obtain ⟨X,C,hx,hx0,hc,hc0,hz,hj,hgap⟩ := split hr htc hsq hab
  obtain ⟨ha,ht,hg,hf,hb,_,ho,_⟩ := hab
  rw [form_energy ha hb hg ho] at hgap
  have hX := hm X hx hx0
  rw [massJ,mass_residual ho _ hj] at hX
  have hstrict (hn : C ≠ 0) : 2*c*(∑ i, (B i * B i).trace.re) < 4*flat_transverse_energy A B := by
    have s := strict_projection ha hg ho hx hc hc0 hz hj hn
    linarith only [hgap,hX,lower C hc hc0 hz,mul_lt_mul_of_pos_left s (sub_pos.mpr hpos)]
  have hzero (hn : C=0) : part A X = 0 := by
    by_contra ne
    have pos : 0 < penalty c r := mul_pos (mul_pos (by norm_num) (div_pos (by norm_num) hr))
      (FlatResidual.params hr htc hsq).2.1
    rw [hn,show FlatResidual.cost (proj A 0) = 0 by simp [proj,FlatResidual.cost,part,energy],
      mul_zero] at hX
    exact (mul_pos pos (en ne)).not_ge hX
  have hrepr (hn : C = 0) : (∀ i, (A i * X).trace = 0) ∧
      (∀ i j, ((A i * A j + A j * A i) * X).trace = 0) ∧
      ∀ i, B i = A i * X + X * A i := by
    have h0 (i) : (A i * X).trace = 0 := by rw [← part_coeff hg X i,hzero hn]; simp
    rw [hn,sub_zero] at hj
    have hjb (i) : B i = A i * X + X * A i := by rw [hj,jac,h0]; simp
    refine ⟨h0,fun i j => ?_,hjb⟩
    rw [← FlatJordan.test,← hjb,ho]
  have back (Y : Mat r) (hy : Y.IsHermitian) (hy0 : Y.trace = 0)
      (h0 : ∀ i, (A i * Y).trace = 0)
      (htest : ∀ i j, ((A i * A j + A j * A i) * Y).trace = 0)
      (he : ∀ i, B i = A i * Y + Y * A i) :
      4 * flat_transverse_energy A B = 2*c*(∑ i, (B i * B i).trace.re) := by
    rw [funext he]
    exact (flat_transverse_jordan_equality A ha ht hg hf Y hy hy0 h0 htest).2.2
  refine ⟨?_,fun eq => ?_,?_⟩
  · by_cases hn : C = 0
    · obtain ⟨h0,hj',hb'⟩ := hrepr hn
      exact (back X hx hx0 h0 hj' hb').ge
    exact (hstrict hn).le
  · exact ⟨X,hx,hx0,hrepr (by by_contra hn; exact (hstrict hn).ne eq.symm)⟩
  · rintro ⟨Y,hy,hy0,h0,hj',hb'⟩
    exact back Y hy hy0 h0 hj' hb'

open scoped ComplexOrder in
lemma swap_bound (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hb : ∀ i, (B i).IsHermitian) :
    dotR B (act A B) ≤ FlatResidual.cost B := by
  let M := ∑ i, A i ⊗ₖ B i
  let S := FlatResponse.flipM r
  have hm : Mᴴ = M := by
    unfold M
    rw [Matrix.conjTranspose_sum]
    exact sum_congr rfl fun i _ => by rw [conjTranspose_kronecker,(ha i).eq,(hb i).eq]
  have hs : Sᴴ = S := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp [S,FlatResponse.flipM,Prod.mk.injEq,and_comm,eq_comm]
  have ss : S*S=1 := FlatResponse.flip_sq r
  have n : (M*M).trace.re = FlatResidual.cost B := by
    rw [cost_eq hb]
    simp only [M,Matrix.sum_mul,Matrix.mul_sum,← mul_kronecker_mul,trace_sum,trace_kronecker,
      Complex.re_sum,hg,dotR]
    simp [ite_mul,apply_ite Complex.re]
  have e : (S*(M*M)).trace.re = dotR B (act A B) := by
    simp only [S,M,Matrix.sum_mul,Matrix.mul_sum,← mul_kronecker_mul,trace_sum,
      FlatResponse.trace_flip,Complex.re_sum,dotR,act]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [trace_mul_comm (B i),Matrix.mul_assoc (A j * A i)]
  have w := (Matrix.posSemidef_conjTranspose_mul_self (M-S*M)).trace_nonneg.1
  rw [conjTranspose_sub,conjTranspose_mul,hm,hs,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    Matrix.mul_assoc M S (S*M),← Matrix.mul_assoc S S M,
    ss,Matrix.one_mul,Matrix.mul_assoc M S M,trace_sub,trace_sub,trace_sub,
    trace_mul_comm M (S*M),Matrix.mul_assoc S M M,Complex.sub_re,Complex.sub_re,Complex.sub_re,
    n,e,Complex.zero_re] at w
  linarith

end
end ProjectionGap

namespace ProjectionGap
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A B C : Fam r m} {c : ℝ} {X : Mat r}

lemma both {s : ℝ} (hs : 0 < s) (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hc : ∀ i, (C i).IsHermitian) (hz : contract A C=0)
    (hk : (c-s^2)*FlatResidual.cost C ≤ dotR C (block A C)) :
    (2-2*c-2*s-1)*FlatResidual.cost C ≤ form A C c ∧
      form A C c ≤ (2-2*c+2*s-1)*FlatResidual.cost C := by
  have eq : FlatResidual.cost (act A C) = c * FlatResidual.cost C - dotR C (block A C) := by
    rw [act_cost ha hc, cost_eq hc]
    simp only [dotR,act_square h hg hz,Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,
      smul_eq_mul,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,sum_sub_distrib,Finset.mul_sum]
  have sq (t : ℝ) : 0 ≤ t^2 * FlatResidual.cost C + 2*t * dotR C (act A C) +
      FlatResidual.cost (act A C) := by
    let B := act A C
    simp only [FlatResidual.cost,dotR,Finset.mul_sum,← sum_add_distrib]
    refine sum_nonneg fun i _ => ?_
    have a := ep ((t:ℂ) • C i + B i)
    have e : ((B i)ᴴ * C i).trace.re = (C i * B i).trace.re := by
      have h' := trace_conjTranspose (C i * B i)
      rw [conjTranspose_mul,(hc i).eq] at h'
      simp [h']
    simp only [energy,conjTranspose_add,conjTranspose_smul,(hc i).eq,Complex.conj_ofReal,
      Complex.star_def,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,trace_add,
      trace_smul,smul_eq_mul,Complex.add_re,Complex.re_ofReal_mul,e] at a ⊢
    unfold B at a
    linarith
  unfold form
  constructor <;> apply le_of_mul_le_mul_left _ hs <;> linarith only [sq s,sq (-s),hk,eq]

lemma explicit (A : Fam r m) (ht : ∀ i, (A i).trace=0) (X : Mat r) :
    massJ A X = ∑ i, energy (part A (A i*X + X*A i)) := by
  have e : part A (1 : Mat r) = 0 := by simp [part,ht]
  simp only [massJ,FlatResidual.cost,proj,jac,part_sub,part_scale,e,smul_zero,sub_zero]

end ProjectionGap

open ProjectionGap in
theorem flat_transverse_projection_necessary {r m : ℕ} {A : Fam r m} {c : ℝ}
    (hr : 0 < (r:ℝ)) (htc : 1 < c*r) (hsq : (c*r+1)^2=r)
    (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (good : ∀ B : Fam r m, flat_transverse_pair A B c →
      2*c*(∑ i, (B i*B i).trace.re) ≤ 4*flat_transverse_energy A B)
    (X : Mat r) (hx : X.IsHermitian) (hx0 : X.trace=0) :
    4*(1+2/(r:ℝ))*(r*c^2+3*c-1)*energy (part A X) ≤
      (4-2*c+2/r)*(∑ i, energy (part A (A i*X + X*A i))) := by
  have p : 0 < 4-2*c := by
    apply pos_of_mul_pos_left _ hr.le
    nlinarith [sq_nonneg (c*r)]
  have g : penalty c r = 4*(1+2/(r:ℝ))*(r*c^2+3*c-1) := by
    unfold penalty
    rw [(FlatResidual.params hr htc hsq).2.2.2]
    ring
  rw [← g,← explicit A ht X]
  refine necessary hr htc hsq h ha ht hg p ?_ good hx hx0
  intro C hc _ _
  unfold form
  linarith only [swap_bound ha hg hc]
