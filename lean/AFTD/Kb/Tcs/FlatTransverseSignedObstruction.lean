import AFTD.Prelude
import AFTD.Kb.Tcs.FlatTransverseResponseOfCompression
import AFTD.Kb.Tcs.FlatTransverseCenteredBound
import AFTD.Kb.Tcs.FlatObservableSignedDivisibility
import AFTD.Kb.Tcs.FlatObservableTripleEnergy
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.FlatTransversePair
import AFTD.Kb.Tcs.FlatTransverseEnergy
import AFTD.Kb.Tcs.FlatTransverseSignedTriangle
import AFTD.Kb.Tcs.FlatTransverseSignedSplit
import AFTD.Kb.Tcs.FlatTransverseJordanEquality
import AFTD.Kb.Tcs.Weight

/-!
# flat_transverse_signed_obstruction

Topic: quantum   Node: 80dfa5b3e4f2

Provenance: original. Related work: Related work: OP-4076, on arbitrary perturbations of flat observables. Theorem 2 of arXiv:2610.36076 treats constant purity of a selection of Pauli observables. The argument uses the channel, contraction and triple trace identities of OP-3544, OP-4066 and OP-4076.

Let r≥2 and m be natural numbers. Let A be a trace-orthonormal family of m traceless Hermitian complex r by r matrices with flat squared signal c>0, cr>1, (cr+1)²=r and every pair commuting or anticommuting. Suppose that for some j, twice the sum over i commuting with j and all k of |Tr(AₖAᵢAⱼ)|² is at most rc²+3c−1. Then some family B satisfies flat_transverse_pair A B c and 4 flat_transverse_energy A B < 2c∑ᵢ Re Tr(BᵢBᵢ).
-/

open scoped Matrix
open Matrix Finset QUniform FlatAction FlatResidual
namespace TransSigned
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A B C : Fam r m} {c : ℝ} {X : Mat r}

lemma gap_trial (h : flat A c) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i=j then 1 else 0)
    (ha : ∀ i, (A i).IsHermitian)
    (hx : X.IsHermitian) (hx0 : X.trace=0) (g : ℝ)
    (hb : ∀ i, (B i).IsHermitian) (hb0 : ∀ i, (B i).trace = 0)
    (hc : ∀ i, (C i).IsHermitian) (hc0 : ∀ i, (C i).trace = 0)
    (ho : ∀ i j, (A i * B j).trace = 0)
    (hj : B+C = jac A X g) (hd : C = proj A (jac A X g)) (px : part A X = X) :
    form A B c = form A C c + (1+2*g)*FlatResidual.cost C -
      2*g*((c*((r:ℝ)+2)-(1+g))*energy (part A X)) := by
  have e := form_diff (C := -C) ha hb (fun i => (hc i).neg) c (jac A X g)
    (show B - (-C) = jac A X g by simpa using hj)
  rw [jac_sum h ht hg ha hx g hb hb0,
    jac_sum h ht hg ha hx g (B := -C) (fun i => (hc i).neg)
      (fun i => by simp [hc0])] at e
  have e0 : dotR B (fun i => part A (jac A X g i)) = 0 := by
    simp [dotR,part,Matrix.mul_sum,trace_sum,fun i j => (trace_mul_comm (B j) (A i)).trans (ho i j)]
  have e1 : dotR (-C) (fun i => part A (jac A X g i)) = -FlatResidual.cost C := by
    change dotR (-C) (proj A (jac A X g)) = _
    rw [← hd,cost_eq hc]
    simp [dotR]
  have e2 : form A (-C) c = form A C c := by
    simp [form,FlatResidual.cost,energy,dotR,act]
  have e3 : contract A (-C) = -contract A C := by simp [contract]
  have e4 : contract A B = contract A (jac A X g) - contract A C := by
    rw [← hj];simp [contract,Matrix.mul_add,sum_add_distrib]
  have e5 := adjust h ht hg ha hx hx0 g (B := jac A X g) rfl
  have e6 := jac_dot ha hc hc0 hx g
  have e7 : dotR C (jac A X g) = FlatResidual.cost C := by
    rw [hd,dot_comm,proj_cost ha (jac_star ha hx g) hg]
  rw [e7,← px] at e6
  rw [e0,e1,e2,e3,e4,Matrix.sub_mul,Matrix.neg_mul,trace_sub,trace_neg,Complex.sub_re,
    Complex.neg_re,e5] at e
  linear_combination e - 2*g*e6

lemma sign_cross (hs : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i))
    (hc : ∀ i, (C i).IsHermitian) (ha : ∀ i, (A i).IsHermitian)
    (hx : X.IsHermitian) (hn : (X*X).trace = 1)
    (d : Fin m → ℝ) (hd : ∀ i, 0 ≤ d i)
    (he : ∀ i, A i * C i = (d i : ℂ) • X) :
    dotR C (act A C) ≤ (∑ i, d i)^2 := by
  have ec (i) : C i * A i = (d i : ℂ) • X := by
    have e := congrArg Matrix.conjTranspose (he i)
    simpa only [conjTranspose_mul,(ha i).eq,(hc i).eq,conjTranspose_smul,Complex.star_def,
      Complex.conj_ofReal,hx.eq] using e
  have step (i j) : (C i * (A i * A j * C j)).trace.re = d i*d j := by
    rw [Matrix.mul_assoc (A i),← Matrix.mul_assoc,ec,he,Matrix.smul_mul,Matrix.mul_smul,
      trace_smul,trace_smul,hn]
    simp
  simp only [dotR,act,trace_sum,Complex.re_sum,pow_two,
    Finset.sum_mul,Finset.mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [mul_comm (d j)]
  rcases hs j i with eq|eq
  · rw [eq,step]
  · rw [eq,Matrix.neg_mul,Matrix.mul_neg,trace_neg,Complex.neg_re,step]
    exact neg_le_self (mul_nonneg (hd i) (hd j))


open scoped Classical
def share (A : Fam r m) (j i : Fin m) : ℝ :=
  if A i * A j = A j * A i then 2 * ∑ k, weight A i j k else 0

lemma probe_row (hr : 2 ≤ r) (hp : 0 < c) (h : flat A c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hs : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i)) (j i : Fin m)
    (g : ℝ) :
    A i * proj A (jac A (A j) g) i = (share A j i : ℂ) • A j := by
  have h1 : part A (1 : Mat r) = 0 := by simp [part,ht]
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast (show r≠0 by omega)
  rw [proj,jac,part_sub,part_scale,h1,smul_zero,sub_zero,share]
  split_ifs with eq
  · rw [← eq,part_add,rel hr hp h ha ht hg hs,Matrix.mul_add,Matrix.mul_smul,
      ← Matrix.mul_assoc,FlatSigns.square hr hp h ht hg hs,Matrix.smul_mul,Matrix.one_mul,
      smul_smul]
    push_cast
    rw [mul_right_comm,mul_inv_cancel₀ hn,one_mul,two_mul,add_smul]
  · rw [(hs i j).resolve_left eq,neg_add_cancel,part_zero,Matrix.mul_zero,Complex.ofReal_zero,
      zero_smul]

lemma trial_numeric {c g p D x : ℝ} (hg : 0 < g) (hp : 0 < p)
    (hx : 0 ≤ x) (hle : x ≤ p) (hlt : p < 2*c)
    (hscl : 2*g*D = 4*(1+g)*p) :
    (1-2*c)*(2*x) + 2*x^2 + (1+2*g)*(2*x) - 2*g*D < 0 := by
  have e := mul_nonneg (sub_nonneg.mpr hle) hx
  have h2 := mul_nonneg (sub_nonneg.mpr hle) hg.le
  by_cases eq : x = 0
  · subst x
    nlinarith [mul_pos hg hp]
  have px := lt_of_le_of_ne hx (Ne.symm eq)
  linarith only [hscl,h2,hle,e,mul_pos (sub_pos.mpr hlt) px]

end
end TransSigned
open TransSigned

theorem flat_transverse_signed_obstruction {r m : ℕ} {A : Fam r m} {c : ℝ}
    (hr : 2 ≤ r) (hp : 0 < c) (htc : 1 < c*r) (hsq : (c*r+1)^2 = r)
    (h : flat A c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hs : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i))
    (j : Fin m) (hbad : ∑ i, share A j i ≤ r*c^2+3*c-1) :
    ∃ B : Fam r m, flat_transverse_pair A B c ∧
      4 * flat_transverse_energy A B < 2*c*(∑ i, (B i * B i).trace.re) := by
  classical
  let g := 2/(r:ℝ)
  let J := jac A (A j) g
  let C := proj A J
  let B := J - C
  let x := ∑ i, share A j i
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have gg : g*r = 2 := div_mul_cancel₀ _ hr'.ne'
  have he : ∀ i, A i * C i = (share A j i : ℂ) • A j := fun i =>
    probe_row hr hp h ha ht hg hs j i g
  have hj := jac_star ha (ha j) g
  have hc (i) : (C i).IsHermitian := by
    change (part A (J i))ᴴ = part A (J i)
    rw [part_star ha,(hj i).eq]
  have hc0 (i) : (C i).trace = 0 := part_trace ht _
  have hb (i) : (B i).IsHermitian := (hj i).sub (hc i)
  have hb0 (i) : (B i).trace = 0 := by
    rw [show B i = J i - C i from rfl,trace_sub,jac_trace gg,hc0,sub_zero]
  have ho (i k) : (A i * B k).trace = 0 := by
    simp only [B,C,proj,Pi.sub_apply,Matrix.mul_sub,trace_sub,part_coeff hg,sub_self]
  have pA : part A (A j) = A j := by simp [part,hg,ite_smul]
  have hct : contract A C = (x:ℂ) • A j := by
    simp only [contract,he,x,Complex.ofReal_sum,← sum_smul]
  have ct : (contract A B).IsHermitian := by
    have hh : contract A B = contract A J - contract A C := by simp [contract,B,Matrix.mul_sub,sum_sub_distrib]
    rw [hh,hct,show J = jac A (A j) g from rfl,jac_contract h ht (ht j),pA]
    change _ᴴ = _
    simp [conjTranspose_sub,conjTranspose_smul,(ha j).eq]
  have hd (i) : 0 ≤ share A j i := by
    unfold share TransSigned.weight
    split_ifs
    · exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    · exact le_rfl
  have ht1 : (A j*A j).trace = 1 := by simp [hg]
  have pc : FlatResidual.cost C = 2*x := by
    have e := jac_dot ha hc hc0 (ha j) g
    rw [hct,Matrix.smul_mul,trace_smul,ht1,smul_eq_mul,mul_one,Complex.ofReal_re] at e
    rw [← proj_cost ha hj hg,dot_comm]
    exact e
  have ht2 : energy (part A (A j)) = 1 := by rw [pA,energy,(ha j).eq,ht1,Complex.one_re]
  have bb : B+C = jac A (A j) g := sub_add_cancel J C
  have hg1 := gap_trial h ht hg ha (ha j) (ht j) g hb hb0 hc hc0 ho bb rfl pA
  have hu := sign_cross hs hc ha (ha j) ht1 _ hd he
  change dotR C (act A C) ≤ x^2 at hu
  obtain ⟨_,_,pos,scl⟩ := FlatResidual.params hr' htc hsq
  have ht3 : (r:ℝ)*c^2+3*c-1 = c*(c*r+1)+2*c-1 := by ring
  have lt : c*(c*r+1)+2*c-1 < 2*c := by
    apply lt_of_mul_lt_mul_right _ hr'.le
    nlinarith only [hsq,htc]
  rw [ht3] at hbad
  have num := trial_numeric (show 0 < g by unfold g; positivity) pos
    (show 0 ≤ x from sum_nonneg fun i _ => hd i) hbad lt scl
  refine ⟨B,⟨ha,ht,hg,?_,hb,hb0,ho,?_⟩,?_⟩
  · intro z; simpa only [QUniform.f,Matrix.mul_one] using h z
  · rw [sum_sub_distrib,sub_eq_zero]
    exact ct.eq.symm.trans (contract_star ha hb)
  · rw [form_energy ha hb hg ho,ht2,mul_one,form,pc] at hg1
    linarith only [num,hg1,hu]
