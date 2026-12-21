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

/-!
# flat_transverse_signed_sharp_of_symmetric

Topic: quantum   Node: 2a6c5600732b

Provenance: original. Related work: Related work: OP-4076, on arbitrary perturbations of flat observables. Theorem 2 of arXiv:2610.36076 treats constant purity of a selection of Pauli observables. The argument uses the channel, contraction and triple trace identities of OP-3544, OP-4066 and OP-4076.

For natural r≥2 and m suppose A and B are complex r by r matrix families indexed by Fin m satisfying flat_transverse_pair A B c, with cr≥8 and (cr+1)²=r. Suppose each pair of probes Aᵢ,Aⱼ commutes or anticommutes and the projections of AᵢAⱼ and AⱼAᵢ onto the complex span of A coincide for every pair. Then 2c∑ᵢ Re Tr(BᵢBᵢ) ≤ 4 flat_transverse_energy A B, with equality if and only if Bᵢ=AᵢX+XAᵢ for all i for a single traceless Hermitian X satisfying Tr(AᵢX)=0 and Tr((AᵢAⱼ+AⱼAᵢ)X)=0 for all i,j.
-/

open scoped Matrix
open Matrix Finset QUniform FlatAction FlatResidual
namespace TransSigned
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A B C : Fam r m} {c : ℝ} {X : Mat r}

lemma fine {r c : ℝ} (hr : 0 < r) (hn : 8 ≤ c*r) (hsq : (c*r+1)^2 = r) :
    2/r < slope c r := by
  apply (div_lt_iff₀ hr).mpr
  have p : 0 ≤ (c*r-8)*(12*(c*r-8)+101) := by
    apply mul_nonneg <;> linarith
  unfold slope
  nlinarith only [hsq,p]
end
end TransSigned
open TransSigned

theorem flat_transverse_signed_sharp_of_symmetric {r m : ℕ} {A B : Fam r m} {c : ℝ}
    (hr : 2 ≤ r) (hsize : 8 ≤ c*r) (hsq : (c*r+1)^2 = r)
    (hab : flat_transverse_pair A B c)
    (hsign : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i))
    (hs : ∀ i j, part A (A i * A j) = part A (A j * A i)) :
    2*c*(∑ i, (B i * B i).trace.re) ≤ 4 * flat_transverse_energy A B ∧
    (4 * flat_transverse_energy A B = 2*c*(∑ i, (B i * B i).trace.re) ↔
      ∃ X : Mat r, X.IsHermitian ∧ X.trace = 0 ∧ (∀ i, (A i * X).trace = 0) ∧
        (∀ i j, ((A i * A j + A j * A i) * X).trace = 0) ∧
        ∀ i, B i = A i * X + X * A i) := by
  have hhr : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have htc : 1 < c*r := by linarith
  have hp0 : 0 < c := pos_of_mul_pos_left (by linarith : 0 < c*r) hhr.le
  obtain ⟨X,C,hx,hx0,hc,_,hh,_,hgap,hres⟩ :=
    flat_transverse_signed_split hr hp0 htc hsq hab hsign
  obtain ⟨ha,ht,hg,hf,hb,hb0,ho,_⟩ := hab
  have h : flat A c := by intro x; simpa only [QUniform.f,Matrix.mul_one] using hf x
  obtain ⟨_,_,hp,hscl⟩ := FlatResidual.params hhr htc hsq
  let g : ℝ := 2/(r:ℝ)
  have hmass := mass h ht hg ha hs hx0 g
  rw [mass_residual ho _ hh] at hmass
  have hnum := numeric (show 0 ≤ 2/(r:ℝ) by positivity) hscl hmass (proj_le ha hg C)
  rw [form_energy ha hb hg ho] at hgap
  have hstrict (hn : C ≠ 0) : 2*c*(∑ i, (B i * B i).trace.re) < 4 * flat_transverse_energy A B := by
    have hbound := (mul_lt_mul_of_pos_right (fine hhr hsize hsq) (cost_pos hn)).trans_le hres
    linarith only [hgap,hbound,hnum]
  have hrepr (hn : C = 0) : (∀ i, (A i * X).trace = 0) ∧
      (∀ i j, ((A i * A j + A j * A i) * X).trace = 0) ∧
      ∀ i, B i = A i * X + X * A i := by
    have hzero : cost (proj A C) = 0 := by simp [hn,FlatResidual.cost,proj,part_zero,energy]
    have e : part A X = 0 := by
      by_contra ne
      exact (mul_pos (mul_pos (show (0:ℝ)<4 by norm_num) hp) (en ne)).not_ge
        (hmass.trans_eq hzero)
    have h0 (i) : (A i * X).trace = 0 := by rw [← part_coeff hg X i,e]; simp
    rw [hn,sub_zero] at hh
    have hjb (i) : B i = A i * X + X * A i := by rw [hh,jac,h0]; simp
    refine ⟨h0,fun i j => ?_,hjb⟩
    rw [← FlatJordan.test,← hjb,ho]
  have back (X : Mat r) (hx : X.IsHermitian) (hx0 : X.trace = 0)
      (h0 : ∀ i, (A i * X).trace = 0)
      (hj : ∀ i j, ((A i * A j + A j * A i) * X).trace = 0)
      (he : ∀ i, B i = A i * X + X * A i) :
      4 * flat_transverse_energy A B = 2*c*(∑ i, (B i * B i).trace.re) := by
    rw [funext he]
    exact (flat_transverse_jordan_equality A ha ht hg hf X hx hx0 h0 hj).2.2
  refine ⟨?_,fun eq => ?_,?_⟩
  · by_cases hn : C = 0
    · obtain ⟨h0,hj,hb'⟩ := hrepr hn
      exact (back X hx hx0 h0 hj hb').ge
    exact (hstrict hn).le
  · exact ⟨X,hx,hx0,hrepr (by by_contra hn; exact (hstrict hn).ne eq.symm)⟩
  · rintro ⟨Y,hy,hy0,h0,hj,hb'⟩
    exact back Y hy hy0 h0 hj hb'
