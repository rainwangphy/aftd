import AFTD.Prelude
import AFTD.Kb.Tcs.FlatTransverseSignedObstruction
import AFTD.Kb.Tcs.FlatTransverseSignedTriangle
import AFTD.Kb.Tcs.FlatTransverseSignedSplit
import AFTD.Kb.Tcs.FlatTransverseResponseOfCompression
import AFTD.Kb.Tcs.FlatTransversePair
import AFTD.Kb.Tcs.FlatTransverseCenteredBound
import AFTD.Kb.Tcs.FlatTransverseJordanEquality
import AFTD.Kb.Tcs.FlatTransverseEnergy
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.FlatObservableTripleEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.FlatTransverseSignedShareResidual

/-!
# flat_transverse_signed_commuting_margin

Topic: quantum   Node: 2e08ee404d1b

Provenance: original. Related work: OP-4076. Theorem 2 of arXiv:2610.36076 concerns fixed Pauli supports. The signed projection symmetry criterion and the commuting obstruction in the knowledgebase leave a gap between full weight and half the weight.

Let r and m be natural numbers with r ≥ 2. Let A and B be families of m complex r by r matrices and let c be real. Suppose 63 ≤ cr, (cr+1)² = r and flat_transverse_pair A B c. Assume every probe pair commutes or anticommutes. For every j assume (cr+5)/r ≤ ∑ᵢ TransSigned.share A j i, where the summand is twice the sum over k of |Tr(Aₖ Aᵢ Aⱼ)|² if Aᵢ and Aⱼ commute and zero otherwise. Then 2c∑ᵢ Re Tr(Bᵢ Bᵢ) ≤ 4 flat_transverse_energy A B. Equality holds if and only if there is a Hermitian traceless complex r by r matrix X satisfying Tr(AᵢX)=0 for all i and Tr((Aᵢ Aⱼ + Aⱼ Aᵢ)X)=0 for all i,j and Bᵢ=AᵢX+XAᵢ for every i.
-/

open scoped Matrix
open Matrix Finset QUniform FlatAction FlatResidual TransSigned

theorem flat_transverse_signed_commuting_margin {r m : ℕ} {A B : Fam r m} {c : ℝ}
    (hr : 2 ≤ r) (hbig : 63 ≤ c*r) (hsq : (c*r+1)^2 = r)
    (hab : flat_transverse_pair A B c)
    (hs : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i))
    (hshare : ∀ j, (c*r+5)/r ≤ ∑ i, TransSigned.share A j i) :
    2*c*(∑ i, (B i * B i).trace.re) ≤ 4 * flat_transverse_energy A B ∧
    (4 * flat_transverse_energy A B = 2*c*(∑ i, (B i * B i).trace.re) ↔
      ∃ X : Mat r, X.IsHermitian ∧ X.trace = 0 ∧ (∀ i, (A i * X).trace = 0) ∧
        (∀ i j, ((A i * A j + A j * A i) * X).trace = 0) ∧
        ∀ i, B i = A i * X + X * A i) := by
  have rr : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hp := pos_of_mul_pos_left (show 0 < c*r by linarith) rr.le
  have htc : 1 < c*r := by linarith
  obtain ⟨X,C,hx,hx0,hc,hz,hj,_,gap,_⟩ := flat_transverse_signed_split hr hp htc hsq hab hs
  obtain ⟨hpos,hzero⟩ := flat_transverse_signed_share_residual hr hbig hsq hab hs hshare hx hc hz hj
  obtain ⟨ha,ht,hg,hf,hb,hb0,ho,_⟩ := hab
  rw [form_energy ha hb hg ho] at gap
  have scale := (FlatResidual.params rr htc hsq).2.2.2
  have hstrict (hn : C ≠ 0) : 2*c*(∑ i, (B i * B i).trace.re) < 4 * flat_transverse_energy A B := by
    have scal := congrArg (· * energy (part A X)) scale
    linarith only [scal,gap,hpos hn]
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
