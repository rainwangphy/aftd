import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricRankOneResidual

/-!
# hypermetric_two_orbit_sign

Topic: combinatorics   Node: 2bc8ec8d00e3

Provenance: helper lemma. OP-4383, arXiv:2612.38194 §4. Step in the two-location reduction of hypermetric_stationary_coordinates.

Let A be hollow symmetric with positive off-diagonals and strictly negative on nonzero zero-sum vectors. Let m,n>0, r≥1, sum p=1 and Ap=1. Suppose (m+1)p+nq=1 and Aᵢₖ(m pₖ+n qₖ(m pᵢ+(n+1)r qᵢ))=1 for i≠k. Then p and q are entrywise nonnegative.
-/

open Finset in
theorem hypermetric_two_orbit_sign {I : Type*} [Fintype I]
    (A : I → I → ℝ) (p q : I → ℝ) (m n r : ℝ)
    (hm : 0 < m) (hn : 0 < n) (hr : 1 ≤ r)
    (ha : ∀ i k, i ≠ k → 0 < A i k) (aa : ∀ i, A i i = 0)
    (asym : ∀ i k, A i k = A k i)
    (neg : ∀ h : I → ℝ, h ≠ 0 → (∑ i, h i) = 0 →
      (∑ i, ∑ k, h i * h k * A i k) < 0)
    (mass : ∑ i, p i = 1)
    (mix : ∀ i, ∑ k, A i k * p k = 1)
    (row : ∀ i, (m+1) * p i + n * q i = 1)
    (recip : ∀ i k, i ≠ k →
      A i k * (m * p k + n * q k * (m * p i + (n+1)*r*q i)) = 1) :
    ∀ i, 0 ≤ p i ∧ 0 ≤ q i := by
  let c := m/(m+1)
  let d := (n+1)*r/n - c
  have hc : 0 < c := by unfold c; positivity
  have hc1 : c < 1 := by
    unfold c
    exact (div_lt_one (by positivity : 0 < m + 1)).mpr (by linarith)
  have hd : 0 < d := by
    apply sub_pos.mpr
    apply hc1.trans
    rw [lt_div_iff₀ hn]
    nlinarith
  have pr (i) : p i = (1-c) * (1-n*q i) := by
    unfold c
    field_simp
    linarith only [row i]
  have value (i) : m * p i = c * (1-n*q i) := by
    rw [pr i]
    unfold c
    field_simp
    ring
  have eq (i k) (ne : i ≠ k) : A i k * (c + d*(n*q i)*(n*q k)) = 1 := by
    rw [← recip i k ne]
    congr 1
    rw [value k,value i]
    unfold d
    field_simp
    ring
  have bound := hypermetric_rank_one_residual A p (fun i => n*q i)
    c d hc hc1 hd ha aa asym neg mass mix pr eq
  exact fun i => ⟨(bound i).1,nonneg_of_mul_nonneg_right (bound i).2 hn⟩
