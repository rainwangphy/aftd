import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cut_vertex_antipodal_block_half_avoidance

Topic: graphs   Node: 5e429993b6ca

Provenance: helper lemma. Arithmetic count comparison for an antipodal two-terminal block in arXiv:2612.00029, Lemma 8.

For every natural k at least two, twice 1+floor((k-1)^2/4) is at most 1+k(k-1)/2.
-/

private theorem halfavoid_qodd (m : ℕ) : ((2*m+1-1)*(2*m+1-1))/4 = m*m := by
  have eq : (2*m+1-1)*(2*m+1-1) = 4*(m*m) := by
    have h : 2*m+1-1 = 2*m := by omega
    rw [h]
    ring
  rw [eq]
  omega

private theorem halfavoid_xodd (m : ℕ) : ((2*m+1)*(2*m+1-1))/2 = m*(2*m+1) := by
  have eq : (2*m+1)*(2*m+1-1) = 2*(m*(2*m+1)) := by
    have h : 2*m+1-1 = 2*m := by omega
    rw [h]
    ring
  rw [eq]
  omega

private theorem halfavoid_qeven (m : ℕ) : ((2*m+2-1)*(2*m+2-1))/4 = m*(m+1) := by
  have eq : (2*m+2-1)*(2*m+2-1) = 4*(m*(m+1))+1 := by
    have h : 2*m+2-1 = 2*m+1 := by omega
    rw [h]
    ring
  rw [eq]
  omega

private theorem halfavoid_xeven (m : ℕ) : ((2*m+2)*(2*m+2-1))/2 = (m+1)*(2*m+1) := by
  have eq : (2*m+2)*(2*m+2-1) = 2*((m+1)*(2*m+1)) := by
    have h : 2*m+2-1 = 2*m+1 := by omega
    rw [h]
    ring
  rw [eq]
  omega

theorem cut_vertex_antipodal_block_half_avoidance (k : ℕ) (hk : 2 ≤ k) :
    2 * (1 + (k-1)*(k-1)/4) ≤ 1 + k*(k-1)/2 := by
  obtain ⟨m, hm⟩ : ∃ m, k = 2*m+1 ∨ k=2*m+2 := ⟨(k-1)/2, by omega⟩
  rcases hm with hm|hm <;> subst k
  · rw [halfavoid_qodd, halfavoid_xodd]
    have : 1 ≤ m := by omega
    nlinarith
  · rw [halfavoid_qeven, halfavoid_xeven]
    nlinarith
