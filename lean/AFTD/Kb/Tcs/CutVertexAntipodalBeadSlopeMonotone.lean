import AFTD.Prelude

/-!
# cut_vertex_antipodal_bead_slope_monotone

Topic: graphs   Node: aae63cc53993

Provenance: helper lemma. Slope comparison for antipodal-cycle block swaps in the path reduction toward arXiv:2612.00029, Conjecture 1.

For natural j at least two and k at least j, floor((j-1)^2/4) times choose(k,2) is at most floor((k-1)^2/4) times choose(j,2).
-/

private theorem slope_scaled (u v A B : ℕ) (h : u ≤ v) :
    (u*A)*((2*v+1)*B) ≤ (v*B)*((2*u+1)*A) := by
  have base : u*(2*v+1) ≤ v*(2*u+1) := by nlinarith
  have mul := Nat.mul_le_mul_right (A*B) base
  simpa [mul_assoc, mul_left_comm, mul_comm] using mul

private theorem qodd (m : ℕ) : ((2*m+1-1)*(2*m+1-1))/4 = m*m := by
  have eq : (2*m+1-1)*(2*m+1-1) = 4*(m*m) := by
    have h : 2*m+1-1 = 2*m := by omega
    rw [h]
    ring
  rw [eq]
  omega

private theorem xodd (m : ℕ) : ((2*m+1)*(2*m+1-1))/2 = m*(2*m+1) := by
  have eq : (2*m+1)*(2*m+1-1) = 2*(m*(2*m+1)) := by
    have h : 2*m+1-1 = 2*m := by omega
    rw [h]
    ring
  rw [eq]
  omega

private theorem qeven (m : ℕ) : ((2*m+2-1)*(2*m+2-1))/4 = m*(m+1) := by
  have eq : (2*m+2-1)*(2*m+2-1) = 4*(m*(m+1))+1 := by
    have h : 2*m+2-1 = 2*m+1 := by omega
    rw [h]
    ring
  rw [eq]
  omega

private theorem xeven (m : ℕ) : ((2*m+2)*(2*m+2-1))/2 = (m+1)*(2*m+1) := by
  have eq : (2*m+2)*(2*m+2-1) = 2*((m+1)*(2*m+1)) := by
    have h : 2*m+2-1 = 2*m+1 := by omega
    rw [h]
    ring
  rw [eq]
  omega

theorem cut_vertex_antipodal_bead_slope_monotone (j k : ℕ)
    (hj : 2 ≤ j) (hjk : j ≤ k) :
    ((j-1)*(j-1)/4)*(k*(k-1)/2) ≤
      ((k-1)*(k-1)/4)*(j*(j-1)/2) := by
  obtain ⟨u, hu⟩ : ∃ u, j = 2*u+1 ∨ j=2*u+2 := ⟨(j-1)/2, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, k = 2*v+1 ∨ k=2*v+2 := ⟨(k-1)/2, by omega⟩
  have huv : u ≤ v := by rcases hu with a|a <;> rcases hv with b|b <;> omega
  rcases hu with hu|hu <;> rcases hv with hv|hv <;> subst j <;> subst k
  · rw [qodd, xodd, qodd, xodd]
    simpa [Nat.mul_comm] using slope_scaled u v u v huv
  · rw [qodd, xeven, qeven, xodd]
    simpa [Nat.mul_comm] using slope_scaled u v u (v+1) huv
  · rw [qeven, xodd, qodd, xeven]
    simpa [Nat.mul_comm] using slope_scaled u v (u+1) v huv
  · rw [qeven, xeven, qeven, xeven]
    simpa [Nat.mul_comm] using slope_scaled u v (u+1) (v+1) huv
