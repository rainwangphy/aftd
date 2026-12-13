import AFTD.Prelude

/-!
# two_direct_boundary_large_system_has_nonendpoint_degree_at_most_seven

Topic: graphs   Node: 4e6437d7dd10

Provenance: helper lemma.

At the two-edge boundary, if there are at least eleven noncubic centers, at most four direct-edge endpoints, and every center has degree at least four, some nonendpoint center has degree at most seven.
-/

theorem two_direct_boundary_large_system_has_nonendpoint_degree_at_most_seven {H : Type} [DecidableEq H] (C E : Finset H) (D : H → ℕ) (t : ℕ) (ec : E ⊆ C) (few : E.card ≤ 4) (mindeg : ∀ v ∈ C, 4 ≤ D v) (degree_sum : (∑ v ∈ C, D v) = 3 * t + 4) (boundary : 2 * t + 6 ≤ 5 * (C.card - 1) + 1) (many : 11 ≤ C.card) : ∃ v ∈ C, v ∉ E ∧ D v ≤ 7 := by
  by_contra h
  push Not at h
  have hSsum : 8 * (C \ E).card ≤ ∑ v ∈ C \ E, D v := by
    rw [show 8 * (C \ E).card = ∑ v ∈ C \ E, (8 : ℕ) by
      simp [Finset.sum_const, Nat.mul_comm]]
    apply Finset.sum_le_sum
    intro v hv
    have hvC : v ∈ C := (Finset.mem_sdiff.mp hv).1
    have hvE : v ∉ E := (Finset.mem_sdiff.mp hv).2
    exact Nat.succ_le_of_lt (h v hvC hvE)
  have hEsum : 4 * E.card ≤ ∑ v ∈ E, D v := by
    rw [show 4 * E.card = ∑ v ∈ E, (4 : ℕ) by
      simp [Finset.sum_const, Nat.mul_comm]]
    apply Finset.sum_le_sum
    intro v hv
    exact mindeg v (ec hv)
  have hsum_ge : 8 * (C \ E).card + 4 * E.card ≤ ∑ v ∈ C, D v := by
    rw [← Finset.sum_sdiff (s₁ := E) (s₂ := C) ec]
    exact add_le_add hSsum hEsum
  have hdeg : 8 * (C \ E).card + 4 * E.card ≤ 3 * t + 4 := by
    simpa [degree_sum] using hsum_ge
  have hcard : (C \ E).card + E.card = C.card := by
    exact Finset.card_sdiff_add_card_eq_card ec
  omega
