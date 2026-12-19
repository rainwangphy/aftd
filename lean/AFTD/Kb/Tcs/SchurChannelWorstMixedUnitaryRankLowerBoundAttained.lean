import AFTD.Prelude
import AFTD.Kb.Tcs.SchurToroidalFiniteFrames
import AFTD.Kb.Tcs.SchurToroidalFrameRealization
import AFTD.Kb.Tcs.IsToroidal
import AFTD.Kb.Tcs.ToroidalRank

/-!
# schur_channel_worst_mixed_unitary_rank_lower_bound_attained

Topic: quantum   Node: db07016acd7d

Provenance: helper lemma. step towards schur_channel_worst_mixed_unitary_rank_exact_square

For every integer r ≥ 2, there exists a toroidal complex correlation matrix of ordinary rank r of order 2r - 1 whose toroidal rank is exactly (r - 1)^2 + 1.
-/

open SC2303
open scoped BigOperators ComplexOrder in

open scoped BigOperators ComplexOrder in
/-- For every integer r ≥ 2, there exists a toroidal complex correlation matrix of ordinary rank r of order 2r - 1 whose toroidal rank is exactly (r - 1)^2 + 1. -/
theorem schur_channel_worst_mixed_unitary_rank_lower_bound_attained (r : ℕ) (hr : 2 ≤ r) :
    ∃ (C : Matrix (Fin (2 * r - 1)) (Fin (2 * r - 1)) ℂ),
      (C.PosSemidef ∧ (∀ i, C i i = 1)) ∧
      (∃ (N : ℕ) (p : Fin N → ℝ) (u : Fin N → Fin (2 * r - 1) → ℂ),
        (∀ j, 0 < p j) ∧ (∑ j, p j = 1) ∧ (∀ j k, ‖u j k‖ = 1) ∧
        C = ∑ j, (p j : ℂ) • Matrix.vecMulVec (u j) (star (u j))) ∧
      C.rank = r ∧
      sInf {N : ℕ | ∃ (p : Fin N → ℝ) (u : Fin N → Fin (2 * r - 1) → ℂ),
        (∀ j, 0 < p j) ∧ (∑ j, p j = 1) ∧ (∀ j k, ‖u j k‖ = 1) ∧
        C = ∑ j, (p j : ℂ) • Matrix.vecMulVec (u j) (star (u j))} = (r - 1) ^ 2 + 1 := by
  obtain ⟨I,K,J,fi,fk,fj,hi,hk,hj,F,hF⟩ := schur_toroidal_finite_frames r (by omega)
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite K
  letI := Fintype.ofFinite J
  simp only [Nat.card_eq_fintype_card] at hi hk hj
  let e : Fin (2*r-1) ≃ I ⊕ K := (Fintype.equivFinOfCardEq (show Fintype.card (I ⊕ K) = 2*r-1 by
      rw [Fintype.card_sum]; omega)).symm
  obtain ⟨C,ps,t,rank,cost⟩ := schur_toroidal_frame_realization F hF (2*r-1) _ (by omega) hj e
  exact ⟨C,ps,t,rank.trans hi,cost⟩
