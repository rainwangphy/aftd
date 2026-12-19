import AFTD.Prelude
import AFTD.Kb.Tcs.MediationNumber
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.MediationNumberIffClosedCover
import AFTD.Kb.Tcs.C

/-!
# mediation_number_quadratic_line_ge

Topic: combinatorics   Node: f3ee0d9ad416

Provenance: helper lemma. arXiv:2612.28217 Infinitely many drops in the mediation number, Proposition 2.4

For every integer q ≥ 2, letting n = q(q + 1), the mediation number satisfies μ(n) ≥ q.
-/

open Finset

lemma mediation_number_quadratic_line_ge_lower_bound_card {n k : ℕ} (hn : 1 ≤ n)
    (h : mediation_number n ≤ k) : n - 1 ≤ k * (k + 1) := by
  obtain ⟨B, _, hb, hc⟩ := (mediation_number_iff_closed_cover n k).mp h
  have h_sub : ((univ : Finset (Fin n)).offDiag) ⊆ univ.biUnion (fun w => (B w).offDiag) := by
    intro p hp
    rw [mem_offDiag] at hp
    obtain ⟨w, hw1, hw2⟩ := hc p.1 p.2
    rw [mem_biUnion]
    refine ⟨w, mem_univ w, ?_⟩
    rw [mem_offDiag]
    exact ⟨hw1, hw2, hp.2.2⟩
  have h_each : ∀ w : Fin n, ((B w).offDiag).card ≤ k * (k + 1) := by
    intro w
    rw [offDiag_card]
    generalize hc_w : (B w).card = c
    have hcard : c ≤ k + 1 := by rw [← hc_w]; exact hb w
    rcases c with _ | c
    · simp
    · have h1 : c ≤ k := by omega
      calc (c + 1) * (c + 1) - (c + 1)
        _ = (c + 1) * ((c + 1) - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
        _ = (c + 1) * c := by rw [Nat.add_sub_cancel_right]
        _ = c * (c + 1) := mul_comm _ _
        _ ≤ k * (k + 1) := Nat.mul_le_mul h1 hcard
  have h_sum : ∑ w : Fin n, ((B w).offDiag).card ≤ ∑ w : Fin n, k * (k + 1) :=
    sum_le_sum (fun w _ => h_each w)
  rw [sum_const, card_fin, smul_eq_mul] at h_sum
  have h_offDiag_card : ((univ : Finset (Fin n)).offDiag).card = n * (n - 1) := by
    rw [offDiag_card, card_fin, Nat.mul_sub_left_distrib, mul_one]
  have h_bound : ((univ : Finset (Fin n)).offDiag).card ≤ ∑ w : Fin n, ((B w).offDiag).card :=
    (card_le_card h_sub).trans card_biUnion_le
  rw [h_offDiag_card] at h_bound
  have h_mul : n * (n - 1) ≤ n * (k * (k + 1)) := h_bound.trans h_sum
  exact Nat.le_of_mul_le_mul_left h_mul hn

/-- Lower bound on the mediation number on the quadratic line n = q(q + 1). -/
theorem mediation_number_quadratic_line_ge (q : ℕ) (hq : 2 ≤ q) :
    q ≤ mediation_number (q * (q + 1)) := by
  by_contra! hlt
  have hle : mediation_number (q * (q + 1)) ≤ q - 1 := Nat.le_pred_of_lt hlt
  have hn : 1 ≤ q * (q + 1) := by nlinarith
  have hbound := mediation_number_quadratic_line_ge_lower_bound_card hn hle
  have heq : (q - 1) + 1 = q := Nat.sub_add_cancel (by omega)
  rw [heq] at hbound
  have h1 : (q - 1) * q = q * q - q := by
    rw [mul_comm, Nat.mul_sub_left_distrib, mul_one]
  have h2 : q * (q + 1) = q * q + q := by
    rw [Nat.mul_add, mul_one]
  rw [h1, h2] at hbound
  omega
