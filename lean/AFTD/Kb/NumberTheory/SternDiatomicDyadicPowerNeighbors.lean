import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicPowerSuccessorAllShifts
import AFTD.Kb.NumberTheory.SternDiatomicEvenNeighbors

/-!
# stern_diatomic_dyadic_power_neighbors

Topic: elementary_number_theory   Node: 6c504396bab3

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Intermediate reduction for the dyadic shift criterion.

For natural numbers a,k with k positive, the diatomic sequence has nonzero rational Hankel determinant at each order from 2^k to 2^k+2 inclusive at shift 2^(a+1).
-/

theorem stern_diatomic_dyadic_power_neighbors (a k n : ℕ) (hk : 1 ≤ k)
    (hl : 2^k ≤ n) (hu : n ≤ 2^k+2) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2^(a+1)) n).det ≠ 0 := by
  have h_mid : (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2^(a+1)) (2^k+1)).det ≠ 0 :=
    stern_diatomic_power_successor_all_shifts (a+1) k
  have hk' : 2^k = 2 * 2^(k-1) := by
    nth_rw 1 [show k = (k - 1) + 1 by omega]
    rw [pow_succ' 2 (k-1)]
  have ha' : 2^(a+1) = 2 * 2^a := by rw [pow_succ' 2 a]
  rcases show n = 2^k ∨ n = 2^k + 1 ∨ n = 2^k + 2 by omega with rfl | rfl | rfl
  · intro hz
    have hz' : (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2 * 2^a) (2 * 2^(k-1))).det = 0 := by
      rwa [← ha', ← hk']
    have hnb := stern_diatomic_even_neighbors (2^a) (2^(k-1)) hz'
    have hplus := hnb.2
    rw [ha'] at h_mid
    have h_eq : 2 * 2^(k-1) + 1 = 2^k + 1 := by omega
    rw [h_eq] at hplus
    exact h_mid hplus
  · exact h_mid
  · intro hz
    have hz' : (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2 * 2^a) (2 * (2^(k-1) + 1))).det = 0 := by
      have : 2^k + 2 = 2 * (2^(k-1) + 1) := by omega
      rwa [← ha', ← this]
    have hnb := stern_diatomic_even_neighbors (2^a) (2^(k-1) + 1) hz'
    have hminus := hnb.1
    rw [ha'] at h_mid
    have h_eq : 2 * (2^(k-1) + 1) - 1 = 2^k + 1 := by omega
    rw [h_eq] at hminus
    exact h_mid hminus
