import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.Lottery

/-!
# half_bundle_lottery_mono

Topic: fair_division   Node: 7a6c572542ab

Provenance: helper lemma. Step for OP-4146 on the sharp conditional half-bundle lottery rate.

A half-bundle lottery at rate c gives a half-bundle lottery for the same valuations and request masses at every real d ≤ c.
-/

theorem half_bundle_lottery_mono {n m : ℕ} {v p : Fin n → Finset (Fin m) → ℝ}
    {c d : ℝ} (h : half_bundle_lottery v p c) (hd : d ≤ c) : half_bundle_lottery v p d := by
  obtain ⟨Ω, inst, q, B, A, hq, hs, hj, hp⟩ := h
  refine ⟨Ω, inst, q, B, A, hq, hs, hj, fun i S => ⟨(hp i S).1, ?_⟩⟩
  apply le_trans _ (hp i S).2
  apply mul_le_mul_of_nonneg_right hd
  rw [← (hp i S).1]
  exact Finset.sum_nonneg fun ω _ => by split <;> [exact hq.1 ω; exact le_rfl]
