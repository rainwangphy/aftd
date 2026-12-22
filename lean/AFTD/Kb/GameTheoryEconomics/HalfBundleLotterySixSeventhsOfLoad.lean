import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOfLocalLoad

/-!
# half_bundle_lottery_six_sevenths_of_load

Topic: fair_division   Node: 70acd3974849

Provenance: original. Related work: OP-4146. Compare arXiv:2612.31277, Lemma 3.1, Claims 3.1–3.3 and Appendix A, and arXiv:2610.09050, Sections 3–4 and Appendix B. Uses a raised bid against independent samples, now with a random sample count and a price bound per item excluding the requesting agent.

For subadditive valuations and prescribed lotteries, success at rate 6/7 conditional on every request holds if every item has sum of 6a/(1+6a) at most one over the agents, with a the probability of requesting that item.
-/

theorem half_bundle_lottery_six_sevenths_of_load
    {n m : ℕ} {v p : Fin n → Finset (Fin m) → ℝ}
    (hv : ∀ i A B, v i (A ∪ B) ≤ v i A + v i B)
    (hp : ∀ i, p i ∈ Lottery ℝ (Finset (Fin m)))
    (hs : ∀ e : Fin m, (∑ i, let x := 6 *
        (∑ S : Finset (Fin m), if e ∈ S then p i S else 0)
      x / (1+x)) ≤ 1) :
    half_bundle_lottery v p (6/7) := by
  have h := half_bundle_lottery_of_local_load hv hp 6
    (show (0:ℝ) ≤ 0 from le_rfl) zero_le_one
  norm_num at h
  exact h hs
