import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOfLocalLoad
import AFTD.Kb.GameTheoryEconomics.UniversalHalfBundleRate
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# universal_half_bundle_rate_one_half

Topic: fair_division   Node: f74c9da08ce4

Provenance: original. Related work: OP-4146. Compare arXiv:2612.31277, Lemma 3.1, Claims 3.1–3.3 and Appendix A, and arXiv:2610.09050, Sections 3–4 and Appendix B. Uses a raised bid against independent samples, now with a random sample count and a price bound per item excluding the requesting agent.

The conditional half-bundle rate 1/2 is universal for all admissible entitlement vectors, valuations and request distributions.
-/

open Finset

theorem universal_half_bundle_rate_one_half : universal_half_bundle_rate (1/2) := by
  intro n m _ b v p _ hb hv hp hload
  have hv' i := (hv i).2.2
  have h := half_bundle_lottery_of_local_load hv' hp 1
    (show (0:ℝ) ≤ 0 from le_rfl) zero_le_one
  norm_num at h
  apply h
  intro e
  rw [← hb]
  apply sum_le_sum
  intro i _
  let x := ∑ S : Finset (Fin m), if e ∈ S then p i S else 0
  have hx : 0 ≤ x := sum_nonneg fun s _ => by split; exact (hp i).1 _; exact le_rfl
  refine le_trans ?_ (hload i e)
  exact div_le_self hx (by linarith)
