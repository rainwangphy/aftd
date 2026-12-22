import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneException
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.Lottery

/-!
# half_bundle_lottery_one_exception_six_sevenths

Topic: fair_division   Node: 3b8077529c0b

Provenance: helper lemma. Numerical consequence of half_bundle_lottery_one_exception for OP-4146.

For any finite numbers n of agents and m of goods with a distinguished agent j, let b be any nonnegative real. Each valuation is nonnegative, monotone and subadditive. Each agent has a prescribed probability distribution on bundles. For each good, the probability that j requests it is at most b, and the sum of its request probabilities over all other agents is at most 1−b. For every agent other than j, each nonempty positive-probability request contains a single good worth at least half the value of the request to that agent. If b ≤ 1/4 or b ≥ 1/3, a half-bundle lottery exists at rate 6/7. A half-bundle lottery preserves the prescribed distributions, gives pairwise disjoint subsets of the requests and achieves half value with at least the stated conditional probability on every positive-mass request.
-/

open Finset

theorem half_bundle_lottery_one_exception_six_sevenths
    {n m : ℕ} (j : Fin n) (b : ℝ) (v p : Fin n → Finset (Fin m) → ℝ)
    (hb : 0 ≤ b)
    (hv : ∀ i, is_monotone_valuation (v i) ∧ ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (hp : ∀ i, p i ∈ Lottery ℝ (Finset (Fin m)))
    (hl : ∀ e, (∑ S, if e ∈ S then p j S else 0) ≤ b)
    (hr : ∀ e, (∑ i : {i // i ≠ j}, ∑ S, if e ∈ S then p i.val S else 0) ≤ 1-b)
    (hs : ∀ i, i ≠ j → ∀ S, 0 < p i S → S ≠ ∅ → ∃ e ∈ S, v i S ≤ 2 * v i {e})
    (hgap : b ≤ 1/4 ∨ 1/3 ≤ b)
    : half_bundle_lottery v p (6/7) := by
  refine half_bundle_lottery_one_exception j b v p hb hv hp hl hr hs (6/7)
    (by norm_num) (by norm_num) (Or.inl ?_)
  rcases hgap with h|h
  · nlinarith [mul_nonneg (show 0 ≤ 1-4*b by linarith) (show 0 ≤ 1-3*b by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ 4*b-1 by linarith) (show 0 ≤ 3*b-1 by linarith)]
