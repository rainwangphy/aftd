import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryChargedRequests

/-!
# half_bundle_lottery_three_goods

Topic: fair_division   Node: a7a5e8dc24c2

Provenance: helper lemma. OP-4146. Consequence of half_bundle_lottery_charged_requests by designating only the full bundle.

For at least two agents with positive entitlements summing to one, nonnegative monotone subadditive valuations and a prescribed probability distribution on requests per agent, suppose there are three goods and the probability that each agent requests each good is at most its entitlement. Then a lottery at rate 6/7 preserves every request probability and assigns disjoint subsets of the requests with conditional probability at least 6/7 of meeting half the request value for each positive-mass request.
-/

open Finset

theorem half_bundle_lottery_three_goods
    {n : ℕ} (hn : 2 ≤ n) (b : Fin n → ℝ)
    (v p : Fin n → Finset (Fin 3) → ℝ)
    (hb : ∀ i, 0 < b i) (hs : (∑ i, b i) = 1)
    (hv : ∀ i, is_monotone_valuation (v i) ∧ ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (hp : ∀ i, p i ∈ Lottery ℝ (Finset (Fin 3)))
    (hl : ∀ i e, (∑ S, if e ∈ S then p i S else 0) ≤ b i) :
    half_bundle_lottery v p (6/7) := by
  apply half_bundle_lottery_charged_requests hn (by decide) b v p
    (fun _ => {univ}) hb hs hv hp
  · intro i e
    refine le_trans (sum_le_sum ?_) (hl i e)
    intro S _
    by_cases h : S = univ <;> simp [h]
  intro i S h _ hn'
  simp only [mem_singleton] at h
  have hs' := card_lt_card (show S ⊂ univ from ssubset_univ_iff.mpr h)
  simp only [card_univ,Fintype.card_fin] at hs'
  have hpos : 0 < S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hn')
  have hd : S.card = 1 ∨ S.card = 2 := by omega
  rcases hd with h1|h2
  · obtain ⟨e,rfl⟩ := card_eq_one.mp h1
    exact ⟨e,by simp,by linarith [(hv i).1.1,(hv i).1.2 ∅ {e} (empty_subset _)]⟩
  obtain ⟨e,d,_,rfl⟩ := card_eq_two.mp h2
  have hh := (hv i).2 {e} {d}
  rw [singleton_union] at hh
  rcases le_total (v i {e}) (v i {d}) with hw|hw
  · exact ⟨d,by simp,by linarith⟩
  exact ⟨e,by simp,by linarith⟩
