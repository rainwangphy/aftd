import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsNineHalvesBenchmark
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsLottery
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsFiveFold

/-!
# subadditive_half_mms_three_fold

Topic: fair_division   Node: 9561fbfe5628

Provenance: original. Related work: OP-4106, IN-3057. See state/campaigns/subadditive_one_quarter_mms/chronology.md. Uses the mirroring bid of mms_repeated_bid_packing (compare arXiv:2612.31277 §3.1) with a reverse chronological count in place of mms_box_escape. For the variable number of layers see arXiv:2611.05073 pp. 17–19. For each of the first two rounds see arXiv:2612.31277 Lemma 1.2.

For any positive number n of agents and any natural number m of goods, given real-valued normalized monotone subadditive valuations on sets of goods, there exists one bundle per agent worth at least half of that agent’s n-way maximin share, such that each good is in at most three bundles.
-/

theorem subadditive_half_mms_three_fold (n m : ℕ) (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) :
    ∃ S : Fin n → Finset (Fin m),
      (∀ i, (1/2:ℝ) * maximin_share (v i) n ≤ v i (S i)) ∧
      ∀ e, (Finset.univ.filter fun i => e ∈ S i).card ≤ 3 := open MmsLayers in by
  have a : Can n 6 1 := final_round fun r l hr h => subadditive_half_mms_nine_halves_benchmark r l n hr (by omega)
  have b : Can n 2 2 := before hn (by decide) a
  exact (before (r:=1) hn (by decide) b) hn (by simp) v hv
