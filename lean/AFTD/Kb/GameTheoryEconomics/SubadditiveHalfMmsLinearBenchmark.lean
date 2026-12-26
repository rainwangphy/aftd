import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsLinearBidPacking
import AFTD.Kb.GameTheoryEconomics.MmsShareBlocks
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks

/-!
# subadditive_half_mms_linear_benchmark

Topic: fair_division   Node: d3a59a83962c

Provenance: helper lemma. OP-4106, IN-2760. For the cost bound see Lemma 2 of Constant-Factor MMS Allocations Exist for Subadditive Valuations (https://www.cs.toronto.edu/~nisarg/papers/subadditive-mms.pdf). Compare its §5 for retry lists with a protection bid. arXiv:2611.05073, Theorem 1.4, repeats class draws a fixed number of times. Here alternative draws at spent positions bound the probability of many adaptive replacements. See state/campaigns/subadditive_half_mms/retry.md.

For positive n agents and m goods, where m may be zero, take a natural number d satisfying 42*n < d. For real-valued valuations on finite subsets of Fin m that are zero on the empty set, monotone and subadditive, there exists an allocation of all the goods giving each agent at least half of their maximin share computed with d bundles.
-/

theorem subadditive_half_mms_linear_benchmark (n m d : ℕ) (hn : 0 < n)
    (hd : 42*n < d)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) :
    ∃ σ : Fin m → Fin n, ∀ i, (1 / 2 : ℝ) * maximin_share (v i) d ≤ v i (bundle_of σ i) := by
  classical
  obtain ⟨C, hc⟩ := mms_share_blocks (d := d) (by omega) v (fun i => (hv i).2.2)
  obtain ⟨S, hS, disj⟩ := mms_linear_bid_packing hn hd
    (fun i A B hAB hA => hA.trans ((hv i).2.1.2 _ _ hAB)) hc
  let σ : Fin m → Fin n := fun e => if h : ∃ i, e ∈ S i then h.choose else ⟨0, hn⟩
  refine ⟨σ, fun i => (hS i).trans ((hv i).2.1.2 _ _ fun e he => ?_)⟩
  have h : ∃ i, e ∈ S i := ⟨i, he⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  simp only [σ, dif_pos h]
  by_contra ne
  exact Finset.disjoint_left.mp (disj ne) h.choose_spec he
