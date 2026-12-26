import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsRepeatedBidPacking
import AFTD.Kb.GameTheoryEconomics.MmsShareBlocks
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks

/-!
# subadditive_half_mms_repeated_benchmark

Topic: fair_division   Node: aeb4f9b5e0d2

Provenance: helper lemma. OP-4106, IN-2760. The one-class mirroring comparison appears in arXiv:2612.31277, Claims 3.1–3.3 and arXiv:2612.35816. Here the opponent has a hard cap on total bid and we repeat the entire class draw independently within each agent. See state/campaigns/subadditive_half_mms/repeated.md.

For positive n agents and m goods, where m may be zero, take natural numbers k,d satisfying n*k*2^k + n*d < d*2^k. For real-valued valuations on finite subsets of Fin m that are zero on the empty set, monotone and subadditive, there exists an allocation of all the goods giving each agent at least half of their maximin share computed with d bundles.
-/

theorem subadditive_half_mms_repeated_benchmark (n m d k : ℕ) (hn : 0 < n)
    (hd : n * k * 2^k + n * d < d * 2^k)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) :
    ∃ σ : Fin m → Fin n, ∀ i, (1 / 2 : ℝ) * maximin_share (v i) d ≤ v i (bundle_of σ i) := by
  classical
  have hd_pos : 0 < d := by
    contrapose! hd
    have : d = 0 := by omega
    subst this
    simp
  obtain ⟨C, hc⟩ := mms_share_blocks (d := d) hd_pos v (fun i => (hv i).2.2)
  obtain ⟨S, hS, disj⟩ := mms_repeated_bid_packing hd
    (fun i A B hAB hA => hA.trans ((hv i).2.1.2 _ _ hAB)) hc
  let σ : Fin m → Fin n := fun e => if h : ∃ i, e ∈ S i then h.choose else ⟨0, hn⟩
  refine ⟨σ, fun i => (hS i).trans ((hv i).2.1.2 _ _ fun e he => ?_)⟩
  have h : ∃ i, e ∈ S i := ⟨i, he⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  simp only [σ, dif_pos h]
  by_contra ne
  exact Finset.disjoint_left.mp (disj ne) h.choose_spec he
