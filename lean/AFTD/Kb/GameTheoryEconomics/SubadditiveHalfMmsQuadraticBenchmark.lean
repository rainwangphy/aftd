import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking
import AFTD.Kb.GameTheoryEconomics.MmsShareBlocks
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks

/-!
# subadditive_half_mms_quadratic_benchmark

Topic: fair_division   Node: b35734d577f4

Provenance: helper lemma. OP-4106, IN-2739. The bidding comparison is Claims 3.1-3.3 of arXiv:2612.31277, whose Lemma 3.1 with k = n+1 already implies this bound informally. Here a small cost per bid replaces the budget constraints. See state/campaigns/subadditive_half_mms/surplus.md.

For natural numbers n, m, d with n positive and n(n-1) < d, and n real-valued valuations on subsets of Fin m, each zero on the empty set, monotone and subadditive, there is a complete allocation of the m goods to the n agents giving every agent i value at least half of the maximin share of v i computed with d bundles.
-/

theorem subadditive_half_mms_quadratic_benchmark (n m d : ℕ) (hn : 0 < n) (hd : n * (n - 1) < d)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) :
    ∃ σ : Fin m → Fin n, ∀ i, (1 / 2 : ℝ) * maximin_share (v i) d ≤ v i (bundle_of σ i) := by
  classical
  obtain ⟨C, hc⟩ := mms_share_blocks (d := d) (by omega) v (fun i => (hv i).2.2)
  obtain ⟨S, hS, disj⟩ := mms_quadratic_class_packing hd
    (fun i A B hAB hA => hA.trans ((hv i).2.1.2 _ _ hAB)) hc
  let σ : Fin m → Fin n := fun e => if h : ∃ i, e ∈ S i then h.choose else ⟨0, hn⟩
  refine ⟨σ, fun i => (hS i).trans ((hv i).2.1.2 _ _ fun e he => ?_)⟩
  have h : ∃ i, e ∈ S i := ⟨i, he⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  simp only [σ, dif_pos h]
  by_contra ne
  exact Finset.disjoint_left.mp (disj ne) h.choose_spec he
