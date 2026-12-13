import AFTD.Prelude
import AFTD.Kb.Physics.DvSpScheduledOrbit
import AFTD.Kb.Physics.SpTreeTerminalBridgeCount
import AFTD.Kb.Physics.SpTreeMinPathLen
import AFTD.Kb.Physics.DvSpConcurrenceEval
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.DvSpScheduledOrbitZero
import AFTD.Kb.Physics.DvSpScheduledOrbitSucc
import AFTD.Kb.Physics.DvSpThresholdRangeSubsetImpliesInvariant
import AFTD.Kb.Physics.DvSpScheduledThresholdExists
import AFTD.Kb.Physics.DvSpUniformInverseContraction
import AFTD.Kb.Physics.DvSpScheduledThresholdHolder
import AFTD.Kb.Physics.DvSpThresholdInvariantImpliesRangeSubset
import AFTD.Kb.Physics.DvSpScheduledThresholdBlockInjective

/-!
# dv_sp_scheduled_phase_coding

Topic: quantum_mechanics   Node: 6100d22ad060

Provenance: original. Related work: AFTD OP-3077. He, Hou, Shu and Zhao, arXiv:2612.01750, Lemma 4.20 and Theorem 4.27. Hu et al., Science Advances 11, eadt2404 (2025), supplement §S2. Diggans, Bollt and ben-Avraham, Phys. Rev. E 101, 052315 (2020).

For any nonempty finite indexed family H of bridge-free binary series-parallel motifs with shortest terminal paths of length at least two, choose an interior fixed point r_i of each homogeneous DV concurrence map. Let J be the closed interval from the smallest to the largest r_i. There exist a real threshold R(w) for each infinite index sequence w and uniform constants C>0, 0<q<1. Under successive evaluations in schedule order, the orbit starting at R(w) stays in J at all natural depths. Every positive input below R(w) converges to zero and every input strictly between R(w) and one reaches one at some finite depth. If two schedules agree at indices 0 through n−1 their thresholds differ by at most C q^n. The range of R equals J if and only if every x in J is mapped back into J by at least one motif. If all r_i are pairwise distinct, some positive integer k₀ has the following property for every integer k≥k₀: assigning each infinite word the threshold of the schedule in which each successive letter of that word is repeated exactly k times is injective.
-/

theorem dv_sp_scheduled_phase_coding {m : ℕ} (H : Fin (m+1) → SeriesParallelTree)
    (hH : ∀ i, sp_tree_terminal_bridge_count (H i) = 0 ∧ 2 ≤ sp_tree_min_path_len (H i))
    (r : Fin (m+1) → ℝ) (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1 ∧ dv_sp_concurrence_eval (H i) (r i) = r i) :
    let J := Set.Icc (⨅ i, r i) (⨆ i, r i)
    ∃ (R : (ℕ → Fin (m+1)) → ℝ) (C q : ℝ), 0 < C ∧ q ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ w, (∀ n, dv_sp_scheduled_orbit (H ∘ w) (R w) n ∈ J) ∧
        (∀ c ∈ Set.Ioo (0 : ℝ) (R w), Filter.Tendsto (dv_sp_scheduled_orbit (H ∘ w) c) Filter.atTop (nhds 0)) ∧
        (∀ c ∈ Set.Ioo (R w) 1, ∃ n, dv_sp_scheduled_orbit (H ∘ w) c n = 1)) ∧
      (∀ w v n, (∀ j : ℕ, j < n → w j = v j) → |R w - R v| ≤ C * q^n) ∧
      (Set.range R = J ↔ ∀ x ∈ J, ∃ i, dv_sp_concurrence_eval (H i) x ∈ J) ∧
      (Function.Injective r → ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀,
        Function.Injective (fun w : ℕ → Fin (m+1) => R (fun j => w (j / k)))) := by
  obtain ⟨R,stay,down,up⟩:=dv_sp_scheduled_threshold_exists H hH r hr
  obtain ⟨C,q,hc,hq,close⟩:=dv_sp_scheduled_threshold_holder H hH r hr R ⟨stay,down,up⟩
  refine ⟨R,C,q,hc,hq,fun w=>⟨stay w,down w,up w⟩,close,⟨?_,?_⟩,?_⟩
  · exact dv_sp_threshold_range_subset_implies_invariant H r R stay
  · intro live
    apply Set.Subset.antisymm _ (dv_sp_threshold_invariant_implies_range_subset H hH r hr R ⟨stay,down,up⟩ live)
    rintro _ ⟨w,rfl⟩
    exact stay w 0
  exact dv_sp_scheduled_threshold_block_injective H hH r hr R ⟨stay,down,up⟩
