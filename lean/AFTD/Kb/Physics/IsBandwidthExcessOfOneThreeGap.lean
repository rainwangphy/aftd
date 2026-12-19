import AFTD.Prelude
import AFTD.Kb.Physics.IsBandwidthExcessSymmetricSpringChain
import AFTD.Kb.Physics.IsOneThreeGapBandwidthExcessChain
import AFTD.Kb.Physics.SpringChainStiffness

/-!
# is_bandwidth_excess_of_one_three_gap

Topic: classical_mechanics   Node: 8d595ab091e6

Provenance: helper lemma. OP-4046

Every reflection-symmetric spring chain satisfying is_one_three_gap_bandwidth_excess_chain n s m k also satisfies is_bandwidth_excess_symmetric_spring_chain n s m k.
-/

/-- Any reflection-symmetric chain with gaps 1 and 3 and top frequency at most n + 2s is a bandwidth-excess chain. -/
theorem is_bandwidth_excess_of_one_three_gap {n s : ℕ} {m : Fin (n + 1) → ℝ} {k : Fin n → ℝ}
    (h : is_one_three_gap_bandwidth_excess_chain n s m k) :
    is_bandwidth_excess_symmetric_spring_chain n s m k := by
  rcases h with ⟨hm, hk, hm_rev, hk_rev, ω, hω0, hdet, hgap, htop⟩
  refine ⟨hm, hk, hm_rev, hk_rev, ω, hω0, hdet, ?_, htop⟩
  intro j
  rcases hgap j with hj1 | hj3
  · refine ⟨1, by decide, ?_⟩
    rw [Nat.cast_one, hj1]
  · refine ⟨3, by decide, ?_⟩
    rw [Nat.cast_ofNat, hj3]
