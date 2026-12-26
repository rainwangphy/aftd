import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1EdgeCouplingsFeasible
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchRule
import AFTD.Kb.GameTheoryEconomics.RankingKendallTau
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1ProfileLottery
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1PairLottery
import AFTD.Kb.GameTheoryEconomics.AllocationDist
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1ProfileEdge
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchNeighbors

/-!
# ordinal_ef1_profile_couplings_diagonal

Topic: fair_division   Node: 5c4d7e619164

Provenance: helper lemma. For OP-4471 following OP-4259. Allocation distance is from arXiv:2612.18859 §2. The two-ranking restrictions and budget tradeoff are proposed here.

Restricting feasible profile couplings at any K, h and r to equal rankings yields a common-ranking batch rule with the same h and r.
-/

theorem ordinal_ef1_profile_couplings_diagonal {m K h : ℕ} {r : ℝ}
    {μ : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → (Fin m → Fin 2) → ℝ}
    (hc : ordinal_ef1_edge_couplings_feasible K h r μ) :
    ordinal_ef1_batch_rule h r (fun π => μ π π) := by
  have diag (π : Equiv.Perm (Fin m)) : ranking_kendall_tau π π ≤ K := by
    have empty : (Finset.univ : Finset (Fin m × Fin m)).filter
        (fun p => π.symm p.1 < π.symm p.2 ∧ π.symm p.2 < π.symm p.1) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      exact (not_lt_of_ge (Finset.mem_filter.mp hx).2.1.le) (Finset.mem_filter.mp hx).2.2
    simp [ranking_kendall_tau, empty]
  exact ⟨fun π => (hc.1 π π).1, fun π σ near =>
    hc.2 π π σ σ ⟨diag π, diag σ, near, near⟩⟩
