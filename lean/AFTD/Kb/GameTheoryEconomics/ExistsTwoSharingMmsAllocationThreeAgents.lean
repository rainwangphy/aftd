import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ExistsMmsPartitionThree
import AFTD.Kb.GameTheoryEconomics.MmsThreeLeTotalDivThree
import AFTD.Kb.GameTheoryEconomics.TwoSharingMmsOfPartitionThresholds
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# exists_two_sharing_mms_allocation_three_agents

Topic: fair_division   Node: 1ed9e844d834

Provenance: formalization of a published result. Source: arXiv:2612.40088 Theorem 2

For three agents with nonnegative valuations v : Fin 3 -> alpha -> NNReal over a finite set of indivisible goods M in a type alpha with decidable equality, there exists an allocation A of M covering M where each good in M is assigned to at most two agents, under which every agent achieves at least their 3-agent maximin share under equal-share costs (where each good g in A i contributes v i g divided by the number of agents receiving g).
-/

/-- Existence of 2-sharing MMS allocations under equal-share costs for three agents. -/
theorem exists_two_sharing_mms_allocation_three_agents {α : Type*} [DecidableEq α]
    (M : Finset α) (v : Fin 3 → α → NNReal) :
    ∃ A : Fin 3 → Finset α,
      (∀ i, A i ⊆ M) ∧
      Finset.univ.biUnion A = M ∧
      (∀ g ∈ M, (Finset.univ.filter (fun j : Fin 3 => g ∈ A j)).card ≤ 2) ∧
      ∀ i : Fin 3,
        (⨆ P : {P : Fin 3 → Finset α // (∀ j, P j ⊆ M) ∧ (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂)) ∧ Finset.univ.biUnion P = M},
          ⨅ j : Fin 3, ∑ g ∈ P.val j, v i g) ≤
        ∑ g ∈ A i, v i g / (Finset.univ.filter (fun j : Fin 3 => g ∈ A j)).card := by
  let m : Fin 3 → NNReal := fun i =>
    ⨆ P : {P : Fin 3 → Finset α // (∀ j, P j ⊆ M) ∧ (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂)) ∧ Finset.univ.biUnion P = M},
      ⨅ j : Fin 3, ∑ g ∈ P.val j, v i g
  obtain ⟨X, hXsub, hXdisj, hXunion, hXopt⟩ :=
    exists_mms_partition_three M (v 0)
  have h0 : ∀ j : Fin 3, m 0 ≤ ∑ g ∈ X j, v 0 g := by
    intro j
    refine le_trans hXopt ?_
    exact ciInf_le (OrderBot.bddBelow _) j
  have h1 : 3 * m 1 ≤ ∑ g ∈ M, v 1 g :=
    mms_three_le_total_div_three M (v 1)
  have h2 : 3 * m 2 ≤ ∑ g ∈ M, v 2 g :=
    mms_three_le_total_div_three M (v 2)
  exact two_sharing_mms_of_partition_thresholds M v X hXsub hXdisj hXunion m h0 h1 h2
