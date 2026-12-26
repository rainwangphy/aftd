import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1ArbitraryFourGroupsCounterexamples

/-!
# not_ef1_arbitrary_valuations_exists

Topic: fair_division   Node: 30609c97914d

Provenance: formalization of a published result. Source: Envy-Freeness up to One Item under Arbitrary Valuations (https://hexagonmath.org/2612.03439v2), Theorem 2 and Table 2, specialized to eight agents and ten items. This answers Open Question 1 in §8 of EF1 Exists for Three Agents with Arbitrary Valuations (OP-4560).

It is false that for every pair of natural numbers n and m with n > 0 and every choice of real valuations v_i on all subsets of the m items, there exists a complete allocation assigning each item to one of the n agents with the following property. Writing A_i for the set of items assigned to agent i, for every pair of agents i and j, either v_i(A_j) ≤ v_i(A_i) or there exists an item g in A_i ∪ A_j for which v_i(A_j ∖ {g}) ≤ v_i(A_i ∖ {g}).
-/

/-- Complete EF1 can fail when agents have arbitrary real set valuations. -/
theorem not_ef1_arbitrary_valuations_exists :
    ¬ ∀ (n m : ℕ), 0 < n → ∀ (v : Fin n → Finset (Fin m) → ℝ),
      ∃ a : Fin m → Fin n, ∀ i j : Fin n,
        let A : Fin n → Finset (Fin m) := fun k => Finset.univ.filter (fun g => a g = k)
        v i (A j) ≤ v i (A i) ∨
          ∃ g ∈ A i ∪ A j, v i ((A j).erase g) ≤ v i ((A i).erase g) := by
  intro h
  obtain ⟨v,hv⟩ := ef1_arbitrary_four_groups_counterexamples 8 10 (by decide) (by decide)
  exact hv (h 8 10 (by decide) v)
