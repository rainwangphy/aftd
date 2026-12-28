import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourAvoidTwoItems
import AFTD.Kb.GameTheoryEconomics.Ef1FourBlockingWalks
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers

/-!
# ef1_four_three_undesirable_items

Topic: fair_division   Node: 352ac31de055

Provenance: original. Related work: Open Question 1, Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. See also the discussion of four to seven agents in Section 6 of https://hexagonmath.org/2612.03439v2. Campaign on spare bundles for three known observers.

Fix a natural number m and four arbitrary real-valued set functions v on bundles of m items. Let a,b,c be three designated items, repetitions allowed. Suppose that for every bundle X avoiding a,b,c, agent 3 values X at least as much as every bundle Y. There is a complete allocation giving each item to exactly one agent such that for all agents i,j, i values their own bundle at least as much as j's bundle, either directly or after deleting a single item of their union from both sides. The other three valuations are unrestricted.
-/

open EfVacant Finset in
theorem ef1_four_three_undesirable_items (m : ℕ) (v : Fin 4 → Finset (Fin m) → ℝ)
    (a b c : Fin m)
    (best : ∀ X Y : Finset (Fin m), a ∉ X → b ∉ X → c ∉ X → v 3 Y ≤ v 3 X) :
    ∃ f : Fin m → Fin 4, ∀ i j : Fin 4,
      let A : Fin 4 → Finset (Fin m) := fun k => univ.filter (fun g => f g = k)
      v i (A j) ≤ v i (A i) ∨
        ∃ g ∈ A i ∪ A j, v i ((A j).erase g) ≤ v i ((A i).erase g) := by
  apply (reindex v).mpr
  obtain ⟨X,R,h,ha,hb⟩ := ef1_four_avoid_two_items (fun i => v i.castSucc) a b
  refine ⟨X,R,h,fun i => ?_⟩
  by_cases hc : c ∈ X
  · exact .inr ⟨c,mem_union_left _ hc,best _ _
      (fun e => ha (mem_of_mem_erase e)) (fun e => hb (mem_of_mem_erase e))
      (notMem_erase _ _)⟩
  exact .inl (best _ _ ha hb hc)
