import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourThreeObservers

/-!
# ef1_identical_three_slot_seed

Topic: fair_division   Node: a4a71dad7e29

Provenance: helper lemma. step towards ef1_identical_valuations_four_agents

For any m and any common real valuation u of the subsets of m items, there is a four-slot partition B of the items and an injection f from three slots into the four slots such that each of the three so-distinguished slots satisfies the EF1 comparison against every one of the four slots (including the spare).
-/

/-- Seed partition: three of four slots are EF1-safe against every slot, for a single observer repeated three times. -/
theorem ef1_identical_three_slot_seed {m : ℕ} (u : Finset (Fin m) → ℝ) :
    ∃ B : Fin 4 → Finset (Fin m), (∀ g : Fin m, ∃! p, g ∈ B p) ∧
      ∃ f : Fin 3 → Fin 4, Function.Injective f ∧
        ∀ i : Fin 3, ∀ q : Fin 4,
          u (B q) ≤ u (B (f i)) ∨
            ∃ g ∈ B (f i) ∪ B q, u ((B q).erase g) ≤ u ((B (f i)).erase g) := by first | exact ef1_four_three_observers | (apply ef1_four_three_observers <;> assumption) | (apply ef1_four_three_observers <;> simp_all) | simpa using ef1_four_three_observers
