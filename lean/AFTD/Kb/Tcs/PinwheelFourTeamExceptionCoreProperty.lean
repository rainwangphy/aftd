import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# pinwheel_four_team_exception_core_property

Topic: algorithms   Node: 32abd3e5ee5f

Provenance: helper lemma. Candidate reduction for OP-2742; experiments 48328, 48330, 48333, 48336.

The proposition that any four-team target-density instance for which all whole-team folds miss the known lower-arity density guarantees has first teams (3,1) and (5,3), with the lower guarantee set to one whenever the rounded remaining periods have at most two distinct values.
-/

def pinwheel_four_team_exception_core_property : Prop := ∀ (a x : Fin 4 → ℕ), StrictMono a →
    (∀ i, 2 ≤ a i) → (∀ i, 0 < x i ∧ x i < a i) →
    (139 : ℝ)/120 ≤ ∑ i, (x i : ℝ)/(a i : ℝ) →
    (∀ i : Fin 4,
      let s := Finset.univ.erase i
      let q : Fin 4 → ℕ := fun j => (a j * (a i - x i) + a i - 1) / a i
      (∑ j ∈ s, (x j : ℝ)/(q j : ℝ)) <
        if (s.image q).card ≤ 2 then (1 : ℝ) else 13/12) →
    a 0 = 3 ∧ x 0 = 1 ∧ a 1 = 5 ∧ x 1 = 3
