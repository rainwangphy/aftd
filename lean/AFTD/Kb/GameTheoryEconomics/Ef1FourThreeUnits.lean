import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1ThreeUnitsSplit
import AFTD.Kb.GameTheoryEconomics.Ef1FourMidpoint
import AFTD.Kb.GameTheoryEconomics.Ef1MidpointTransfer
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers

/-!
# ef1_four_three_units

Topic: fair_division   Node: a85a016477df

Provenance: helper lemma. For ef1_four_vacancy_second_round, OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. The paper proves EF1 for three agents. See also the common ranking result https://rainwangphy.github.io/aftd-platform/blog/2026-12-27-op-4560-9/.

If three natural-valued observers agree on empty and the sum over all bundles of the widths of integer intervals containing their three scores is at most three, the second vacancy round holds. This gives EF1 with any binary fourth valuation.
-/

open EfVacant Finset in
theorem ef1_four_three_units {m : ℕ} (v : Fin 3 → Bag m → ℕ) (l d : Bag m → ℕ)
    (empty : ∀ i j, v i ∅ = v j ∅)
    (fit : ∀ i x, l x ≤ v i x ∧ v i x ≤ l x + d x)
    (small : ∑ x, d x ≤ 3) :
    second (fun i X => (v i X : ℝ)) := by
  obtain ⟨U,D,c,h⟩ := ef1_three_units_split v l d empty fit small
  exact ef1_four_midpoint v l U D c h
