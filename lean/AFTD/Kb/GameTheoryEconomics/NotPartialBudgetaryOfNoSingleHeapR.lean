import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoDigitPartizanGame
import AFTD.Kb.GameTheoryEconomics.IsPartialBudgetary
import AFTD.Kb.GameTheoryEconomics.LeftWinsFirst
import AFTD.Kb.GameTheoryEconomics.RightWinsFirst

/-!
# not_partial_budgetary_of_no_single_heap_r

Topic: combinatorial_games   Node: d253c733f344

Provenance: helper lemma. arXiv:2612.33204 Section 8.1 Proposition 8.4

If in a two-digit partizan octal game G no positive integer heap size b has outcome R (where Right wins moving first and Left loses moving first), then G is not partial budgetary.
-/

/-- A game with no single-heap R outcome cannot have a pair budget. -/
theorem not_partial_budgetary_of_no_single_heap_r (G : TwoDigitPartizanGame)
    (hR : ∀ b : ℕ+, ¬ (¬ LeftWinsFirst G {b} ∧ RightWinsFirst G {b})) :
    ¬ IsPartialBudgetary G := by
  rintro ⟨a, b, -, f, -, hfb, hM⟩
  have hM_supp : ∀ h ∈ ({b} : Multiset ℕ+), h = a ∨ h = b := by
    intro h hh
    simp only [Multiset.mem_singleton] at hh
    exact Or.inr hh
  have h_sum : (Multiset.map f {b}).sum < 0 := by
    simp [hfb]
  exact hR b ((hM {b} hM_supp).2.1 h_sum)
