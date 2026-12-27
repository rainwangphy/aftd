import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceSquare
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# mixed_manna_window_of_total_loss

Topic: fair_division   Node: 758116797304

Provenance: helper lemma. OP-13, arXiv:1807.10684. Two-payer route to mixed_manna_price_window after experiments 83802 and 83824.

The universal total loss assertion mixed_manna_price_total_loss implies mixed_manna_price_window for every number of items.
-/

theorem mixed_manna_window_of_total_loss :
    (∀ (m : ℕ) (v : Fin 3 → Fin m → ℝ) (g c : Fin m) (A : MannaWindow.Corners m),
      MannaCycle.same v → MannaWindow.cell v g c A → 0 < v 2 g → v 2 c < 0 →
      MannaWindow.pattern v A → ∃ B, MixedManna.fair v B ∧ MixedManna.efficient v B ∧
        MixedManna.value v (A false false) 0 0 < MixedManna.value v B 0 0 ∧
        max 0 (MixedManna.value v (A false false) 1 1 - MixedManna.value v B 1 1) +
        max 0 (MixedManna.value v (A false false) 2 2 - MixedManna.value v B 2 2) <
          min (v 2 g) (-v 2 c)) →
    ∀ (m : ℕ) (v : Fin 3 → Fin m → ℝ) (g c : Fin m) (A : MannaWindow.Corners m),
      MannaCycle.same v → MannaWindow.cell v g c A → 0 < v 2 g → v 2 c < 0 →
      MannaWindow.pattern v A → MannaWindow.rescue v A := by
  intro step m v g c A hs hc pg nc pat
  obtain ⟨B,f,e,h0,L⟩ := step m v g c A hs hc pg nc pat
  refine ⟨B,f,e,h0.le,?_,?_⟩
  all_goals
    obtain ⟨x,y,z,eq⟩ := MannaWindow.price v g c A hc
    simp only [eq, MannaPrice.load] at L ⊢
    simp at L ⊢
    grind
