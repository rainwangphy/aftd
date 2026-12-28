import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaBuyerZeroRequired
import AFTD.Kb.GameTheoryEconomics.MixedMannaBuyerOneRequired
import AFTD.Kb.GameTheoryEconomics.MixedMannaBuyerTwoRequired
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowOfSelectingBuyer
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowOfRemaining
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction

/-!
# mixed_manna_no_pivot_buyer_rule

Topic: fair_division   Node: f73a18026dde

Provenance: original. Related work: OP-13, IN-3183. Three-agent mixed manna price-window route. Compare arXiv:1807.10684. Experiments 86067, 86078, 86084, 86087, 86090.

For every function f from two real vectors indexed by Fin 3 to one index in Fin 3, there is a single real additive profile v of three agents on seven items (MannaCases.V 7) and a family A of four reference assignments (MannaWindow.Corners 7). For this same v and A require all four conditions together. First, MannaBuyer.residual v 0 1 A holds, meaning all hypotheses of mixed_manna_price_window_remaining with moving items g = 0 and c = 1, including the four exclusions. Second, MannaChoose.pivots v holds, meaning the bids on items 0 and 1 respectively are (237,210,237) and (−210,−204,−204). Third, there exists a single buyer k in Fin 3 with MannaBuyer.works v 0 1 A k. Fourth, MannaBuyer.works v 0 1 A fails for the index f applied to the vectors i ↦ v i 0 and i ↦ v i 1. Here works is exactly the previously defined predicate with one allocation for the entire square and its three floors.
-/

theorem mixed_manna_no_pivot_buyer_rule (f : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Fin 3) :
    ∃ (v : MannaCases.V 7) (A : MannaWindow.Corners 7),
      MannaBuyer.residual v 0 1 A ∧ MannaChoose.pivots v ∧
      (∃ k, MannaBuyer.works v 0 1 A k) ∧
      ¬ MannaBuyer.works v 0 1 A (f (fun i => v i 0) (fun i => v i 1)) := by
  let j := f ![(237:ℝ),210,237] ![(-210:ℝ),-204,-204]
  have ex : ∀ j : Fin 3, ∃ (v : MannaCases.V 7) (A : MannaWindow.Corners 7) (k : Fin 3),
      MannaBuyer.residual v 0 1 A ∧ MannaChoose.pivots v ∧
      (∀ l, MannaBuyer.works v 0 1 A l ↔ l = k) ∧ j ≠ k := by
    intro j
    fin_cases j
    · obtain ⟨v,A,r,p,w⟩ := mixed_manna_buyer_one_required
      exact ⟨v,A,1,r,p,w,by decide⟩
    · obtain ⟨v,A,r,p,w⟩ := mixed_manna_buyer_two_required
      exact ⟨v,A,2,r,p,w,by decide⟩
    obtain ⟨v,A,r,p,w⟩ := mixed_manna_buyer_zero_required
    exact ⟨v,A,0,r,p,w,by decide⟩
  obtain ⟨v,A,k,r,p,w,n⟩ := ex j
  refine ⟨v,A,r,p,⟨k,(w k).2 rfl⟩,?_⟩
  rw [funext p.1,funext p.2,w]
  exact n
