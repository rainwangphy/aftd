import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ExactEpmmsThreeDividersWithTransitiveVoters
import AFTD.Kb.GameTheoryEconomics.EpmmsNoBarrierThreeUnits
import AFTD.Kb.GameTheoryEconomics.IsAlphaEpmmsGoods
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.ExactEpmmsTwoDividersWithTransitiveVoters

/-!
# exact_epmms_three_types_plus_one_and_discrete

Topic: fair_division   Node: 4d51c9bcff10

Provenance: original. Related work: OP-3130, arXiv:2612.06515 Section 6. Generalizes the two-types-plus-one existence theorem of arXiv:2612.28336 Section 4.1.

With arbitrary nonnegative additive goods, suppose that all agents except possibly one have one of three specified valuations, or have values in {0,t,2t,3t} for a positive unit t chosen separately by each such agent. Then there is an exact EPMMS allocation. Each specified valuation is represented by a voter. The three voters and the one exception can coincide. There is no bound on the number of copies, other discrete valuations, or goods.
-/

set_option maxHeartbeats 2000000
open E3130

theorem exact_epmms_three_types_plus_one_and_discrete {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (i j l r : Fin n)
    (h : ∀ k, k = r ∨ u k = u i ∨ u k = u j ∨ u k = u l ∨
      ∃ t : ℝ, 0 < t ∧ ∀ g, ∃ a : ℕ, a ≤ 3 ∧ u k g = a * t) :
    ∃ σ : Fin m → Fin n, is_alpha_epmms_goods 1 u σ := by
  apply exact_epmms_three_dividers_with_transitive_voters u hu i j l r
  intro k
  rcases h k with e|e|e|e|⟨t,ht,hv⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl (by intro b hb; unfold takes at hb ⊢; rwa [e]))
  · exact Or.inr (Or.inr (Or.inl (by intro b hb; unfold takes at hb ⊢; rwa [e])))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by intro b hb; unfold takes at hb ⊢; rwa [e]))))
  exact Or.inr (Or.inr (Or.inr (Or.inr fun A B C _ _ => epmms_no_barrier_three_units _ t ht hv A B C)))
