import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ExactEpmmsTwoDividersWithTransitiveVoters
import AFTD.Kb.GameTheoryEconomics.EpmmsNoBarrierThreeUnits
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.IsAlphaEpmmsGoods

/-!
# exact_epmms_mixed_three_unit_goods

Topic: fair_division   Node: 7ccf4a252b8f

Provenance: original. Related work: OP-3130, arXiv:2612.06515 Section 6. Generalizes the two-types-plus-one existence theorem of arXiv:2612.28336 Section 4.1.

For arbitrary nonnegative additive goods, choose two agents i and j and one further agent r, possibly coinciding. Every other agent must either have the same valuation as i or j or assign values in {0,t,2t,3t} for her own positive unit t. Under this condition there is an exact epistemic pairwise maximin share allocation, with no bound on the number of goods or number of agents with scaled discrete values, and no restriction on rankings.
-/

set_option maxHeartbeats 2000000
open E3130

theorem exact_epmms_mixed_three_unit_goods {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (i j r : Fin n)
    (h : ∀ k, k = r ∨ u k = u i ∨ u k = u j ∨
      ∃ t : ℝ, 0 < t ∧ ∀ g, ∃ a : ℕ, a ≤ 3 ∧ u k g = a * t) :
    ∃ σ : Fin m → Fin n, is_alpha_epmms_goods 1 u σ := by
  apply exact_epmms_two_dividers_with_transitive_voters u hu i j r
  intro k
  rcases h k with e|e|e|⟨t,ht,hv⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl (by intro b hb; unfold takes at hb ⊢; rwa [e]))
  · exact Or.inr (Or.inr (Or.inl (by intro b hb; unfold takes at hb ⊢; rwa [e])))
  exact Or.inr (Or.inr (Or.inr fun A B C _ _ => epmms_no_barrier_three_units _ t ht hv A B C))
