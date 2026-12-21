import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsReinsertSingleton
import AFTD.Kb.GameTheoryEconomics.ExactEpmmsTwoExtraGoodsNoSingletons
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare
import AFTD.Kb.GameTheoryEconomics.IsAlphaEpmmsGoods
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsAllocationOfAcceptance
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.EpmmsEquivOfTakes
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# epmms_three_more_than_base_reduction

Topic: fair_division   Node: b68f23949c75

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

If all exact EPMMS instances with at most r agents are solvable for positive r, then all instances with at most n+r+3 goods for n agents are solvable.
-/

set_option maxHeartbeats 2000000
open Finset E3130

theorem epmms_three_more_than_base_reduction (r : ℕ) (hr : 1 ≤ r)
    (base : ∀ a b, 1 ≤ a → a ≤ r → ∀ v : Fin a → Fin b → ℝ,
      (∀ i g, 0 ≤ v i g) → ∃ τ : Fin b → Fin a, is_alpha_epmms_goods 1 v τ)
    (n m : ℕ) (hn : 1 ≤ n) (hm : m ≤ n+r+3)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g) :
    ∃ σ : Fin m → Fin n, is_alpha_epmms_goods 1 u σ := by
  classical
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    by_cases small : n+1 ≤ r
    · exact base _ _ hn small u hu
    cases m with
    | zero =>
      refine ⟨Fin.elim0,epmms_allocation_of_acceptance _ _ ?_⟩
      intro i
      obtain ⟨x,hx,all⟩ := divider u hu i
      have eq : bundle_of (Fin.elim0 : Fin 0 → Fin (n+1)) i = x i := by ext g; exact Fin.elim0 g
      rw [eq]
      exact all i
    | succ m =>
      by_cases haveOne : ∃ i g, takes u i {g}
      · obtain ⟨i,g,h⟩ := haveOne
        let v := fun j t => u (i.succAbove j) (g.succAbove t)
        have hv : ∀ j t, 0 ≤ v j t := fun _ _ => hu _ _
        obtain ⟨σ,hs⟩ := ih m (by omega) (by omega) v hv
        apply epmms_reinsert_singleton u hu i g h
        cases n with
        | zero => omega
        | succ n => exact ⟨σ,back hv hs⟩
      refine exact_epmms_two_extra_goods_no_singletons _ _ hn (by omega) u hu ?_
      intro i x dis cov a w
      have t : takes u i (x a) := ⟨x,⟨dis,cov⟩,a,rfl,w⟩
      by_contra! l
      apply haveOne
      rcases Nat.eq_zero_or_pos (x a).card with z|p
      · rw [card_eq_zero.mp z] at t
        exact ⟨i,0,slack u hu i t _⟩
      obtain ⟨g,hg⟩ := card_eq_one.mp (by omega : (x a).card = 1)
      exact ⟨i,g,hg ▸ t⟩
