import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicTokenDemand
import AFTD.Kb.GameTheoryEconomics.EpistemicTransferPayments
import AFTD.Kb.GameTheoryEconomics.EpistemicTwoTransfers
import AFTD.Kb.GameTheoryEconomics.EpistemicIsolatedItems
import AFTD.Kb.GameTheoryEconomics.IsReefxAllocation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# epistemic_reverse_payment_gap

Topic: fair_division   Node: 5212fec5af9b

Provenance: original. Related work: IN-3936, OP-4721. Joint epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. Compare arXiv:2604.18216 Section 5. See state/campaigns/monotone_goods_eefx_and_reefx/levels-3936.md

For every positive natural number k, there exist natural item weights w for agents indexed by Fin (k+2) on goods indexed by Fin (3*k+2), distinct agents r,a with r.val = 0 and a.val = 1, and a complete allocation σ. All item weights are strictly positive. All agents with index at least 2 have identical weight functions, and w r = w a. Agent r has exactly k+1 goods in σ. For the real valuations V obtained by summing the natural weights on each set then coercing to the reals, σ is REEFX. For every pair i,j such that i differs from a or j differs from r, every single deletion from j’s bundle in σ has V i value at most i’s own bundle value. For every allocation τ with the bundle of r in σ contained in the bundle of r in τ, some agent i distinct from r fails is_alpha_eefx_bundle at factor one with k+2 agents for her bundle in τ.
-/

open EpistemicLock Finset

theorem epistemic_reverse_payment_gap {k : ℕ} (hk : 0 < k) :
    ∃ (w : Fin (k+2) → Fin (3*k+2) → ℕ) (r a : Fin (k+2))
      (σ : Fin (3*k+2) → Fin (k+2)), r ≠ a ∧ r.val = 0 ∧ a.val = 1 ∧
      (∀ i g, 0 < w i g) ∧ (∀ i j : Fin (k+2), 2 ≤ i.val → 2 ≤ j.val → w i = w j) ∧ w r = w a ∧
      (bundle_of σ r).card = k+1 ∧
      (let V := fun i (S : Finset (Fin (3*k+2))) => ((∑ g ∈ S, w i g : ℕ) : ℝ)
       is_reefx_allocation V σ ∧
       (∀ i j, i ≠ a ∨ j ≠ r → ∀ g ∈ bundle_of σ j,
         V i ((bundle_of σ j).erase g) ≤ V i (bundle_of σ i)) ∧
       (∀ τ : Fin (3*k+2) → Fin (k+2), bundle_of σ r ⊆ bundle_of τ r →
         ∃ i, i ≠ r ∧ ¬ is_alpha_eefx_bundle (V i) (k+2) 1 (bundle_of τ i))) := by
  obtain ⟨rr,ok⟩ := epistemic_transfer_payments hk
  refine ⟨EpistemicLock.wt,EpistemicLock.target k,EpistemicLock.first k,EpistemicLock.give false,by simp [EpistemicLock.target,EpistemicLock.first],rfl,rfl,EpistemicLock.pos hk,?_,?_,?_,rr,ok,?_⟩
  · intro i j hi hj
    funext x
    simp [EpistemicLock.wt,EpistemicLock.main,EpistemicLock.token,EpistemicLock.left,not_lt.mpr hi,not_lt.mpr hj]
  · funext x
    simp [EpistemicLock.wt,EpistemicLock.main,EpistemicLock.token,EpistemicLock.left,EpistemicLock.first,EpistemicLock.target]
  · rw [EpistemicLock.gr,EpistemicLock.sizeQ]
  · intro τ h
    rw [EpistemicLock.gr] at h
    exact epistemic_token_demand hk τ h
