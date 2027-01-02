import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxOffersCharityBound
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxOfferSubsetRotation

/-!
# efx_offer_large_rotation

Topic: fair_division   Node: 020fda10a929

Provenance: helper lemma. IN-4034, OP-7. Step 84 and efx_rotate_for_deletion. Compare https://hexagonmath.org/pdf/2612.11073v1#page=3 on universally small goods, arXiv:2612.45371 Section 4 on payments and arXiv:2102.10654 Section 4 on charity. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiments 103025 and 103056.

Suppose a partial EFX assignment with nonnegative values leaves k goods and k+1 ≤ n−3. There is a nonempty forward-invariant group for a choice of largest deletion in each row of that group. Each group member h has at least k+2 goods and every other agent covers all subsets of size |X h|−1 in the union of X h with the pool. Then there exists a depth-one start.
-/

set_option maxHeartbeats 1400000
open Finset EfxTwin

theorem efx_offer_large_rotation {n m : ℕ}
    (u : Fin n → Fin m → ℝ) (X : Fin n → Bag m) (U : Bag m)
    {C : Finset (Fin n)} {f : Fin n → Fin n} (size : U.card + 1 ≤ n - 3)
    (hu : ∀ i g, 0 ≤ u i g)
    (dis : is_partial_allocation X)
    (fair : ∀ i j, i ≠ j → Pass (u i) (X i) (X j))
    (free : ∀ i, Disjoint U (X i))
    (cover : ∀ g, g ∈ U ∨ ∃ i, g ∈ X i)
    (ne : C.Nonempty) (closed : ∀ i ∈ C, f i ∈ C)
    (best : ∀ i ∈ C, ∃ g ∈ X (f i), ∀ j, Pass (u i) ((X (f i)).erase g) (X j))
    (price : ∀ h ∈ C, ∀ i, i ≠ h → ∀ T : Bag m, T ⊆ X h ∪ U →
      T.card + 1 = (X h).card → EfxTwin.V (u i) T ≤ EfxTwin.V (u i) (X i))
    (large : ∀ h ∈ C, U.card + 2 ≤ (X h).card) :
    EfxDepth.Start u 1 := by
  apply efx_offer_subset_rotation u X U size hu dis fair free cover ne closed best price
  intro h hc i S sub ss
  have big := large h hc
  have count : (X h ∪ U).card = (X h).card + U.card := card_union_of_disjoint (free h).symm
  obtain ⟨T,st,ts,sz⟩ := exists_subsuperset_card_eq (n := (X h).card-1) sub (by omega) (by omega)
  exact ⟨T,ts,by omega,sum_le_sum_of_subset_of_nonneg st (fun x _ _ => hu i x)⟩
