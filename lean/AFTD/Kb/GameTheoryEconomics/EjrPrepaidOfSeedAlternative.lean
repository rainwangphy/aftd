import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidSpareStep
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidSpareThreshold
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidReduction
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidSpareGlue

/-!
# ejr_prepaid_of_seed_alternative

Topic: social_choice   Node: 4912a14105f4

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. A sufficient condition for ejr_prepaid_schemes_exist based on a choice between extra revenue and saturating seeds in a disjoint family. Motivation from the balanced grid and experiments 94942 and 94948.

If all demand systems with seed weight at least w per demand, 0<w≤n/t, admit the choice of surplus or seed saturation in EJRFork.choice, then the unrestricted prepaid test holds.
-/

open EJRStrip EJRFork Finset

theorem ejr_prepaid_of_seed_alternative
    (solve : ∀ (n a t w : ℕ), 0<n → 0<a → 4≤t → 0<w → t*w ≤ n →
    ∀ (S D : Finset (Fin n)) (F : Finset (Finset (Fin n))), D ⊆ S →
      (∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a)) →
      (∀ G ∈ F, w ≤ (G ∩ D).card*a) → EJRFork.choice S D F a t w) :
    ∀ (n a t : ℕ), 0<n → 0<a → 4≤t →
    ∀ (S D : Finset (Fin n)) (F : Finset (Finset (Fin n))), D ⊆ S →
      (∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a)) →
      ∃ (P : Finset (Finset (Fin n))) (K : ℕ) (M : List (Finset (Fin n))) (c r : Fin n → ℕ),
        EJRPrepaid.scheme S D F P a t K M c r := by
  apply ejr_prepaid_reduction
  intro n a t hn ha ht S D F ds h hard
  obtain ⟨H,b,w,pos,le,big,cap,gap⟩ := ejr_prepaid_spare_threshold ht h hard
  apply ejr_prepaid_spare_step ht h b big.le pos cap gap
  apply solve n a t w hn ha ht pos le _ _ _ (sdiff_subset_sdiff ds Subset.rfl)
  · intro G g
    obtain ⟨f,d⟩ := mem_filter.mp g
    exact ⟨fun i u => mem_sdiff.mpr ⟨(h G f).1 u,disjoint_left.mp d u⟩,(h G f).2⟩
  intro G g
  obtain ⟨f,d⟩ := mem_filter.mp g
  refine le_trans (cap G f) (Nat.mul_le_mul_right _ (card_le_card ?_))
  intro i e
  obtain ⟨u,v⟩ := mem_inter.mp e
  exact mem_inter.mpr ⟨u,mem_sdiff.mpr ⟨v,disjoint_left.mp d u⟩⟩
