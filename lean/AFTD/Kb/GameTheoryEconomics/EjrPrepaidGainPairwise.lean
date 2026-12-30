import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrBoostAfford
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidEmptyGain
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidGainAppend
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidGainDouble
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidGainGreedy

/-!
# ejr_prepaid_gain_pairwise

Topic: social_choice   Node: 334e8946177b

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. Constructing a zero-price solution to the prepaid high-demand test using seed surplus.

A demand K meeting every claim, minimizing the seed count and containing an unseeded quota, admits a zero-price completion retaining its seed count as surplus.
-/

open Finset EJRPrepaid EJRBoost

theorem ejr_prepaid_gain_pairwise {n a t : ℕ} {S D K : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} (hn : 0<n) (ht : 4≤t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (b : K ∈ F) (hw : n ≤ a*(K \ D).card)
    (best : ∀ G ∈ F, (K ∩ D).card ≤ (G ∩ D).card)
    (pair : ∀ G ∈ F, ¬Disjoint G K) :
    surplus S D F a t (K ∩ D).card := by
  by_cases big : 3*(K ∩ D).card ≤ D.card
  · apply ejr_prepaid_gain_append ht ds h b hw
    refine ejr_prepaid_empty_gain ht (sdiff_subset_sdiff ds Subset.rfl) ?_ ?_
    · exact eq_empty_iff_forall_notMem.mpr fun G g =>
        pair G (mem_filter.mp g).1 (mem_filter.mp g).2
    · rw [card_sdiff]
      omega
  by_cases cut : ∃ G ∈ F, Disjoint G (K ∩ D) ∧ t*(G ∩ (K \ D)).card ≤ 2*(K \ D).card
  · obtain ⟨G,g,sep,ho⟩ := cut
    apply ejr_prepaid_gain_double ht ds h b hw g sep ho
    intro H f
    by_contra! bad
    obtain ⟨u,v⟩ := bad
    have p : Disjoint (G ∩ D) (K ∩ D) := sep.mono_left inter_subset_left
    have r : Disjoint ((G ∩ D) ∪ (K ∩ D)) (H ∩ D) := by
      apply disjoint_union_left.mpr
      exact ⟨v.symm.mono_right inter_subset_left,u.symm.mono_right inter_subset_left⟩
    have le : ((G ∩ D) ∪ (K ∩ D) ∪ (H ∩ D)).card ≤ D.card :=
      card_le_card (union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right)
    rw [card_union_of_disjoint r,card_union_of_disjoint p] at le
    have := best H f
    have := best G g
    omega
  · exact ejr_prepaid_gain_greedy hn ht ds h b hw fun G g sep =>
      lt_of_not_ge fun e => cut ⟨G,g,sep,e⟩
