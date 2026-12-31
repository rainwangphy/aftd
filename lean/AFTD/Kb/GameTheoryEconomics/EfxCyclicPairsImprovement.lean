import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxRainbowForcedOrder
import AFTD.Kb.GameTheoryEconomics.EfxCyclicOfferDecomposition
import AFTD.Kb.GameTheoryEconomics.EfxMixedStockSink
import AFTD.Kb.GameTheoryEconomics.EfxOrderlyStockImprovement

/-!
# efx_cyclic_pairs_improvement

Topic: fair_division   Node: c415aa12d597

Provenance: helper lemma. OP-7, IN-3667, line 3. Partial EFX improvements at increased deletion thresholds. Compare arXiv:2102.10654, Sections 3–4, and efx_five_two_spares_safe_transfer_barrier.

Suppose at least two agents have positive additive values and an envy-free partial allocation with at most two goods per agent. On a cyclic order of all agents only the successor can win any offer inside a donor bundle plus one spare. If there are at least floor(n/2) unused goods, some partial EFX allocation strictly improves every agent.
-/

open Finset EfxReach EfxPriorityPool EfxRainbow EfxRot
set_option maxHeartbeats 900000

theorem efx_cyclic_pairs_improvement {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (X : Table n m) (p : ℕ → Fin n) (hn : 2 ≤ n)
    (hu : ∀ i g, 0 < u i g) (hx : is_partial_allocation X)
    (ef : ∀ i j, ¬win u X i (X j)) (sz : ∀ j, (X j).card ≤ 2)
    (many : n ≤ 2 * (spare X).card + 1)
    (cy : tour univ p)
    (only : ∀ r : ℕ, ∀ g ∈ spare X, ∀ j, sends u X (p r) g j → j = p (r+1)) :
    ∃ Z, pass u Z ∧ ∀ i, win u X i (Z i) := by
  have ne : (spare X).Nonempty := card_pos.mp (by omega)
  obtain ⟨C,L,P,small,_⟩ := efx_cyclic_offer_decomposition u X p hn hu hx ef ne cy only
  refine efx_orderly_stock_improvement P univ ?_ (by simp only [card_univ,Fintype.card_fin];omega)
  intro j _ D hd
  obtain ⟨i,hi⟩ := hd
  refine ⟨i,hi,?_⟩
  intro k _ _ g hg
  obtain ⟨d,ss⟩ := small i
  have one : (C i).card ≤ 1 := by
    have := card_lt_card ss
    have := sz d
    omega
  have sub : (C i ∪ L j).erase g ⊆ L j := by
    intro a ha
    obtain ⟨ag,am⟩ := mem_erase.mp ha
    exact (mem_union.mp am).resolve_left (fun ah =>
      ag (card_le_one_iff.mp one ah hg))
  exact (EfxRot.mono hu _ sub).trans (P.low k j)
