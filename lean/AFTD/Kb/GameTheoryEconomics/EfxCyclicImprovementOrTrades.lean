import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxMixedStockOrTrade
import AFTD.Kb.GameTheoryEconomics.EfxCyclicFragmentTrade
import AFTD.Kb.GameTheoryEconomics.EfxCyclicOfferDecomposition
import AFTD.Kb.GameTheoryEconomics.EfxMixedStockSink
import AFTD.Kb.GameTheoryEconomics.EfxMixedStockMatching
import AFTD.Kb.GameTheoryEconomics.EfxMixedStockFinish

/-!
# efx_cyclic_improvement_or_trades

Topic: fair_division   Node: 967f92c9f472

Provenance: helper lemma. OP-7, IN-3667, line 3. The obstruction left by efx_orderly_stock_improvement. Compare arXiv:2102.10654, Sections 3–4.

Given EfxRot.Parts and at least n−3 spares, either some partial EFX allocation strictly improves all agents over X or there are at least n−4 distinct stocks j with both of the following properties. The graph of deletion objections to a core with stock j has a directed cycle. Some disjoint redistribution of goods of the cores makes a nonempty change, every changed agent strictly gains over her own bare core, and only agents who prefer their own core plus stock j to their old bundle X i may change. The redistribution may depend on j.
-/

open scoped Classical
open Finset EfxReach EfxPriorityPool EfxRot
set_option maxHeartbeats 1200000

theorem efx_cyclic_improvement_or_trades {n m : ℕ} {u : Fin n → Fin m → ℝ}
    {X C L : Table n m} (P : Parts u X C L)
    (spares : n ≤ (spare X).card + 3) :
    (∃ Z, pass u Z ∧ ∀ i, win u X i (Z i)) ∨
    ∃ J : Finset (Fin n), n ≤ J.card + 4 ∧ ∀ j ∈ J,
      ¬orderly u X C L j ∧ trades u C (univ.filter fun i => win u X i (C i ∪ L j)) := by
  classical
  let W := univ.filter fun Y => ∃ S f, Plan u X C L Y S f
  have start : Plan u X C L X ∅ id := by
    constructor <;> simp
  have ne : W.Nonempty := ⟨X,mem_filter.mpr ⟨mem_univ _,∅,id,start⟩⟩
  obtain ⟨Y,hy,opt⟩ := W.exists_max_image (fun Y => ∑ k, own u Y k) ne
  obtain ⟨S,f,H⟩ := (mem_filter.mp hy).2
  by_cases many : n ≤ S.card + (spare X).card
  · exact Or.inl (efx_mixed_stock_finish P H many)
  right
  let J := univ \ (S ∪ S.image f)
  have bound : J.card = n - (S ∪ S.image f).card := by
    rw [show J = univ \ (S ∪ S.image f) from rfl,card_sdiff_of_subset (subset_univ _)]
    simp
  have le : (S ∪ S.image f).card ≤ S.card + S.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  refine ⟨J,by omega,?_⟩
  intro j hj
  have free := not_or.mp (mt mem_union.mpr (mem_sdiff.mp hj).2)
  have low : win u Y j (C j ∪ L j) := by
    unfold win own;rw [H.fixed _ free.1];exact P.desire j
  have refuse : ¬ ∃ i, ∃ A ⊆ C i ∪ L j, gets u Y i A := by
    rintro ⟨i,A,sub,ga⟩
    obtain ⟨Z,hz,better⟩ := H.step free.2 sub ga
    exact (not_lt_of_ge (opt Z (mem_filter.mpr ⟨mem_univ _,_,_,hz⟩))) better
  refine ⟨fun ord => refuse (efx_mixed_stock_sink P H.rise ord low),?_⟩
  obtain ⟨V,hv,sv,chg,w,fixed⟩ := (efx_mixed_stock_or_trade P low).resolve_left refuse
  refine ⟨V,hv,sv,chg,w,?_⟩
  intro i hi
  apply fixed
  intro mem
  exact hi (mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (H.rise i) (mem_filter.mp mem).2⟩)
