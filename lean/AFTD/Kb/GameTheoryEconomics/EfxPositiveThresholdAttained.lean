import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxZeroThresholdIff
import AFTD.Kb.GameTheoryEconomics.EfxSparesBoundedByUnenviedOutsiders
import AFTD.Kb.GameTheoryEconomics.EfxPartialReplacementBarrier
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxSlotAugment
import AFTD.Kb.GameTheoryEconomics.EfxSlotAccepts
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem

/-!
# efx_positive_threshold_attained

Topic: fair_division   Node: e1b20deb80d6

Provenance: helper lemma. IN-3662, OP-7 stage 2. Helper for efx_additive_exists_of_five_le, arXiv:2208.08782 §4.1 question 2. N30 of the conditions graph in derivations.md. Add the strict rejections from the same terminal partition.

At nonnegative valuations a positive old deletion threshold of an insider is attained by a deletion from some regular insider slot.
-/

open Finset

theorem efx_positive_threshold_attained {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (e : Fin n) (X : EfxReach.Table n m) (i : Fin n)
    (hi : i ∈ EfxReach.group u (fun _ => 0) X e) (hp : 0 < EfxTerminal.threshold u X e i) :
    ∃ j ∈ EfxReach.group u (fun _ => 0) X e, j ≠ e ∧ ∃ g ∈ X j,
      EfxTerminal.threshold u X e i = additive_valuation (u i) ((X j).erase g) := by
  have ne : (EfxTerminal.tests X e).Nonempty := by
    unfold EfxTerminal.tests
    exact insert_nonempty _ _
  obtain ⟨B,hb,eq⟩ := exists_mem_eq_sup' ne (additive_valuation (u i))
  change EfxTerminal.threshold u X e i = additive_valuation (u i) B at eq
  unfold EfxTerminal.tests at hb
  rcases mem_insert.mp hb with rfl | hB
  · exact (hp.ne' (by simpa only [additive_valuation, sum_empty] using eq)).elim
  obtain ⟨j,hj,ht⟩ := mem_biUnion.mp hB
  obtain ⟨g,hg,rfl⟩ := mem_image.mp ht
  have je := (mem_erase.mp hj).1
  refine ⟨j,?_,je,g,hg,eq⟩
  apply EfxReach.stable u (fun _ => 0) X e i hi j je
  apply (efx_zero_threshold_iff u e X i (X j)).mpr
  rw [eq,additive_valuation_erase_of_mem _ _ _ hg]
  exact sub_le_self _ (hu i g)
