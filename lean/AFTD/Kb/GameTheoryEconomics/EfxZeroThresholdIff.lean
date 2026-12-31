import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxSparesBoundedByUnenviedOutsiders
import AFTD.Kb.GameTheoryEconomics.EfxPartialReplacementBarrier
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxSlotAugment
import AFTD.Kb.GameTheoryEconomics.EfxSlotAccepts
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_zero_threshold_iff

Topic: fair_division   Node: 0e670c3e828c

Provenance: helper lemma. IN-3662, OP-7 stage 2. Helper for efx_additive_exists_of_five_le, arXiv:2208.08782 §4.1 question 2. N30 of the conditions graph in derivations.md. Add the strict rejections from the same terminal partition.

With zero floors an agent accepts a slot against the old regular seats exactly when it covers the maximum of zero and all one-good deletions from those seats.
-/

open Finset
namespace EfxTerminal

def tests {n m : ℕ} (X : EfxReach.Table n m) (e : Fin n) : Finset (Finset (Fin m)) :=
  insert ∅ ((univ.erase e).biUnion fun j => (X j).image fun g => (X j).erase g)

noncomputable def threshold {n m : ℕ} (u : Fin n → Fin m → ℝ) (X : EfxReach.Table n m)
    (e i : Fin n) : ℝ :=
  (tests X e).sup' (by unfold tests; exact insert_nonempty _ _) (additive_valuation (u i))

end EfxTerminal

theorem efx_zero_threshold_iff {n m : ℕ} (u : Fin n → Fin m → ℝ) (e : Fin n)
    (X : EfxReach.Table n m) (i : Fin n) (B : Finset (Fin m)) :
    efx_slot_accepts u (fun _ => 0) X (Finset.univ.erase e) i B ↔
      EfxTerminal.threshold u X e i ≤ additive_valuation (u i) B := by
  rw [EfxTerminal.threshold,sup'_le_iff]
  constructor
  · intro h A ha
    unfold EfxTerminal.tests at ha
    rcases mem_insert.mp ha with rfl | hA
    · simpa only [additive_valuation, sum_empty] using h.1
    obtain ⟨j,hj,ht⟩ := mem_biUnion.mp hA
    obtain ⟨g,hg,rfl⟩ := mem_image.mp ht
    exact h.2 j hj g hg
  · intro h
    constructor
    · have hb := h ∅ (by unfold EfxTerminal.tests; exact mem_insert_self _ _)
      simpa only [additive_valuation, sum_empty] using hb
    intro j hj g hg
    apply h
    unfold EfxTerminal.tests
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨g,hg,rfl⟩⟩)
