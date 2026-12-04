import AFTD.Prelude
import AFTD.Kb.Tcs.SupportMinimalCoverCorrespondence

/-!
# support_cover_minimal_iff_single_erasures

Topic: combinatorics   Node: 7981c31bb7d5

Provenance: helper lemma. Minimal support-cover certificates toward arXiv:2612.00371, Conjecture 8.2.

A support cover is inclusion-minimal exactly when deleting any one of its support classes destroys coverage.
-/

theorem support_cover_minimal_iff_single_erasures
    {I K : Type*} [DecidableEq I] [DecidableEq K]
    (J : Finset I) (support : K → Finset I) (T : Finset K) :
    (ts1521_index_cover J support T ∧ ∀ U ⊂ T, ¬ ts1521_index_cover J support U) ↔
      (ts1521_index_cover J support T ∧ ∀ i ∈ T, ¬ ts1521_index_cover J support (T.erase i)) := by
  classical
  constructor
  · rintro ⟨hc, hm⟩
    refine ⟨hc, ?_⟩
    intro i hi
    exact hm _ (Finset.erase_ssubset hi)
  · rintro ⟨hc, hm⟩
    refine ⟨hc, ?_⟩
    intro U hU hcover
    obtain ⟨i, hiT, hiU⟩ := Finset.exists_of_ssubset hU
    apply hm i hiT
    intro j hj
    obtain ⟨k, hkU, hks⟩ := hcover j hj
    have hki : k ≠ i := by intro he; subst k; exact hiU hkU
    exact ⟨k, Finset.mem_erase.mpr ⟨hki, hU.subset hkU⟩, hks⟩
