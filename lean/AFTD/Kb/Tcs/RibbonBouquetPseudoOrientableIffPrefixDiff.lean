import AFTD.Prelude
import AFTD.Kb.Tcs.IsDoubleOccurrenceWord
import AFTD.Kb.Tcs.RibbonBouquetDifferenceFinset
import AFTD.Kb.Tcs.RibbonBouquetIsPseudoOrientable
import AFTD.Kb.Tcs.RibbonBouquetPrefixAddEqArcEndsParity
import AFTD.Kb.Tcs.RibbonBouquetArcEndsParityEqOneIffSeparate
import AFTD.Kb.Tcs.RibbonBouquetPrefixVec
import AFTD.Kb.Tcs.RibbonBouquetCutsSeparate

/-!
# ribbon_bouquet_pseudo_orientable_iff_prefix_diff

Topic: graphs   Node: fad24ee9e49f

Provenance: formalization of a published result. Source: arXiv:2612.07362, Excluded Minors for Pseudo-Orientable Ribbon Graphs, Theorem 3.1

Let w : Fin (2 * n) → Fin n be a double-occurrence word (is_double_occurrence_word w) representing a ribbon bouquet B(w, t) with twisting vector t : Fin n → ZMod 2. Then the bouquet is pseudo-orientable (ribbon_bouquet_is_pseudo_orientable w t) if and only if t belongs to the difference finset ribbon_bouquet_difference_finset w.
-/

/-- A ribbon bouquet B(w, t) is pseudo-orientable if and only if its twist vector t belongs to D(w). -/
theorem ribbon_bouquet_pseudo_orientable_iff_prefix_diff {n : ℕ} (w : Fin (2 * n) → Fin n)
    (hw : is_double_occurrence_word w) (t : Fin n → ZMod 2) :
    ribbon_bouquet_is_pseudo_orientable w t ↔ t ∈ ribbon_bouquet_difference_finset w := by
  rw [ribbon_bouquet_is_pseudo_orientable, ribbon_bouquet_difference_finset, Finset.mem_image]
  constructor
  · rintro ⟨i, j, h⟩
    refine ⟨(i, j), Finset.mem_univ _, ?_⟩
    ext e
    have h1 := ribbon_bouquet_prefix_add_eq_arc_ends_parity w i j e
    have h2 := ribbon_bouquet_arc_ends_parity_eq_one_iff_separate w hw i j e
    have h3 : (t e = 1 ↔ (ribbon_bouquet_prefix_vec w i + ribbon_bouquet_prefix_vec w j) e = 1) := by
      rw [h1, h2]
      exact h e
    revert h3
    generalize t e = te
    generalize (ribbon_bouquet_prefix_vec w i + ribbon_bouquet_prefix_vec w j) e = ve
    revert te ve
    decide
  · rintro ⟨⟨i, j⟩, -, h⟩
    refine ⟨i, j, fun e => ?_⟩
    have h1 := ribbon_bouquet_prefix_add_eq_arc_ends_parity w i j e
    have h2 := ribbon_bouquet_arc_ends_parity_eq_one_iff_separate w hw i j e
    have h3 : (ribbon_bouquet_prefix_vec w i + ribbon_bouquet_prefix_vec w j) e = t e := by
      rw [h]
    rw [← h2, ← h1, ← h3]
