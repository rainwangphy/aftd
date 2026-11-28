import AFTD.Prelude
import AFTD.Kb.Tcs.LayerMono
import AFTD.Kb.Tcs.Grid57UnbalancedColumnThirtyAgreements
import AFTD.Kb.Tcs.Grid57AgreementsLeRectanglesAddTwenty
import AFTD.Kb.Tcs.Grid57ColumnAgreements
import AFTD.Kb.Tcs.BoxPattern

/-!
# grid_five_seven_nine_rectangles_balanced_columns

Topic: combinatorics   Node: 7344ea2700fe

Provenance: helper lemma. OP-1867: low-rectangle column structure computed in experiment 43999, related to arXiv:2611.19635 section 6.

In every binary five-by-seven layer with at most nine monochromatic rectangles, each column contains exactly two or three true entries.
-/

theorem grid_five_seven_nine_rectangles_balanced_columns (f : Fin 5 → Fin 7 → Bool) (h : (layer_mono (fun x y (_ : Fin 1) => f x y) 0).card ≤ 9) : ∀ y : Fin 7, let ones := ((Finset.univ : Finset (Fin 5)).filter (fun x => f x y = true)).card; ones = 2 ∨ ones = 3 := by
  intro y
  by_contra hbad
  have h30 := grid57_unbalanced_column_thirty_agreements f y (by simpa [not_or] using hbad)
  have hcap := grid57_agreements_le_rectangles_add_twenty f
  omega
