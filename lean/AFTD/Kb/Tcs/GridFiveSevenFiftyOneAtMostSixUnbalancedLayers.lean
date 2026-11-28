import AFTD.Prelude
import AFTD.Kb.Tcs.GridBoxFree
import AFTD.Kb.Tcs.LayerMono
import AFTD.Kb.Tcs.LayerMonoCardSumLe
import AFTD.Kb.Tcs.LayerMonoFiveSevenGeEight
import AFTD.Kb.Tcs.OrderedPatternsFiveSevenCard
import AFTD.Kb.Tcs.GridFiveSevenNineRectanglesBalancedColumns
import AFTD.Kb.Tcs.BoxPattern
import AFTD.Kb.Tcs.OrderedPatterns

/-!
# grid_five_seven_fifty_one_at_most_six_unbalanced_layers

Topic: combinatorics   Node: 30fe5e3734ea

Provenance: helper lemma. OP-1867: layer-packing slack and balanced-column bound, related to arXiv:2611.19635 section 6.

A box-free five-by-seven-by-fifty-one binary coloring has at most six layers containing an unbalanced column.
-/

theorem grid_five_seven_fifty_one_at_most_six_unbalanced_layers (f : Fin 5 → Fin 7 → Fin 51 → Bool) (hf : grid_box_free f) : ((Finset.univ : Finset (Fin 51)).filter (fun z => ∃ y : Fin 7, let ones := ((Finset.univ : Finset (Fin 5)).filter (fun x => f x y z = true)).card; ones ≠ 2 ∧ ones ≠ 3)).card ≤ 6 := by
  set U := (Finset.univ : Finset (Fin 51)).filter (fun z => ∃ y : Fin 7, let ones := ((Finset.univ : Finset (Fin 5)).filter (fun x => f x y z = true)).card; ones ≠ 2 ∧ ones ≠ 3)
  have hU_sub : U ⊆ Finset.univ := Finset.filter_subset _ _
  have h_split : ∑ z ∈ Finset.univ \ U, (layer_mono f z).card + ∑ z ∈ U, (layer_mono f z).card =
      ∑ z : Fin 51, (layer_mono f z).card :=
    Finset.sum_sdiff hU_sub
  have h_card_sdiff : (Finset.univ \ U).card = 51 - U.card := by
    rw [Finset.card_sdiff_of_subset hU_sub]
    simp
  have h_ge_ten : ∀ z ∈ U, 10 ≤ (layer_mono f z).card := by
    intro z hz
    rw [Finset.mem_filter] at hz
    rcases hz with ⟨-, hz⟩
    by_contra! h
    have h_slice : (layer_mono (fun x y (_ : Fin 1) => f x y z) 0).card ≤ 9 := by
      change (layer_mono f z).card ≤ 9
      omega
    have h_bal := grid_five_seven_nine_rectangles_balanced_columns (fun x y => f x y z) h_slice
    rcases hz with ⟨y, hy⟩
    have hy_bal := h_bal y
    rcases hy_bal with h2 | h3
    · exact hy.1 h2
    · exact hy.2 h3
  have h_ge_eight : ∀ z ∈ Finset.univ \ U, 8 ≤ (layer_mono f z).card := by
    intro z _
    exact layer_mono_five_seven_ge_eight (fun x y => f x y z)
  have h_sum_U : U.card * 10 ≤ ∑ z ∈ U, (layer_mono f z).card := by
    have := Finset.card_nsmul_le_sum U (fun z => (layer_mono f z).card) 10 h_ge_ten
    simpa [nsmul_eq_mul] using this
  have h_sum_sdiff : (Finset.univ \ U).card * 8 ≤ ∑ z ∈ Finset.univ \ U, (layer_mono f z).card := by
    have := Finset.card_nsmul_le_sum (Finset.univ \ U) (fun z => (layer_mono f z).card) 8 h_ge_eight
    simpa [nsmul_eq_mul] using this
  have h_total_le : ∑ z : Fin 51, (layer_mono f z).card ≤ 420 := by
    have h1 := layer_mono_card_sum_le f hf
    have h2 := ordered_patterns_five_seven_card
    omega
  have h_card_le : U.card ≤ 51 := by
    have := Finset.card_le_card hU_sub
    simpa using this
  omega
