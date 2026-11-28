import AFTD.Prelude
import AFTD.Kb.Tcs.GridBoxFree
import AFTD.Kb.Tcs.LayerMono
import AFTD.Kb.Tcs.LayerMonoCardSumLe
import AFTD.Kb.Tcs.LayerMonoFiveSevenGeEight
import AFTD.Kb.Tcs.OrderedPatternsFiveSevenCard
import AFTD.Kb.Tcs.BoxPattern
import AFTD.Kb.Tcs.OrderedPatterns

/-!
# grid_five_seven_fifty_one_many_minimum_layers

Topic: combinatorics   Node: 5d09d6faf282

Provenance: helper lemma. OP-1867: layer-packing count and arXiv:2611.19635 section 6.

Every box-free binary coloring of a five-by-seven-by-fifty-one grid has at least thirty-nine layers with exactly eight monochromatic rectangles.
-/

theorem grid_five_seven_fifty_one_many_minimum_layers (f : Fin 5 → Fin 7 → Fin 51 → Bool) (hf : grid_box_free f) : 39 ≤ ((Finset.univ : Finset (Fin 51)).filter (fun z => (layer_mono f z).card = 8)).card := by
  let A := (Finset.univ : Finset (Fin 51)).filter (fun z => (layer_mono f z).card = 8)
  let B := (Finset.univ : Finset (Fin 51)).filter (fun z => ¬((layer_mono f z).card = 8))
  have hAB : A.card + B.card = 51 := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun z => (layer_mono f z).card = 8)
    simpa using h
  have hl (z : Fin 51) : 8 ≤ (layer_mono f z).card :=
    layer_mono_five_seven_ge_eight (fun x j => f x j z)
  have hA_le : 8 * A.card ≤ ∑ z ∈ A, (layer_mono f z).card := by
    have h := Finset.card_nsmul_le_sum (s := A) (f := fun z => (layer_mono f z).card) (n := 8) (fun z _ => hl z)
    simpa [nsmul_eq_mul, mul_comm] using h
  have hB_le : 9 * B.card ≤ ∑ z ∈ B, (layer_mono f z).card := by
    have h := Finset.card_nsmul_le_sum (s := B) (f := fun z => (layer_mono f z).card) (n := 9)
      (fun z hz => by
        rw [Finset.mem_filter] at hz
        have hne : (layer_mono f z).card ≠ 8 := hz.2
        have h8 := hl z
        omega)
    simpa [nsmul_eq_mul, mul_comm] using h
  have hsplit : ∑ z ∈ A, (layer_mono f z).card + ∑ z ∈ B, (layer_mono f z).card = ∑ z : Fin 51, (layer_mono f z).card :=
    Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun z => (layer_mono f z).card = 8) (f := fun z => (layer_mono f z).card)
  have htot := layer_mono_card_sum_le f hf
  rw [ordered_patterns_five_seven_card] at htot
  show 39 ≤ A.card
  omega
