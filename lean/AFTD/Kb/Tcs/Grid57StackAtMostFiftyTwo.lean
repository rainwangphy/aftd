import AFTD.Prelude
import AFTD.Kb.Tcs.GridBoxFree
import AFTD.Kb.Tcs.LayerMonoFiveSevenGeEight
import AFTD.Kb.Tcs.LayerMonoCardSumLe
import AFTD.Kb.Tcs.OrderedPatternsFiveSevenCard
import AFTD.Kb.Tcs.LayerMono
import AFTD.Kb.Tcs.OrderedPatterns
import AFTD.Kb.Tcs.BoxPattern

/-!
# grid57_stack_at_most_fifty_two

Topic: combinatorics   Node: 7e7d0fc359d2

Provenance: formalization of a published result. Source: arXiv:2611.19635, section 6: the five-by-seven rectangle minimum is eight, and counting colored rectangle slots gives the upper bound of 52 layers.

Every box-free binary coloring of a five-by-seven-by-n grid has at most 52 layers.
-/

theorem grid57_stack_at_most_fifty_two {n : ℕ} (f : Fin 5 → Fin 7 → Fin n → Bool)
    (hf : grid_box_free f) : n ≤ 52 := by
  have hl (z : Fin n) : 8 ≤ (layer_mono f z).card :=
    layer_mono_five_seven_ge_eight (fun x j => f x j z)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun z _ => hl z)
  have hg := layer_mono_card_sum_le f hf
  rw [ordered_patterns_five_seven_card] at hg
  simp at hh
  omega
