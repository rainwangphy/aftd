import AFTD.Prelude
import AFTD.Kb.Tcs.CyclicGap

/-!
# sorted_cyclic_gaps

Topic: algorithms   Node: 77d7bfeb0dbb

Provenance: formalization of a published result. Source: arXiv:2612.27613 Section Words, gaps, and ages

For an implicit natural number L with hypothesis hL : 0 < L and a cyclic word w : Fin L → Fin 7, sorted_cyclic_gaps hL w is the function from Fin 7 to ℕ defined as (fun a => cyclic_gap hL w a) ∘ Tuple.sort (fun a => cyclic_gap hL w a).
-/

/-- The sorted cyclic gaps of the seven letters in a cyclic word, ordered nondecreasingly. -/
noncomputable def sorted_cyclic_gaps {L : ℕ} (hL : 0 < L) (w : Fin L → Fin 7) : Fin 7 → ℕ := (fun a => cyclic_gap hL w a) ∘ Tuple.sort (fun a => cyclic_gap hL w a)
