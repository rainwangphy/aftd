import AFTD.Prelude
import AFTD.Kb.Tcs.MrGridAlg
import AFTD.Kb.Tcs.MrGridX

/-!
# mr_grid_mon

Topic: information   Node: b191864ddfc1

Provenance: helper lemma. step towards op_4443_five_row_mr_grid_char2_baseline_bound

The squarefree monomial $X_s := \prod_{r \in s} X_r$ in the augmentation ideal, indexed by a finite set of coordinates.
-/

/-- Squarefree augmentation monomial indexed by a set of coordinates. -/
noncomputable def mr_grid_mon (d : ℕ) (s : Finset (Fin d)) : mr_grid_alg d := ∏ r ∈ s, mr_grid_X d r
