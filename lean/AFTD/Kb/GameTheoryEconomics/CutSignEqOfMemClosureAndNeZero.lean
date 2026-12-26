import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CutSignOfMemClosure
import AFTD.Kb.GameTheoryEconomics.StraightLine
import AFTD.Kb.GameTheoryEconomics.StraightCutOpenCell

/-!
# cut_sign_eq_of_mem_closure_and_ne_zero

Topic: fair_division   Node: e102de33da4e

Provenance: helper lemma. step towards planar_necklace_k_sub_one_cuts

If p lies in the closure of open cell s and (L j).cut p is strictly positive (resp. negative), then s j must be true (resp. false).
-/

/-- A point in the closure of an open cell not lying on line j has its j-th sign bit uniquely determined. -/
theorem cut_sign_eq_of_mem_closure_and_ne_zero {m : ℕ} (L : Fin m → StraightLine) (s : Fin m → Bool) (p : ℝ × ℝ)
    (hp : p ∈ closure (straight_cut_open_cell L s)) (j : Fin m) :
    (0 < (L j).cut p → s j = true) ∧ ((L j).cut p < 0 → s j = false) := by
  have h := cut_sign_of_mem_closure L s p hp j
  constructor
  · intro hpos
    cases hs : s j
    · exfalso
      have := h.2 hs
      linarith
    · rfl
  · intro hneg
    cases hs : s j
    · rfl
    · exfalso
      have := h.1 hs
      linarith
