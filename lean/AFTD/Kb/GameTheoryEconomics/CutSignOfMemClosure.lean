import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.StraightCutOpenCell
import AFTD.Kb.GameTheoryEconomics.StraightLine

/-!
# cut_sign_of_mem_closure

Topic: fair_division   Node: f57e6a720731

Provenance: helper lemma. step towards planar_necklace_k_sub_one_cuts

If a plane point p belongs to the closure of the open cell defined by lines L with signs s, then for each line j, (L j).cut p ≥ 0 if s j = true, and (L j).cut p ≤ 0 if s j = false.
-/

/-- A point in the closure of an open sign cell lies on the weak side of each cut line. -/
theorem cut_sign_of_mem_closure {m : ℕ} (L : Fin m → StraightLine) (s : Fin m → Bool) (p : ℝ × ℝ)
    (hp : p ∈ closure (straight_cut_open_cell L s)) (j : Fin m) :
    (s j = true → 0 ≤ (L j).cut p) ∧ (s j = false → (L j).cut p ≤ 0) := by
  constructor
  · intro h
    apply closure_minimal (t := {q | 0 ≤ (L j).cut q}) _ (isClosed_le continuous_const (L j).cut.continuous_of_finiteDimensional) hp
    intro q hq
    exact le_of_lt (by simpa [h] using hq j)
  · intro h
    apply closure_minimal (t := {q | (L j).cut q ≤ 0}) _ (isClosed_le (L j).cut.continuous_of_finiteDimensional continuous_const) hp
    intro q hq
    exact le_of_lt (by simpa [h] using hq j)
