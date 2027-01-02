import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsAlphaMmsChores
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.ChoreMaximinShare
import AFTD.Kb.GameTheoryEconomics.IsOneOutOfDMmsChores
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# is_one_out_of_d_mms_chores_iff_is_alpha_mms_chores_one

Topic: fair_division   Node: 9c0dcb28fd0a

Provenance: helper lemma. folklore

An allocation σ of m chores among n agents satisfies 1-out-of-n MMS (is_one_out_of_d_mms_chores n c σ) if and only if it satisfies 1-MMS (is_alpha_mms_chores 1 c σ).
-/

/-- 1-out-of-n MMS for chores is equivalent to 1-MMS. -/
theorem is_one_out_of_d_mms_chores_iff_is_alpha_mms_chores_one {m n : ℕ}
    (c : Fin n → Fin m → ℝ) (σ : Fin m → Fin n) :
    is_one_out_of_d_mms_chores n c σ ↔ is_alpha_mms_chores 1 c σ := by
  unfold is_one_out_of_d_mms_chores is_alpha_mms_chores
  simp only [one_mul]
