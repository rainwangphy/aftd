import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic

/-!
# stern_diatomic_double_pair

Topic: elementary_number_theory   Node: 74ad9e777d64

Provenance: helper lemma. arXiv:2612.26228 §5.1, Conjecture 5.2 (OP-3911). Auxiliary lemma for the dyadic shifts.

Both recurrences for the diatomic sequence hold for every natural m, including zero.
-/

theorem stern_diatomic_double_pair (m : ℕ) :
    sternDiatomic (2*m) = sternDiatomic m ∧
    sternDiatomic (2*m+1) = sternDiatomic m + sternDiatomic (m+1) := by
  cases m with
  | zero => norm_num [show sternDiatomic 0 = 0 by rw [sternDiatomic]]
  | succ m =>
    rw [show 2*(m+1)=2*m+2 by omega, show 2*m+2+1=2*m+1+2 by omega]
    constructor
    · rw [sternDiatomic, dif_pos (by omega)]
      dsimp only
      rw [show (2*m+2)/2=m+1 by omega]
    · rw [sternDiatomic, dif_neg (by omega)]
      dsimp only
      rw [show (2*m+1+2)/2=m+1 by omega]
