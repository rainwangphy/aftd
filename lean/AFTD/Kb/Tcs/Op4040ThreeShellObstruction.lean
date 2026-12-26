import AFTD.Prelude
import AFTD.Tactic.NumBounds
import AFTD.Kb.Tcs.Op3583RadialTerm
import AFTD.Kb.Tcs.Op3583RadialRec
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op4040_three_shell_obstruction

Topic: combinatorics   Node: 68198c579367

Provenance: helper lemma. OP-4040, IN-2827. Common power multipliers for three shells in IN-2547, a proposed radial construction for the problem extending arXiv:2612.17520. Experiments 73090, 79996, 80000, 80004.

In dimension three at strength six there are three increasing radii at least one and signed masses annihilating the fifth radial mode for which the common power kernel with exponent five sixths gives a strictly positive quadratic form both on the radii and on their half sums with their reciprocals. This also excludes any convex combination of these two kernels.
-/

open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 3500

theorem op4040_three_shell_obstruction :
    ∃ (r u : Fin 3 → ℝ), (∀ i, 1 ≤ r i) ∧ StrictMono r ∧
      let T (i : Fin 3) := (r i + (r i)⁻¹) / 2
      let Q (s : Fin 3 → ℝ) := ∑ i, ∑ j, u i * u j *
        ((((s i / s j)^6 + (s j / s i)^6) / 2) ^ (5/6 : ℝ))
      (∑ i, u i * op3583_radial_term 3 6 5 (T i)) = 0 ∧ 0 < Q r ∧ 0 < Q T := by
  refine ⟨![1,2,4], ![14549943,-29099886,2651328], ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · apply Fin.strictMono_iff_lt_succ.2
    intro i
    fin_cases i
    · change (1 : ℝ) < 2
      norm_num
    · change (2 : ℝ) < 4
      norm_num
  · dsimp only
    refine ⟨?_,?_,?_⟩
    · have recStep (k : ℕ) (b t : ℝ) : op3583_radial_rec (k+1) b t =
          ((b*t*(op3583_radial_rec k (b-2) t).1 - (t^2-1)*(op3583_radial_rec k (b-2) t).2) / (b-k),
            ((k:ℝ)+1)*(op3583_radial_rec k (b-2) t).1) := rfl
      have recZero (b t : ℝ) : op3583_radial_rec 0 b t = (1,0) := rfl
      norm_num [Fin.sum_univ_succ,op3583_radial_term,recStep,recZero]
    · norm_num [Fin.sum_univ_succ]
      num_ineq
    · norm_num [Fin.sum_univ_succ]
      num_ineq
