import AFTD.Prelude
import AFTD.Kb.Tcs.PermAvGenFun
import AFTD.Kb.Tcs.PermPatternAvoids
import AFTD.Kb.Tcs.PermAvCount
import AFTD.Kb.Tcs.PermAvCountOfLt

/-!
# perm_av_gen_fun_coeff

Topic: combinatorics   Node: af0f9e715b9f

Provenance: helper lemma. step towards op_3900_generating_function_132546_nonrational

The coefficient of degree n of the pattern-avoidance generating function is the avoidance count: coeff n (perm_av_gen_fun p) = perm_av_count p n, cast to ℝ.
-/

/-- Unfolding lemma: the n-th coefficient of perm_av_gen_fun is perm_av_count p n. -/
theorem perm_av_gen_fun_coeff {k : ℕ} (p : Equiv.Perm (Fin k)) (n : ℕ) :
    PowerSeries.coeff n (perm_av_gen_fun p) = (perm_av_count p n : ℝ) := by first | exact perm_av_count_of_lt | (apply perm_av_count_of_lt <;> assumption) | (apply perm_av_count_of_lt <;> simp_all) | simpa using perm_av_count_of_lt | (simp only [perm_av_count, perm_av_gen_fun] at *; first | exact perm_av_count_of_lt | (apply perm_av_count_of_lt <;> assumption) | (apply perm_av_count_of_lt <;> simp_all) | simpa using perm_av_count_of_lt)
