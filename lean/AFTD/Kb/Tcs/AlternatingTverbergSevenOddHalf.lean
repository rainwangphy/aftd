import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergEvenRemainder
import AFTD.Kb.Tcs.AlternatingTverbergEvenStrict
import AFTD.Kb.Tcs.AlternatingTverbergFailureOfInsertion
import AFTD.Kb.Tcs.AlternatingTverbergToleranceUpperBound
import AFTD.Kb.Tcs.AlternatingTverbergInsertionIff
import AFTD.Kb.Tcs.AlternatingTverbergTolerantMono
import AFTD.Kb.Tcs.AlternatingTverbergThresholdMem
import AFTD.Kb.Tcs.AlternatingTverbergSiteByEndpoints
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness
import AFTD.Kb.Tcs.AlternatingTverbergTolerant

/-!
# alternating_tverberg_seven_odd_half

Topic: combinatorics   Node: 264d03d7dc6d

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Extension of the dimension-six reduction.

In dimension 4k+2 with seven colors, an insertion witness of length 42k+20 suffices for additivity at all tolerances.
-/

set_option maxHeartbeats 3000000

/-- In dimension 4k+2 with seven colors, an insertion witness of length 42k+20 suffices for additivity at all tolerances. -/
theorem alternating_tverberg_seven_odd_half (k : ℕ)
    (h : alternating_tverberg_insertion_witness (4*k+2) 7 (42*k+20)) (t : ℕ) :
    alternating_tverberg_number (4*k+2) 7 t =
      alternating_tverberg_number (4*k+2) 7 0 + 7*t := by
  have hd : Even (4*k+2) := ⟨2*k+1,by omega⟩
  let F := alternating_tverberg_number (4*k+2) 7 0 - 1
  have H : F ≤ 42*k+20 ∨ 42*k+24 < F := by
    have ev := alternating_tverberg_even_remainder (r:=7) hd (by omega) (by decide)
    have st := alternating_tverberg_even_strict (r:=7) hd (by omega) (by decide)
    change F/7 ≤ (F%7)*((4*k+2)/2) at ev
    change 3 ≤ F%7 → F/7 < (F%7)*((4*k+2)/2) at st
    by_contra! hh
    have hle : F%7 ≤ 3 := by omega
    rcases eq_or_lt_of_le hle with he|hl
    · specialize st (by omega)
      rw [he] at st
      omega
    · have := ev.trans (Nat.mul_le_mul_right _ (show F%7 ≤ 2 by omega))
      omega
  rcases H with lo|hi
  · have bad := alternating_tverberg_failure_of_insertion (by decide) h t
    apply le_antisymm (alternating_tverberg_tolerance_upper_bound _ _ (by omega) (by decide) t)
    by_contra! contra
    apply bad
    apply alternating_tverberg_tolerant_mono _ _ _ _ _ _ (alternating_tverberg_threshold_mem
      (by decide : 2 ≤ 7) t)
    unfold F at lo
    omega
  · apply (alternating_tverberg_insertion_iff (d := 4*k+2) (r := 7) (by omega) (by decide)).mpr _ t
    apply alternating_tverberg_site_by_endpoints (m := 7*k+4) (by omega) (by decide)
      (show 4*k+2+1 ≤ F by omega) (by omega) (by omega)
    intro hh
    have le : alternating_tverberg_number (4*k+2) 7 0 ≤ F :=
      Nat.sInf_le (s := {m | alternating_tverberg_tolerant (4*k+2) 7 0 m}) hh
    unfold F at hi le
    omega
