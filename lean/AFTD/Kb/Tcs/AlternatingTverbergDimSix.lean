import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergSixOrDimFive
import AFTD.Kb.Tcs.AlternatingTverbergHellyTransfer
import AFTD.Kb.Tcs.AlternatingTverbergEvenRemainder
import AFTD.Kb.Tcs.AlternatingTverbergEvenStrict
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness
import AFTD.Kb.Tcs.AlternatingTverbergPolynomialSite
import AFTD.Kb.Tcs.AlternatingTverbergSixBlock7
import AFTD.Kb.Tcs.AlternatingTverbergFailureOfInsertion
import AFTD.Kb.Tcs.AlternatingTverbergPaddingFailure
import AFTD.Kb.Tcs.AlternatingTverbergToleranceUpperBound
import AFTD.Kb.Tcs.AlternatingTverbergTolerantMono
import AFTD.Kb.Tcs.AlternatingTverbergThresholdMem
import AFTD.Kb.Tcs.AlternatingTverbergInsertionIff
import AFTD.Kb.Tcs.AlternatingTverbergSiteByEndpoints
import AFTD.Kb.Tcs.AlternatingTverbergTolerant

/-!
# alternating_tverberg_dim_six

Topic: combinatorics   Node: 7a1ee86bdb0f

Provenance: original. Related work: OP-4489, arXiv:2612.40327, Question 1. Testing equality in the cyclic variation argument by transferring a separating test.

For every r≥2 and tolerance t in dimension six, the alternating threshold equals its value at zero tolerance plus rt.
-/

open scoped Fin.CommRing
set_option maxHeartbeats 3000000

/-- For every r≥2 and tolerance t in dimension six, the alternating threshold equals its value at zero tolerance plus rt. -/
theorem alternating_tverberg_dim_six {r : ℕ} (hr : 2 ≤ r) (t : ℕ) :
    alternating_tverberg_number 6 r t = alternating_tverberg_number 6 r 0 + r*t := by
  by_cases small : r ≤ 6
  · exact alternating_tverberg_six_or_dim_five (by decide) hr (Or.inl small) t
  apply alternating_tverberg_helly_transfer (m := 7) rfl (by decide) (by omega) t
  let F := alternating_tverberg_number 6 7 0 - 1
  have H : F ≤ 62 ∨ 66 < F := by
    have ev := alternating_tverberg_even_remainder (d := 6) (r := 7)
      (by decide) (by decide) (by decide)
    have st := alternating_tverberg_even_strict (d := 6) (r := 7)
      (by decide) (by decide) (by decide)
    change F/7 ≤ (F%7)*3 at ev
    change 3 ≤ F%7 → F/7 < (F%7)*3 at st
    omega
  rcases H with lo|hi
  · have base : alternating_tverberg_insertion_witness 6 6 53 :=
      alternating_tverberg_polynomial_site (by decide) (by decide) (by decide)
        alternating_tverberg_six_block_7
    have bad := alternating_tverberg_failure_of_insertion (by decide) base t
    have pad := alternating_tverberg_padding_failure (r := 7) (by omega)
      (by decide) (by decide) bad
    apply le_antisymm (alternating_tverberg_tolerance_upper_bound _ _ (by decide) (by decide) t)
    by_contra! contra
    apply pad
    apply alternating_tverberg_tolerant_mono _ _ _ _ _ _ (alternating_tverberg_threshold_mem
      (by decide : 2 ≤ 7) t)
    unfold F at lo
    omega
  · apply (alternating_tverberg_insertion_iff (d := 6) (r := 7) (by decide) (by decide)).mpr _ t
    apply alternating_tverberg_site_by_endpoints (m := 11) (by decide) (by decide)
      (show 6+1 ≤ F by omega) hi (by decide)
    intro h
    have le : alternating_tverberg_number 6 7 0 ≤ F :=
      Nat.sInf_le (s := {m | alternating_tverberg_tolerant 6 7 0 m}) h
    unfold F at hi le
    omega
