import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergInsertionIff
import AFTD.Kb.Tcs.AlternatingTverbergHellyTransfer
import AFTD.Kb.Tcs.AlternatingTverbergPaddingFailure
import AFTD.Kb.Tcs.AlternatingTverbergThresholdMem
import AFTD.Kb.Tcs.AlternatingTverbergTolerantMono
import AFTD.Kb.Tcs.AlternatingTverbergToleranceUpperBound
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergTolerant

/-!
# alternating_tverberg_of_primitive_sites

Topic: combinatorics   Node: f70f5d54d9dc

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. The padding bound is motivated by Lemma 1, and the insertion point by equation (3).

If the extremal ambient insertion witness exists whenever the threshold strictly improves on all shorter families padded from length at least d+1, for 2 ≤ r ≤ d+1, then the tolerance additivity formula holds in every dimension d ≥ 1 and for all r ≥ 2.
-/

set_option maxHeartbeats 1200000

/-- If the extremal ambient insertion witness exists whenever the threshold strictly improves on all shorter families padded from length at least d+1, for 2 ≤ r ≤ d+1, then the tolerance additivity formula holds in every dimension d ≥ 1 and for all r ≥ 2. -/
theorem alternating_tverberg_of_primitive_sites
    (hsite : ∀ d r : ℕ, 1 ≤ d → 2 ≤ r → r ≤ d+1 →
      (∀ m : ℕ, 2 ≤ m → m < r → d+1 < alternating_tverberg_number d m 0 →
        alternating_tverberg_number d m 0 +
          ((alternating_tverberg_number d m 0 - 1)/m + 1)*(r-m) <
            alternating_tverberg_number d r 0) →
      alternating_tverberg_insertion_witness d r (alternating_tverberg_number d r 0 - 1)) :
    ∀ d r : ℕ, 1 ≤ d → 2 ≤ r → ∀ t : ℕ,
      alternating_tverberg_number d r t = alternating_tverberg_number d r 0 + r*t := by
  intro d r hd
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr t
    by_cases hrd : r ≤ d+1
    · by_cases hnew : ∀ m : ℕ, 2 ≤ m → m < r → d+1 < alternating_tverberg_number d m 0 →
          alternating_tverberg_number d m 0 +
            ((alternating_tverberg_number d m 0 - 1)/m + 1)*(r-m) <
              alternating_tverberg_number d r 0
      · exact (alternating_tverberg_insertion_iff hd hr).mpr (hsite d r hd hr hrd hnew) t
      push Not at hnew
      obtain ⟨m,hm,hmr,hbase,hcmp⟩ := hnew
      let M := alternating_tverberg_number d m t
      have he : M = alternating_tverberg_number d m 0 + m*t := ih m hmr hm t
      have hM : d+1 < M := by omega
      have bad : ¬ alternating_tverberg_tolerant d m t (M-1) := by
        intro h
        have : M ≤ M-1 := Nat.sInf_le (s := { n | alternating_tverberg_tolerant d m t n }) h
        omega
      have hfail := alternating_tverberg_padding_failure (by omega : d+1 ≤ M-1) hm hmr.le bad
      apply le_antisymm (alternating_tverberg_tolerance_upper_bound d r hd hr t)
      have he' : M + ((M-1)/m + 1)*(r-m) =
          alternating_tverberg_number d m 0 +
          ((alternating_tverberg_number d m 0 - 1)/m + 1)*(r-m) + r*t := by
        rw [show M-1 = alternating_tverberg_number d m 0 - 1 + m*t by omega,
            Nat.add_mul_div_left _ _ (by omega : 0 < m), he]
        have he'' : r*t = m*t + t*(r-m) := by
          rw [Nat.mul_comm t, ← Nat.add_mul, Nat.add_sub_of_le hmr.le]
        rw [he'']
        ring
      by_contra! hl
      exact hfail (alternating_tverberg_tolerant_mono d r t _ _ (by omega)
        (alternating_tverberg_threshold_mem hr t))
    · exact alternating_tverberg_helly_transfer rfl (by omega) (by omega) t
        (ih (d+1) (by omega) (by omega) t)
