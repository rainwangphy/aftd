import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness
import AFTD.Kb.Tcs.AlternatingTverbergEvenPeriodCriterion
import AFTD.Kb.Tcs.AlternatingTverbergInsertionIff
import AFTD.Kb.Tcs.AlternatingTverbergToleranceUpperBound
import AFTD.Kb.Tcs.AlternatingTverbergThresholdMem
import AFTD.Kb.Tcs.AlternatingTverbergTolerantMono
import AFTD.Kb.Tcs.AlternatingTverbergFailureOfInsertion
import AFTD.Kb.Tcs.AlternatingTverbergRankStep
import AFTD.Kb.Tcs.AlternatingTverbergOddNotDvd
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# alternating_tverberg_seven_of_variation

Topic: combinatorics   Node: 36e9f5aae9cf

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Weighted variation route, state/campaigns/op_4489_tolerance_additivity/chambers.md.

Assume the seven-color variation bounds on failures without insertion witnesses and the compatible insertion blocks in even dimensions. Then exact tolerance increments hold for seven colors in every positive even dimension and in all dimensions at least 130.
-/

set_option maxHeartbeats 2000000

private theorem aftd_seven_odd_ratio (h : ℕ) (hh : 65 ≤ h) :
    5530*(2*h+1) + 3116 < 550*(7*(26*h/9)+14) := by
  by_contra! hle
  have hsmall : h ≤ 70 := by omega
  have hq : 3*h ≤ 26*h/9 + 8 := by omega
  omega

/-- Assume the seven-color variation bounds on failures without insertion witnesses and the compatible insertion blocks in even dimensions. Then exact tolerance increments hold for seven colors in every positive even dimension and in all dimensions at least 130. -/
theorem alternating_tverberg_seven_of_variation (hvar : ∀ d n : ℕ, 1 ≤ d → ¬ alternating_tverberg_tolerant d 7 0 n →
      ¬ alternating_tverberg_insertion_witness d 7 n →
      550*n ≤ 5530*d + 3116 ∧ (Even d → 7 ∣ n → 550*n ≤ 5530*d))
    (hblock : ∀ h : ℕ, 1 ≤ h →
      alternating_tverberg_insertion_witness (2*h) 7 (7*(26*h/9)+6)) :
    ∀ d : ℕ, 1 ≤ d → (Even d ∨ 130 ≤ d) → ∀ t : ℕ,
      alternating_tverberg_number d 7 t = alternating_tverberg_number d 7 0 + 7*t := by
  intro d hd hcase
  have hr : (2 : ℕ) ≤ 7 := by decide
  by_cases he : Even d
  · refine (alternating_tverberg_even_period_criterion he hd hr).mpr ?_
    intro q bad
    by_contra nosite
    have bound := (hvar d (7*q) hd bad nosite).2 he (dvd_mul_right 7 q)
    obtain ⟨h, hh⟩ := he
    have hd' : d = 2*h := by omega
    have hle : 7*q ≤ 7*(26*h/9)+6 := by omega
    apply nosite
    rw [hd']
    obtain ⟨l,p,f,L,b,site,c,hp,hq,hsep,hg,hs⟩ := hblock h (by omega)
    refine ⟨l,p,(Fin.castLEOrderEmb hle).trans f,L,b,site,c,hp,hq,hsep,?_,hs⟩
    exact fun k i hi => hg _ i hi
  have hbig : 130 ≤ d := hcase.resolve_left he
  obtain ⟨h, rfl⟩ := (Nat.even_or_odd d).resolve_left he
  intro t
  apply le_antisymm (alternating_tverberg_tolerance_upper_bound (2*h+1) 7 hd hr t)
  by_contra! hlow
  have hfailure := alternating_tverberg_failure_of_insertion hr (hblock h (by omega)) 0
  simp only [Nat.mul_zero, Nat.add_zero] at hfailure
  have lower : 7*(26*h/9)+6 < alternating_tverberg_number (2*h) 7 0 :=
    lt_of_not_ge fun hle => hfailure (alternating_tverberg_tolerant_mono _ _ _ _ _ hle
      (alternating_tverberg_threshold_mem hr 0))
  have step := alternating_tverberg_rank_step hr (2*h) t
  have nd := alternating_tverberg_odd_not_dvd (d := 2*h+1) ⟨h,rfl⟩ hr 0
  have ne : alternating_tverberg_number (2*h+1) 7 0 ≠ 7*(26*h/9)+14 := by
    intro eq
    exact nd ⟨26*h/9+2, by omega⟩
  let F := alternating_tverberg_number (2*h+1) 7 0 - 1
  have hlen : 7*(26*h/9)+14 ≤ F := by unfold F; omega
  have bad : ¬ alternating_tverberg_tolerant (2*h+1) 7 0 F := by
    intro ht
    have le : alternating_tverberg_number (2*h+1) 7 0 ≤ F :=
      Nat.sInf_le (s := {n | alternating_tverberg_tolerant (2*h+1) 7 0 n}) ht
    unfold F at hlen le
    omega
  have nosite : ¬ alternating_tverberg_insertion_witness (2*h+1) 7 F := by
    intro hw
    exact (ne_of_lt hlow) ((alternating_tverberg_insertion_iff hd hr).mpr hw t)
  have bound := (hvar (2*h+1) F hd bad nosite).1
  exact (aftd_seven_odd_ratio h (by omega)).not_ge ((Nat.mul_le_mul_left 550 hlen).trans bound)
