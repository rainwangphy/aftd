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
import AFTD.Kb.Tcs.AlternatingTverbergSixOrDimFive
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# alternating_tverberg_seven_of_phase

Topic: combinatorics   Node: 31af853536f8

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Weighted variation route, state/campaigns/op_4489_tolerance_additivity/chambers.md.

For seven colors the compatible insertion blocks, the full-period bound and the odd endpoint bound imply exact tolerance increments outside the twelve dimensions 7, 9, 11, 13, 21, 23, 25, 27, 39, 41, 43 and 57.
-/

set_option maxHeartbeats 3400000

private theorem aftd_seven_odd_phase (h : ℕ) (hh : 3 ≤ h)
    (hexc : 2*h+1 ∉ [7,9,11,13,21,23,25,27,39,41,43,57])
    (hcost : 2786*(26*h/9+2) ≤ 3997*(2*h+1)+986) : False := by
  have hsmall : h ≤ 34 := by omega
  have hq : 3*h ≤ 26*h/9+4 := by omega
  have hmax : h ≤ 28 := by omega
  interval_cases h <;> first | (solve | norm_num [List.mem_cons] at hexc) | norm_num at hcost

/-- For seven colors the compatible insertion blocks, the full-period bound and the odd endpoint bound imply exact tolerance increments outside the twelve dimensions 7, 9, 11, 13, 21, 23, 25, 27, 39, 41, 43 and 57. -/
theorem alternating_tverberg_seven_of_phase
    (hvar : ∀ d q : ℕ, 1 ≤ d → Even d →
      ¬ alternating_tverberg_tolerant d 7 0 (7*q) →
      ¬ alternating_tverberg_insertion_witness d 7 (7*q) →
      398*q ≤ 571*d)
    (hphase : ∀ d : ℕ, Odd d →
      ¬ alternating_tverberg_insertion_witness d 7 (alternating_tverberg_number d 7 0 - 1) →
      2786*((alternating_tverberg_number d 7 0 - 1)/7) ≤ 3997*d+986)
    (hblock : ∀ h : ℕ, 1 ≤ h →
      alternating_tverberg_insertion_witness (2*h) 7 (7*(26*h/9)+6)) :
    ∀ d : ℕ, 1 ≤ d → d ∉ [7,9,11,13,21,23,25,27,39,41,43,57] → ∀ t : ℕ,
      alternating_tverberg_number d 7 t = alternating_tverberg_number d 7 0 + 7*t := by
  intro d hd hcase
  have hr : (2 : ℕ) ≤ 7 := by decide
  by_cases he : Even d
  · refine (alternating_tverberg_even_period_criterion he hd hr).mpr ?_
    intro q bad
    by_contra nosite
    have bound := hvar d q hd he bad nosite
    obtain ⟨h, hh⟩ := he
    have hd' : d = 2*h := by omega
    have hle : 7*q ≤ 7*(26*h/9)+6 := by omega
    apply nosite
    rw [hd']
    obtain ⟨l,p,f,L,b,site,c,hp,hq,hsep,hg,hs⟩ := hblock h (by omega)
    refine ⟨l,p,(Fin.castLEOrderEmb hle).trans f,L,b,site,c,hp,hq,hsep,?_,hs⟩
    exact fun k i hi => hg _ i hi
  by_cases hsmall : d ≤ 5
  · exact alternating_tverberg_six_or_dim_five hd hr (Or.inr hsmall)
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
  have nosite : ¬ alternating_tverberg_insertion_witness (2*h+1) 7 F := by
    intro hw
    exact (ne_of_lt hlow) ((alternating_tverberg_insertion_iff hd hr).mpr hw t)
  have hp := hphase _ ⟨h,rfl⟩ nosite
  change 2786*(F/7) ≤ 3997*(2*h+1)+986 at hp
  refine aftd_seven_odd_phase h (by omega) hcase
    ((Nat.mul_le_mul_left 2786 (show 26*h/9+2 ≤ F/7 by omega)).trans hp)
