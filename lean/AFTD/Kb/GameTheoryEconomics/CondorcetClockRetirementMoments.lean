import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementDistribution
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression

/-!
# condorcet_clock_retirement_moments

Topic: social_choice   Node: 5cef1f42f365

Provenance: helper lemma. OP-4157, IN-2737. Retirement times for condorcet_clock_private_drift. See state/campaigns/condorcet_four_tools/clock_duration.md, experiments 77774, 77793, 77798, 77801 and 77804.

For the random retirement time normalized by the observation time the first moment is the matched activation. The probability of remaining live is the normalized endpoint readiness. The expected product of duration and remaining duration lies between zero and the difference of those two endpoint parameters and satisfies every tangent bound from the conditional second moment.
-/

namespace ClockExit
noncomputable section
open ClockPrivate Finset
def stamp (h : ℝ) (n m : ℕ) := 1 - (atom h m).a n
def ratio (h : ℝ) (n m : ℕ) := stamp h n m / (1-(1-h)^n)
def indicator (n m : ℕ) : ℝ := if n < m then 1 else 0
def bendMass (h : ℝ) (n m : ℕ) := ratio h n m * (1-ratio h n m)

lemma ratio_box {h : ℝ} (hp : 0 < h) (hs : h < 1) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    0 ≤ ratio h n m ∧ ratio h n m ≤ 1 ∧ 0 ≤ bendMass h n m ∧
      bendMass h n m ≤ ratio h n m - indicator n m := by
  have lo := sub_pos.mpr hs
  have hi : 1-h < 1 := by linarith
  have p := sub_pos.mpr (pow_lt_one₀ lo.le hi hn.ne')
  have a : 0 ≤ ratio h n m :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ lo.le hi.le (n := min n m))) p.le
  have b : ratio h n m ≤ 1 := by
    rw [ratio,div_le_iff₀ p,one_mul,stamp]
    exact sub_le_sub_left (pow_le_pow_of_le_one lo.le hi.le (min_le_left _ _)) _
  refine ⟨a,b,mul_nonneg a (sub_nonneg.mpr b),?_⟩
  by_cases e : n < m
  · have u : ratio h n m = 1 := by
      simp only [ratio,stamp,atom,min_eq_left e.le,div_self p.ne']
    simp [bendMass,u,indicator,e]
  · simp only [indicator,if_neg e,sub_zero,bendMass]
    linarith only [sq_nonneg (ratio h n m)]

end
end ClockExit
open ClockExit ClockPrivate Finset
set_option maxHeartbeats 5000000

theorem condorcet_clock_retirement_moments
    (h : ℝ) (hp : 0 < h) (hs : h < 1) (n : ℕ) (hn : 0 < n)
    (s : Stream) (w : ℕ → ℝ) (p : Law h n s w) :
    let A := (1-s.a n)/(1-(1-h)^n)
    let V := (s.a n-s.b n)/(1-h)^n
    mean n w (ratio h n) = A ∧ mean n w (indicator n) = V ∧
    0 ≤ mean n w (bendMass h n) ∧ mean n w (bendMass h n) ≤ A-V ∧
    ∀ t : ℝ, mean n w (bendMass h n) ≤ t^2 + (1-2*t)*A - (1-t)^2*V := by
  have am : mean n w (ratio h n) = (1-s.a n)/(1-(1-h)^n) := by
    simp only [ratio,stamp,mean,← mul_div_assoc,← sum_div,mul_sub,mul_one,sum_sub_distrib,
      p.mass,show ∑ m ∈ range (n+2), w m * (atom h m).a n = s.a n from p.surv n le_rfl]
  have vm : mean n w (indicator n) = (s.a n-s.b n)/(1-h)^n := by
    rw [eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr (ne_of_gt hs))),mul_comm,← mean_smul,
      ← p.surv n le_rfl,← p.off n le_rfl,← mean_minus]
    unfold mean
    refine sum_congr rfl fun m _ => ?_
    by_cases e : n < m
    · simp [atom,indicator,e,min_eq_left e.le,not_le.mpr e]
    · simp [atom,indicator,e,not_lt.mp e]
  have boxm := fun m => ratio_box hp hs hn m
  dsimp only
  refine ⟨am,vm,?_,?_,?_⟩
  · exact sum_nonneg fun m hm => mul_nonneg (p.pos m (mem_range.mp hm)) (boxm m).2.2.1
  · rw [← am,← vm,← mean_minus]
    exact mean_mono p fun m _ => (boxm m).2.2.2
  · intro t
    have q (m : ℕ) : bendMass h n m ≤ t^2 + (1-2*t)*ratio h n m - (1-t)^2*indicator n m := by
      by_cases e : n < m
      · have wpos : 0 < 1-(1-h)^n := sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr hs.le)
          (show 1-h < 1 by linarith) hn.ne')
        have a : ratio h n m = 1 := by
          simp only [ratio,stamp,atom,min_eq_left e.le,div_self wpos.ne']
        simp only [bendMass,a,indicator,if_pos e]
        linarith
      · simp only [bendMass,indicator,if_neg e,mul_zero,sub_zero]
        linarith only [sq_nonneg (ratio h n m-t)]
    have u := mean_mono p (f := bendMass h n)
      (g := fun m => t^2 + (1-2*t)*ratio h n m - (1-t)^2*indicator n m) (fun m _ => q m)
    rw [mean_minus,mean_plus,mean_smul,mean_smul,const_mean p.mass,am,vm] at u
    exact u
