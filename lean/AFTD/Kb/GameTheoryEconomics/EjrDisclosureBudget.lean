import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrDisclosureFork
import AFTD.Kb.GameTheoryEconomics.EjrDisclosureSchedule

/-!
# ejr_disclosure_budget

Topic: social_choice   Node: c8b570bfc043

Provenance: original. Related work: OP-22, IN-3737. Deferred shared purchases for arXiv:2007.01795, Question 2. The integer-size question has full information. Compare the stronger efficiency condition of arXiv:2612.35194 and the hidden-label model of ejr_cycle_online_threshold. See experiments 97618 and 97639.

Use eleven voter types in order 0 to 10, with weights 180,180,220,190,210,190,220,179,149,21,51. Each candidate gives one hit to each endpoint of its pair. The cycle 01,12,23,34,45,56,60 has counts 1,2,1,2,2,1,2. Case true adds one candidate on each of 07,17,48. Case false instead adds one on each of (7,9),(8,10). Other counts are zero. The count vectors list the seven cycle edges in this order then the five optional pairs in this order. Pair mass is the sum of endpoint weights. A valid plan for a case and a real budget rate b is a coordinatewise nondecreasing function of real time into twelve natural counts. At all t at least zero the total purchase count is at most b times t and each count is at most both its capacity and t times its pair mass. Every pair needs at least one endpoint whose hits are at least the floor of t times the pair mass capped at the pair capacity. Every type needs at least the floor of t times its own weight capped at its total incident capacity. For any real b, there are two valid plans of rate b, one for each case and agreeing at all nonnegative times strictly before 1/359, if and only if b is at least 1795.
-/

open EJRDisclosureFork
theorem forkPoint (F : Bool → ℝ → Counts) (b : ℝ) (good : ∀ z, valid z b (F z))
    (z : Bool) (r : ℕ) (hr : 0 < r) :
    met z r (F z (1 / (r : ℝ))) ∧ (cost (F z (1 / (r : ℝ))) : ℝ) * r ≤ b := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  let x := F z (1 / (r : ℝ))
  obtain ⟨hc, hm, hp, _⟩ := (good z).2 (1 / (r : ℝ)) (by positivity)
  have clear (a : ℕ) (c : ℝ) (h : (a : ℝ) ≤ 1 / (r : ℝ) * c) : (a : ℝ) * r ≤ c := by
    rw [div_mul_eq_mul_div, one_mul] at h
    exact (le_div_iff₀ hr').mp h
  refine ⟨⟨fun i => (hm i).1, ?_, ?_⟩, clear _ _ hc⟩
  · intro i hi
    have h : x i * r ≤ mass i := by exact_mod_cast clear _ _ (hm i).2
    by_contra hne
    have h1 : 1 ≤ x i := Nat.one_le_iff_ne_zero.mpr hne
    exact hi.not_ge (le_trans (by simpa using Nat.mul_le_mul_right r h1) h)
  · intro i
    rcases hp i with h | h
    · exact le_trans (min_le_left _ _) h
    · refine le_trans (min_le_right _ _) ?_
      rw [div_mul_eq_mul_div, one_mul] at h
      have hh := (div_lt_iff₀ hr').mp h
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hr).mpr (by exact_mod_cast hh))

theorem forkEstimate (a d : ℕ) (b : ℝ)
    (hu : (a : ℝ) * 359 ≤ b) (hv : (d : ℝ) * 200 ≤ b)
    (hf : 1790 < 359 * a ∨ 1790 < 200 * d) : 1795 ≤ b := by
  rcases hf with h | h
  · have hx : 5 ≤ a := by omega
    have hh : (5 : ℝ) ≤ a := by exact_mod_cast hx
    linarith only [hu, hh]
  · have hx : 9 ≤ d := by omega
    have hh : (9 : ℝ) ≤ d := by exact_mod_cast hx
    linarith only [hv, hh]

theorem ejr_disclosure_budget (b : ℝ) :
    joint b ↔ 1795 ≤ b := by
  constructor
  · rintro ⟨F, good, same⟩
    have a := forkPoint F b good true 410 (by decide)
    have c := forkPoint F b good true 360 (by decide)
    have d := forkPoint F b good true 359 (by decide)
    have e := forkPoint F b good false 200 (by decide)
    norm_num only [Nat.cast_ofNat] at a c d e
    have cross : F true (1 / 360) ≤ F false (1 / 200) := by
      rw [same (1 / 360) (by norm_num) (by norm_num)]
      exact (good false).1 (by norm_num)
    have h1 : F true (1 / 410) ≤ F true (1 / 360) := (good true).1 (by norm_num)
    have h2 : F true (1 / 360) ≤ F true (1 / 359) := (good true).1 (by norm_num)
    exact forkEstimate _ _ _ d.2 e.2 (ejr_disclosure_fork _ _ _ _ h1 h2 cross a.1 c.1 d.1 e.1)
  · intro h
    obtain ⟨F, good, same, _⟩ := ejr_disclosure_schedule.2
    refine ⟨F, fun z => ⟨(good z).1, ?_⟩, same⟩
    intro t ht
    obtain ⟨hc, hrest⟩ := (good z).2 t ht
    exact ⟨hc.trans (mul_le_mul_of_nonneg_left h ht), hrest⟩
