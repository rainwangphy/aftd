import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelCovers
import AFTD.Kb.Tcs.PinwheelTriplingExactLifetime
import AFTD.Kb.Tcs.PinwheelTriplingPositive
import AFTD.Kb.Tcs.PinwheelTriplingRatioUnbounded
import AFTD.Kb.Tcs.PinwheelTriplingPeriods

/-!
# not_pinwheel_critical_horizon_bounded

Topic: combinatorics   Node: 05bdbc668e92

Provenance: original. Related work: refutes `pinwheel_critical_horizon_bounded`

The statement `pinwheel_critical_horizon_bounded` is false: The statement is false. There is a family with k=4+r agents whose maximal coverable horizon is L_r=6*3^r while the instance admits no infinite (hence no bi-infinite) covering schedule. Since L_r/2^k = (6*3^r)/2^(4+r) = (3/8)*(3/2)^r is unbounded, for every candidate C there is an r with pinwheel_covers a_r (C*2^(4+r)), yet no f:Z->Fin(4+r) satisfies the separation conditions.

Construction: a_0=(3,5,6,6), and a_{r+1} is a_r with one new agent of period L_r+1, where L_r=6*3^r. Thus the periods are (3,5,6,6,7,19,55,163,...). Concrete valid schedules and exact lifetimes were verified computationally through r=11 (15 agents), e.g. L_0=6, L_1=18, L_2=54, L_3=162, ... The maxima are certified for all r by a finite boundary-relation recurrence on the 200 rest states (cooldown vectors after one idle tick) of the original four agents: with relations R_j for deficit j in {0,1,2} (blocks of length L_r-j followed by one idle tick), the next level is Y_j = union_{h=1}^{j+1} X_h o X_0 o X_{j+2-h}, where X_3 is universal for an over-approximation (upper) or empty for a construction (lower). For (3,5,6,6), the upper recurrence stabilizes at stage 2 (row-size totals [144,372,9668]) and every iterate satisfies R_0 o R_0 = empty; the lower recurrence decodes literal schedules of lengths 6*3^r-j for all r. Analysis of any run in a_{r+1} split at uses of the newest agent (period L_r+1) then shows: at most two uses; between uses there are exactly L_r old-agent slots; two consecutive length-L_r blocks are impossible because R_0 o R_0 = empty; hence the maximal horizon triples, L_{r+1}=3L_r, and every run has length at most 3L_r. In particular the instance cannot admit an infinite one-sided schedule, and restriction to nonnegative times shows it cannot admit a bi-infinite schedule either.

Evidence: experiments 95550, 95551, 95552, 95553 and memory records #95312, #95424, #95426 (exact cooldown searches and decoder verifying schedules to 15 agents; fixed-point boundary relations). The formal Lean proof of the all-r semantic containment/decoder is the remaining missing piece; the negation is therefore queued rather than verified here.
-/

theorem not_pinwheel_critical_horizon_bounded : ¬ (∃ C : ℕ, 0 < C ∧ ∀ (k : ℕ), 0 < k → ∀ a : Fin k → ℕ,
      (∀ i, 0 < a i) → pinwheel_covers a (C * 2 ^ k) →
      ∃ f : ℤ → Fin k, ∀ t u : ℤ, t < u → f t = f u → (a (f t) : ℤ) ≤ u - t) := by
  rintro ⟨C,_,works⟩
  obtain ⟨r,large⟩ := pinwheel_tripling_ratio_unbounded C
  obtain ⟨f,ok⟩ := works (4+r) (by omega) (pinwheel_tripling_periods r)
    (pinwheel_tripling_positive r) ((pinwheel_tripling_exact_lifetime r _).mpr large)
  have cover : pinwheel_covers (pinwheel_tripling_periods r) (6*3^r + 1) := by
    refine ⟨fun i => f (i.val : ℤ),?_⟩
    intro i j ij eq
    have lt : i.val < j.val := ij
    have step := ok i.val j.val (by omega) eq
    change pinwheel_tripling_periods r (f i.val) ≤ j.val - i.val
    omega
  exact Nat.not_succ_le_self _ ((pinwheel_tripling_exact_lifetime r _).mp cover)
