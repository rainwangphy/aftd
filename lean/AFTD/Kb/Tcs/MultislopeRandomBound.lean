import AFTD.Prelude
import AFTD.Kb.Tcs.MultislopeScheduleCost
import AFTD.Kb.Tcs.MultislopeOfflineCost

/-!
# multislope_random_bound

Topic: online_algorithms   Node: e26d6559e4c1

Provenance: original. Related work: Tylor Meng, arXiv:2612.13287, §7, Randomized algorithms. https://arxiv.org/pdf/2612.13287#page=25 This is a finite certificate formulation of the rate question. The exponent and certificates are proposed here.

For natural n, real sequences b,l and a real R, there exist a natural k, real weights w on Fin k and schedules t indexed by Fin k (each a real sequence on the naturals), with every weight nonnegative and their sum 1. For every real T>0 the sum over a in Fin k of w(a) times multislope_schedule_cost n b l (t a) T is at most R times multislope_offline_cost n b l T. There are no further restrictions on the schedules or parameters.
-/

def multislope_random_bound (n : ℕ) (b l : ℕ → ℝ) (R : ℝ) : Prop := ∃ (k : ℕ) (w : Fin k → ℝ) (t : Fin k → ℕ → ℝ),
    (∀ a, 0 ≤ w a) ∧ (∑ a, w a) = 1 ∧
    ∀ T : ℝ, 0 < T →
      (∑ a, w a * multislope_schedule_cost n b l (t a) T) ≤
        R * multislope_offline_cost n b l T
