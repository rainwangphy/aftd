import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindContentionFinitePoissonCertificate

/-!
# prior_blind_poisson_losses

Topic: online_algorithms   Node: be516d81df51

Provenance: helper lemma. Definition for OP-3532, proposed here using the moments in prior_blind_contention_finite_poisson_certificate (OP-3053).

The set of expected losses for OP-3532. A loss is the weighted average of max(0,h+1−k)/(h+1) over a finite list of nonnegative integer counts. Weights are positive real numbers and the average of binomial(h,j) equals k^j/j! for every integer 0 ≤ j < t. This includes normalization when t is positive. Counts may recur.
-/

def prior_blind_poisson_losses (t k : ℕ) : Set ℝ := {v | ∃ (n : ℕ) (a : Fin n → ℕ) (w : Fin n → ℝ), (∀ i, 0 < w i) ∧
    (∀ j : Fin t, (∑ i, w i * ((a i).choose j.val : ℝ)) = (k : ℝ)^j.val / j.val.factorial) ∧
    v = ∑ i, w i * (max 0 ((a i : ℝ)+1-k) / ((a i : ℝ)+1))}
