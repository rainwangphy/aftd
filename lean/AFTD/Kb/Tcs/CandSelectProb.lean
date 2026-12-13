import AFTD.Prelude
import AFTD.Kb.Tcs.RandomizedSecretaryRule
import AFTD.Kb.Tcs.StepStopProb

/-!
# cand_select_prob

Topic: online_algorithms   Node: 1af1b10f88ae

Provenance: formalization of a published result. Source: arXiv:2612.14669

The overall probability that candidate i is selected by a randomized secretary rule under uniform random arrival permutations of candidates with values v.
-/

/-- Probability that candidate i is selected by the randomized rule under uniform random arrival permutation. -/
noncomputable def cand_select_prob {n : ℕ} (rule : RandomizedSecretaryRule n)
    (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  (1 / (Nat.factorial n : ℝ)) *
    ∑ σ : Equiv.Perm (Fin n), step_stop_prob rule σ v (σ.symm i)
