import AFTD.Prelude
import AFTD.Kb.Tcs.RandomizedSecretaryRule

/-!
# step_stop_prob

Topic: online_algorithms   Node: 3e32ddffd237

Provenance: formalization of a published result. Source: arXiv:2612.14669

The probability that a randomized secretary rule stops at step t when candidates arrive according to permutation σ with values v, given by the probability of not stopping prior to step t multiplied by the stopping probability at step t.
-/

/-- Probability of stopping at arrival step t under permutation σ and values v. -/
def step_stop_prob {n : ℕ} (rule : RandomizedSecretaryRule n)
    (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (t : Fin n) : ℝ :=
  let x : Fin n → Fin n × ℝ := fun s => (σ s, v (σ s))
  let hist : Fin n → List (Fin n × ℝ) := fun m =>
    (List.finRange (m.val + 1)).map fun s =>
      x ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt m.isLt)⟩
  (∏ s ∈ Finset.filter (· < t) Finset.univ, (1 - rule.stop_prob (hist s))) *
    rule.stop_prob (hist t)
