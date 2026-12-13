import AFTD.Prelude
import AFTD.Kb.Tcs.ShortlistAdvice
import AFTD.Kb.Tcs.RandomizedSecretaryRule

/-!
# ShortlistRuleFamily

Topic: online_algorithms   Node: 8d72e141c5ad

Provenance: formalization of a published result. Source: arXiv:2612.14669

For shortlist size ℓ : ℕ, ShortlistRuleFamily ℓ is the type of families of randomized secretary rules, assigning to each candidate count n : ℕ with ℓ + 1 ≤ n and each advice adv : ShortlistAdvice n ℓ a randomized secretary rule RandomizedSecretaryRule n.
-/

/-- A family of randomized secretary rules for shortlist size ℓ indexed by candidate count n and advice. -/
def ShortlistRuleFamily (ℓ : ℕ) : Type :=
  (n : ℕ) → (ℓ + 1 ≤ n) → ShortlistAdvice n ℓ → RandomizedSecretaryRule n
