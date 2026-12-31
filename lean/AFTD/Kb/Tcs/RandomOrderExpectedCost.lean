import AFTD.Prelude
import AFTD.Kb.Tcs.RandomizedOnlineSortingPolicy
import AFTD.Kb.Tcs.OnlineSortingCost

/-!
# random_order_expected_cost

Topic: online_algorithms   Node: 4f3008f7a66e

Provenance: original. Related work: arXiv:2610.15438, Section 1.1

For a policy R : RandomizedOnlineSortingPolicy n m and an input sequence x : Fin n → ℝ, random_order_expected_cost R x is the expected cost over random outcomes ω of R (weighted by R.prob ω) and over uniform random permutations π of Fin n (divided by n!) of online_sorting_cost (x ∘ π) (R.placement ω (x ∘ π)).
-/

/-- The expected cost of a randomized online sorting policy on an input multiset x under uniform random arrival order. -/
noncomputable def random_order_expected_cost {n m : ℕ} (R : RandomizedOnlineSortingPolicy n m) (x : Fin n → ℝ) : ℝ := letI : Fintype R.Ω := R.instFintype; ∑ ω, R.prob ω * ((∑ π : Equiv.Perm (Fin n), online_sorting_cost (x ∘ π) (R.placement ω (x ∘ π))) / (n.factorial : ℝ))
