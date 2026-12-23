import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchNeighbors
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1PairLottery
import AFTD.Kb.GameTheoryEconomics.AllocationDist

/-!
# ordinal_ef1_batch_rule

Topic: fair_division   Node: 47e8b9ff77ef

Provenance: helper lemma. OP-4259, IN-2620. The lottery variant proposed here uses the owner-change distance of arXiv:2612.18859 §2. Theorem 3 there studies repairs of deterministic allocations. Here both laws are prescribed and each pair of rankings can have its own coupling.

A rule prescribes a valid pair-splitting lottery for each common ranking. At budget h it achieves bound r if for each neighboring pair there exists a nonnegative joint mass matrix with those two prescribed marginals whose expected number of changes of owner is at most r.
-/

def ordinal_ef1_batch_rule {m : ℕ} (h : ℕ) (r : ℝ)
    (μ : Equiv.Perm (Fin m) → (Fin m → Fin 2) → ℝ) : Prop :=
  (∀ π, ordinal_ef1_pair_lottery π (μ π)) ∧
  ∀ π σ, ordinal_ef1_batch_neighbors h π σ →
    ∃ γ : (Fin m → Fin 2) → (Fin m → Fin 2) → ℝ,
      (∀ a b, 0 ≤ γ a b) ∧ (∀ a, ∑ b, γ a b = μ π a) ∧
      (∀ b, ∑ a, γ a b = μ σ b) ∧
      (∑ a, ∑ b, γ a b * (allocation_dist a b : ℝ)) ≤ r
