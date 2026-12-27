import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# allocation_is_efc

Topic: fair_division   Node: 14cf0b1fb683

Provenance: formalization of a published result. Source: arXiv:1709.02564, EFc definition on p. 6, specialized to singleton groups with one bundle assigned to each agent. Also OP-4563.

For natural numbers n, m, c, real valuations of the n agents on subsets of the m goods and a complete allocation, EFc means that for every ordered pair i,j a subset R of the bundle of j of size at most c can be removed so that i values what remains no more than the bundle of i.
-/

/-- Envy-free up to c goods. The removed set can depend on both agents. -/
def allocation_is_efc {n m : ℕ} (c : ℕ) (v : Fin n → Finset (Fin m) → ℝ)
    (A : Fin m → Fin n) : Prop :=
  ∀ i j, ∃ R : Finset (Fin m), R ⊆ allocation_bundle A j ∧ R.card ≤ c ∧
    v i (allocation_bundle A j \ R) ≤ v i (allocation_bundle A i)
