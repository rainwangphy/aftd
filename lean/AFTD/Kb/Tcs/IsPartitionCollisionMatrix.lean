import AFTD.Prelude
import AFTD.Kb.Tcs.PosetNonemptyOrderIsoOfCardOrderHomEqOfConnected

/-!
# is_partition_collision_matrix

Topic: algorithms   Node: 4b24b9c39515

Provenance: formalization of a published result. Source: arXiv:2612.40672:311

A matrix P on Equiv.Perm (Fin n) is a partition collision matrix if it lies in the convex hull of partition collision matrices, i.e., there exists a probability distribution w on Setoid (Equiv.Perm (Fin n)) such that P(π, σ) = ∑ s, w(s) * (if s.r π σ then 1 else 0).
-/

open scoped Classical BigOperators in
/-- A matrix is a partition collision matrix if it is a convex combination of equivalence relation matrices. -/
def is_partition_collision_matrix (n : ℕ) (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℝ) : Prop := ∃ w : Setoid (Equiv.Perm (Fin n)) → ℝ,
    (∀ s, 0 ≤ w s) ∧
    (∑ s : Setoid (Equiv.Perm (Fin n)), w s = 1) ∧
    ∀ π σ, P π σ = ∑ s : Setoid (Equiv.Perm (Fin n)), w s * (if s.r π σ then (1 : ℝ) else 0)
