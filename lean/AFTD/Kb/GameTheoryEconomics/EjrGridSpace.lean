import AFTD.Prelude

/-!
# ejr_grid_space

Topic: social_choice   Node: 215b20d16d77

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Q2. Limit of surplus induction for the prepaid test, experiment 94871. This does not refute unrestricted feasibility.

Space up to t on each block sums to at least the positive difference between total capacity and total counts.
-/

open Finset

theorem ejr_grid_space {α : Type} {X : Finset α} (d : α → ℕ) (t : ℕ) :
    X.card*t - (∑ i ∈ X, d i) ≤ ∑ i ∈ X, (t - d i) := by
  have u : ∑ _i ∈ X, t ≤ ∑ i ∈ X, ((t - d i) + d i) := by
    exact sum_le_sum fun i _ => by omega
  rw [sum_add_distrib,sum_const,smul_eq_mul] at u
  omega
