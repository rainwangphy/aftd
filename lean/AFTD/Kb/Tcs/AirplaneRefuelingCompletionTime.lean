import AFTD.Prelude

/-!
# airplane_refueling_completion_time

Topic: np_completeness   Node: c4247a2f28dd

Provenance: formalization of a published result. Source: arXiv:2612.10978 Eq. (1)

For an implicit number of jobs {n : ℕ}, positive integer processing times c : Fin n → ℕ+, a permutation π : Equiv.Perm (Fin n), and a job j : Fin n, airplane_refueling_completion_time c π j is defined as the rational sum over all k : Fin n with π k ≤ π j of (c k : ℚ).
-/

/-- Completion time of job j under permutation π with processing times c. -/
def airplane_refueling_completion_time {n : ℕ} (c : Fin n → ℕ+) (π : Equiv.Perm (Fin n)) (j : Fin n) : ℚ := ∑ k ∈ Finset.univ.filter (fun k => π k ≤ π j), (c k : ℚ)
