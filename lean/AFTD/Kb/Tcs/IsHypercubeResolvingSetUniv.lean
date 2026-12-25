import AFTD.Prelude
import AFTD.Kb.Tcs.IsHypercubeResolvingSet

/-!
# is_hypercube_resolving_set_univ

Topic: combinatorics   Node: 8353f7ae42fd

Provenance: helper lemma. folklore

For every natural number n, the set Finset.univ of all vertices in Fin n → Bool is a resolving set, satisfying is_hypercube_resolving_set n Finset.univ.
-/

/-- The entire vertex set of the binary hypercube is always a resolving set. -/
lemma is_hypercube_resolving_set_univ (n : ℕ) : is_hypercube_resolving_set n (Finset.univ : Finset (Fin n → Bool)) := by
  intro x y h
  have hdist := h x (Finset.mem_univ x)
  rw [hammingDist_self] at hdist
  exact (eq_of_hammingDist_eq_zero hdist.symm).symm
