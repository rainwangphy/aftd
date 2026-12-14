import AFTD.Prelude

/-!
# is_greedy_assignment

Topic: approximation   Node: a943bc4367ed

Provenance: original. Related work: arXiv:2611.30731

A job assignment G : Fin n → Fin m is greedy with respect to lengths p : Fin n → ℝ if for every job j and machine i, the sum of lengths of jobs k < j assigned to G j is at most the sum of lengths of jobs k < j assigned to i.
-/

/-- Predicate that an assignment G assigns each job in list order to a machine of minimum current load. -/
def is_greedy_assignment {m n : ℕ} (p : Fin n → ℝ) (G : Fin n → Fin m) : Prop :=
  ∀ (j : Fin n) (i : Fin m),
    (∑ k ∈ Finset.univ.filter (fun k => k < j ∧ G k = G j), p k) ≤
    ∑ k ∈ Finset.univ.filter (fun k => k < j ∧ G k = i), p k
