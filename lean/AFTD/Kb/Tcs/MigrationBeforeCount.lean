import AFTD.Prelude

/-!
# migration_before_count

Topic: online_algorithms   Node: 9b3887a8eaa7

Provenance: helper lemma. Helper for PR-2490: arXiv:2612.11324 (An Exponential Lower Bound on the Migration Factor for Online Makespan Minimization), Table 3, column S.

migration_before_count k i t l, for k i t l : ℕ, is the number of jobs of type (t, l) (t = 0 single a_l, t = 1 triple b_l, t = 2 big g_l) on a level-i machine in the assignment S of Table 3: 1 for the big job (t, l) = (2, i); on a leaf (i = k) 1 for a_{k-1} and 2 for a_k; on an inner machine (i ≠ k) 1 for a_{i-1} and 2 for b_{i+1}; 0 for every other type.
-/

/-- Number of jobs of type (t, l) on a level-i machine before the arrival (assignment S). -/
def migration_before_count (k i t l : ℕ) : ℕ := if t = 2 ∧ l = i then 1 else if i = k then (if t = 0 ∧ l = k - 1 then 1 else if t = 0 ∧ l = k then 2 else 0) else (if t = 0 ∧ l = i - 1 then 1 else if t = 1 ∧ l = i + 1 then 2 else 0)
