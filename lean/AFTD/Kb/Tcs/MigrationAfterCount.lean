import AFTD.Prelude

/-!
# migration_after_count

Topic: online_algorithms   Node: 16d9f5e97d95

Provenance: helper lemma. Helper for PR-2490: arXiv:2612.11324 (An Exponential Lower Bound on the Migration Factor for Online Makespan Minimization), Table 3, column S'.

migration_after_count k i t l, for k i t l : ℕ, is the number of jobs of type (t, l) from I on a level-i machine in the assignment S' of Table 3: 1 for the big job (2, i); on a leaf (i = k) 1 for b_k; on the root (i = 1 ≠ k) 1 for a_0, 2 for a_1, 4 for a_2; on any other inner machine 1 for b_i and 4 for a_{i+1}; 0 for every other type. (The job x, on the root, is not counted.)
-/

/-- Number of jobs of type (t, l) on a level-i machine after the arrival (assignment S'). -/
def migration_after_count (k i t l : ℕ) : ℕ := if t = 2 ∧ l = i then 1 else if i = k then (if t = 1 ∧ l = k then 1 else 0) else if i = 1 then (if t = 0 ∧ l = 0 then 1 else if t = 0 ∧ l = 1 then 2 else if t = 0 ∧ l = 2 then 4 else 0) else (if t = 1 ∧ l = i then 1 else if t = 0 ∧ l = i + 1 then 4 else 0)
