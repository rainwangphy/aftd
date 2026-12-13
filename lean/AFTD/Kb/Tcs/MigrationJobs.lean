import AFTD.Prelude

/-!
# migration_jobs

Topic: online_algorithms   Node: 08250e18ff38

Provenance: helper lemma. Helper for PR-2490: arXiv:2612.11324 (An Exponential Lower Bound on the Migration Factor for Online Makespan Minimization), Table 2; the triple encoding of jobs is a local design choice.

Encoding: a job of the instance I is a triple (t, l, c) of natural numbers: t = 0 is a copy of the single a_l, t = 1 a copy of the triple b_l, t = 2 a copy of the big job g_l, and c numbers the copies. migration_jobs k, for k : ℕ, is the finite set of triples (t, l, c) with either t = 0, l ≤ k and c < 2 ^ l (the 2^l copies of the single a_l, 0 ≤ l ≤ k), or t = 1, 2 ≤ l ≤ k and c < 2 ^ (l - 1) (the 2^(l-1) copies of the triple b_l), or t = 2, 1 ≤ l ≤ k and c < 2 ^ (l - 1) (the 2^(l-1) copies of the big job g_l). It is the job set I of Theorem 3 (without the arriving job x), written as a filter of range 3 × range (k + 1) × range (2 ^ k).
-/

/-- The job set I of the Theorem 3 instance, as a finite set of triples (type, level, copy). -/
def migration_jobs (k : ℕ) : Finset (ℕ × ℕ × ℕ) := (Finset.range 3 ×ˢ Finset.range (k + 1) ×ˢ Finset.range (2 ^ k)).filter (fun job => (job.1 = 0 ∧ job.2.2 < 2 ^ job.2.1) ∨ (job.1 = 1 ∧ 2 ≤ job.2.1 ∧ job.2.2 < 2 ^ (job.2.1 - 1)) ∨ (job.1 = 2 ∧ 1 ≤ job.2.1 ∧ job.2.2 < 2 ^ (job.2.1 - 1)))
