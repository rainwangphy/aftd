import AFTD.Prelude
import AFTD.Kb.Tcs.MigrationJobs
import AFTD.Kb.Tcs.MigrationJobSize
import AFTD.Kb.Tcs.MigrationT
import AFTD.Kb.Tcs.MigrationScale
import AFTD.Kb.Tcs.MigrationBigJobsCard
import AFTD.Kb.Tcs.MigrationJobSizeRanges

/-!
# migration_one_big_job_per_machine

Topic: online_algorithms   Node: 0a953d56556d

Provenance: helper lemma. arXiv:2612.11324 (An Exponential Lower Bound on the Migration Factor for Online Makespan Minimization), Lemma 6 (i). Stated for the jobs of I alone with loads at most T + 1, which covers assignments of I (makespan ≤ T) and of I ∪ {x} (makespan ≤ T + 1).

Encoding: a job of the instance I is a triple (t, l, c) of natural numbers: t = 0 is a copy of the single a_l, t = 1 a copy of the triple b_l, t = 2 a copy of the big job g_l, and c numbers the copies. An assignment is a function ℕ × ℕ × ℕ → Fin (2 ^ k - 1) (only its values on migration_jobs k matter; the machines are Fin (2 ^ k - 1)); the load of machine M is the sum of migration_job_size k job over the jobs of migration_jobs k sent to M. For k ≥ 2 and an assignment σ in which every machine has load at most migration_T k + 1, every machine M receives exactly one big job: the set of jobs (t, l, c) in migration_jobs k with σ job = M and t = 2 has cardinality 1.
-/

/-- Lemma 6 (i): with makespan at most T + 1 every machine holds exactly one big job. -/
theorem migration_one_big_job_per_machine (k : ℕ) (hk : 2 ≤ k)
    (σ : ℕ × ℕ × ℕ → Fin (2 ^ k - 1))
    (hσ : ∀ M : Fin (2 ^ k - 1), ∑ job ∈ (migration_jobs k).filter (fun job => σ job = M), migration_job_size k job ≤ migration_T k + 1)
    (M : Fin (2 ^ k - 1)) :
    ((migration_jobs k).filter (fun job => σ job = M ∧ job.1 = 2)).card = 1 := by
  classical
  have hsz := migration_job_size_ranges k hk
  have hle : ∀ N : Fin (2 ^ k - 1), ((migration_jobs k).filter (fun job => σ job = N ∧ job.1 = 2)).card ≤ 1 := by
    intro N
    by_contra hcon
    obtain ⟨g1, hg1, g2, hg2, hne⟩ := Finset.one_lt_card.mp (not_le.mp hcon)
    rw [Finset.mem_filter] at hg1 hg2
    have hsub : ({g1, g2} : Finset (ℕ × ℕ × ℕ)) ⊆ (migration_jobs k).filter (fun job => σ job = N) := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hg1.1, hg1.2.1⟩
      · exact Finset.mem_filter.mpr ⟨hg2.1, hg2.2.1⟩
    have h1 := Finset.sum_le_sum_of_subset (f := migration_job_size k) hsub
    rw [Finset.sum_pair hne] at h1
    have h2 := hσ N
    have h3 := ((hsz g1 hg1.1).2.2 hg1.2.2).1
    have h4 := ((hsz g2 hg2.1).2.2 hg2.2.2).1
    unfold migration_scale at h3 h4
    unfold migration_T at h2
    omega
  have hsum : ((migration_jobs k).filter (fun job => job.1 = 2)).card =
      ∑ N : Fin (2 ^ k - 1), ((migration_jobs k).filter (fun job => σ job = N ∧ job.1 = 2)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := σ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun N _ => ?_
    congr 1
    ext job
    simp only [Finset.mem_filter]
    tauto
  rw [migration_big_jobs_card] at hsum
  by_contra hne
  have hlt : ((migration_jobs k).filter (fun job => σ job = M ∧ job.1 = 2)).card < 1 :=
    lt_of_le_of_ne (hle M) hne
  have := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin (2 ^ k - 1)))) (fun N _ => hle N) ⟨M, Finset.mem_univ M, hlt⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
  omega
