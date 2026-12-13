import AFTD.Prelude

/-!
# migration_total_of_machinewise

Topic: online_algorithms   Node: e39de6c8d136

Provenance: helper lemma. arXiv:2612.11324 (An Exponential Lower Bound on the Migration Factor for Online Makespan Minimization), last sentence of the proof of Lemma 9.

For any type J with decidable equality, finite set jobs of J, sizes p : J → ℕ, assignments σ σ' : J → Fin m and c : ℕ: if for every machine M the jobs with σ job = M and σ' job ≠ M have total size at least c, then the jobs with σ job ≠ σ' job have total size at least c * m.
-/

/-- Machine-wise reassignment bounds add up: the sets R_M are pairwise disjoint. -/
theorem migration_total_of_machinewise {J : Type*} [DecidableEq J] {m : ℕ} (jobs : Finset J) (p : J → ℕ) (σ σ' : J → Fin m) (c : ℕ)
    (h : ∀ M : Fin m, c ≤ ∑ job ∈ jobs.filter (fun job => σ job = M ∧ σ' job ≠ M), p job) :
    c * m ≤ ∑ job ∈ jobs.filter (fun job => σ job ≠ σ' job), p job := by
  have h2 : ∑ job ∈ jobs.filter (fun job => σ job ≠ σ' job), p job
      = ∑ M : Fin m, ∑ job ∈ jobs.filter (fun job => σ job = M ∧ σ' job ≠ M), p job := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext job
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hj, hne⟩
        exact ⟨σ job, hj, rfl, fun h => hne h.symm⟩
      · rintro ⟨M, hj, rfl, hne⟩
        exact ⟨hj, fun h => hne h.symm⟩
    · intro M _ N _ hMN
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro job h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hMN (h1.2.1.symm.trans h2.2.1)
  rw [h2]
  calc c * m = ∑ _M : Fin m, c := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun M _ => h M)
