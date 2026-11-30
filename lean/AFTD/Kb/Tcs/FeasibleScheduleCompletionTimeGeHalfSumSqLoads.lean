import AFTD.Prelude
import AFTD.Kb.Tcs.IsFeasibleParallelSchedule
import AFTD.Kb.Tcs.C

/-!
# feasible_schedule_completion_time_ge_half_sum_sq_loads

Topic: approximation   Node: 9833ceb030cd

Provenance: helper lemma. arXiv:2611.30731, Proof of Theorem 1, line 221

For any feasible parallel schedule on m machines with positive processing times p, machine assignment M, and completion times C, and any subset of jobs S ⊆ Fin n, (1/2) * ∑_{j ∈ S} (p j)^2 + (1/2) * ∑_{i : Fin m} (∑_{j ∈ S} (if M j = i then p j else 0))^2 is at most ∑_{j ∈ S} p j * C j.
-/

theorem feasible_schedule_completion_time_ge_half_sum_sq_loads_completion_time_ge_sum_loads
    (m : ℕ) {n : ℕ}
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j)
    (M : Fin n → Fin m) (C : Fin n → ℝ)
    (h_sched : is_feasible_parallel_schedule m p M C)
    (i : Fin m) (T : Finset (Fin n)) (hT_mach : ∀ j ∈ T, M j = i)
    (k : Fin n) (hkT : k ∈ T) (hk_max : ∀ j ∈ T, C j ≤ C k) :
    ∑ j ∈ T, p j ≤ C k := by
  generalize hc : T.card = c
  induction' c using Nat.strong_induction_on with c ih generalizing T k
  subst hc
  by_cases h_single : T = {k}
  · subst h_single
    simp only [Finset.sum_singleton]
    exact h_sched.1 k
  · have h_ne : ∃ x ∈ T, x ≠ k := by
      by_contra! h_all
      have : T = {k} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx; exact h_all x hx
        · rintro rfl; exact hkT
      exact h_single this
    rcases h_ne with ⟨x, hxT, hx_ne⟩
    let T' := T.erase k
    have hT'_nonempty : T'.Nonempty := ⟨x, Finset.mem_erase.mpr ⟨hx_ne, hxT⟩⟩
    rcases Finset.exists_max_image T' C hT'_nonempty with ⟨k', hk'T', hk'_max⟩
    have hk'T : k' ∈ T := Finset.mem_of_mem_erase hk'T'
    have hk'_ne : k' ≠ k := (Finset.mem_erase.mp hk'T').1
    have h_card : T'.card < T.card := Finset.card_erase_lt_of_mem hkT
    have hT'_mach : ∀ j ∈ T', M j = i := fun j hj => hT_mach j (Finset.mem_of_mem_erase hj)
    have ih_app := ih T'.card h_card T' hT'_mach k' hk'T' hk'_max rfl
    have h_split : ∑ j ∈ T, p j = (∑ j ∈ T', p j) + p k := by
      rw [add_comm]
      exact (Finset.add_sum_erase T p hkT).symm
    have h_nonoverlap := h_sched.2 k' k hk'_ne (by rw [hT_mach k' hk'T, hT_mach k hkT])
    have h_not_le : ¬ (C k ≤ C k' - p k') := by
      intro h_le
      have hpk' : 0 < p k' := hp k'
      have : C k < C k' := by linarith
      have : C k' ≤ C k := hk_max k' hk'T
      linarith
    have h_prec : C k' ≤ C k - p k := by
      rcases h_nonoverlap with h | h
      · exact h
      · exact False.elim (h_not_le h)
    linarith

theorem feasible_schedule_completion_time_ge_half_sum_sq_loads_sum_loads_sq_identity
    {α : Type*} [DecidableEq α] (A : Finset α)
    (p : α → ℝ) (C : α → ℝ)
    (hC : ∀ j ∈ A, ∀ k ∈ A, j ≠ k → C j ≠ C k) :
    (∑ k ∈ A, p k * (∑ j ∈ A with C j ≤ C k, p j)) =
    (1 / 2 : ℝ) * (∑ j ∈ A, (p j) ^ 2) +
    (1 / 2 : ℝ) * (∑ j ∈ A, p j) ^ 2 := by
  have hX : (∑ k ∈ A, p k * (∑ j ∈ A with C j ≤ C k, p j)) =
      ∑ k ∈ A, ∑ j ∈ A, if C j ≤ C k then p k * p j else 0 := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mul_sum, Finset.sum_filter]
  have hX_symm : (∑ k ∈ A, ∑ j ∈ A, if C j ≤ C k then p k * p j else 0) =
      ∑ k ∈ A, ∑ j ∈ A, if C k ≤ C j then p k * p j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    rw [mul_comm (p j) (p k)]
  have h_two_X : 2 * (∑ k ∈ A, ∑ j ∈ A, if C j ≤ C k then p k * p j else 0) =
      (∑ j ∈ A, p j) ^ 2 + ∑ j ∈ A, (p j) ^ 2 := by
    have h_two : 2 * (∑ k ∈ A, ∑ j ∈ A, if C j ≤ C k then p k * p j else 0) =
        (∑ k ∈ A, ∑ j ∈ A, if C j ≤ C k then p k * p j else 0) +
        (∑ k ∈ A, ∑ j ∈ A, if C k ≤ C j then p k * p j else 0) := by
      linarith [hX_symm]
    rw [h_two, ← Finset.sum_add_distrib]
    have h_inner : ∀ k ∈ A,
        (∑ j ∈ A, if C j ≤ C k then p k * p j else 0) +
        (∑ j ∈ A, if C k ≤ C j then p k * p j else 0) =
        (p k * ∑ j ∈ A, p j) + (p k) ^ 2 := by
      intro k hk
      rw [← Finset.sum_add_distrib]
      have h_pointwise : ∀ j ∈ A,
          (if C j ≤ C k then p k * p j else 0) + (if C k ≤ C j then p k * p j else 0) =
          p k * p j + (if j = k then (p j) ^ 2 else 0) := by
        intro j hj
        by_cases hjk : j = k
        · subst hjk
          have : C j ≤ C j := le_rfl
          simp
          ring
        · have hne : C j ≠ C k := hC j hj k hk hjk
          have h_or : C j < C k ∨ C k < C j := lt_or_gt_of_ne hne
          rcases h_or with h1 | h2
          · have nle : ¬ (C k ≤ C j) := not_le_of_gt h1
            have le : C j ≤ C k := le_of_lt h1
            simp [nle, le, hjk]
          · have nle : ¬ (C j ≤ C k) := not_le_of_gt h2
            have le : C k ≤ C j := le_of_lt h2
            simp [nle, le, hjk]
      rw [Finset.sum_congr rfl h_pointwise]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_ite_eq', if_pos hk]
    have h_sum_inner : (∑ k ∈ A, ((∑ j ∈ A, if C j ≤ C k then p k * p j else 0) +
        (∑ j ∈ A, if C k ≤ C j then p k * p j else 0))) =
        ∑ k ∈ A, ((p k * ∑ j ∈ A, p j) + (p k) ^ 2) := Finset.sum_congr rfl h_inner
    rw [h_sum_inner, Finset.sum_add_distrib, ← Finset.sum_mul, sq]
  rw [hX]
  linarith [h_two_X]

theorem feasible_schedule_completion_time_ge_half_sum_sq_loads_single_machine_ineq
    (m : ℕ) {n : ℕ}
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j)
    (M : Fin n → Fin m) (C : Fin n → ℝ)
    (h_sched : is_feasible_parallel_schedule m p M C)
    (i : Fin m) (A : Finset (Fin n)) (hA : ∀ j ∈ A, M j = i) :
    (1 / 2 : ℝ) * (∑ j ∈ A, (p j) ^ 2) +
    (1 / 2 : ℝ) * (∑ j ∈ A, p j) ^ 2 ≤
      ∑ j ∈ A, p j * C j := by
  have hC_inj : ∀ j ∈ A, ∀ k ∈ A, j ≠ k → C j ≠ C k := by
    intro j hj k hk hjk
    have h_overlap := h_sched.2 j k hjk (by rw [hA j hj, hA k hk])
    have hpj : 0 < p j := hp j
    have hpk : 0 < p k := hp k
    rcases h_overlap with h | h
    · linarith
    · linarith
  rw [← feasible_schedule_completion_time_ge_half_sum_sq_loads_sum_loads_sq_identity A p C hC_inj]
  apply Finset.sum_le_sum
  intro k hk
  have h_ge : ∑ j ∈ A with C j ≤ C k, p j ≤ C k := by
    let T := A.filter (fun j => C j ≤ C k)
    have hkT : k ∈ T := by
      simp [T, hk]
    have hT_mach : ∀ j ∈ T, M j = i := fun j hj => hA j (Finset.mem_filter.mp hj).1
    have hk_max : ∀ j ∈ T, C j ≤ C k := fun j hj => (Finset.mem_filter.mp hj).2
    exact feasible_schedule_completion_time_ge_half_sum_sq_loads_completion_time_ge_sum_loads
      m p hp M C h_sched i T hT_mach k hkT hk_max
  have hpk : 0 ≤ p k := le_of_lt (hp k)
  nlinarith

/-- Weighted completion time lower bound by half the sum of squared processing times and half the sum of squared machine loads. -/
theorem feasible_schedule_completion_time_ge_half_sum_sq_loads
    (m : ℕ) {n : ℕ}
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j)
    (M : Fin n → Fin m) (C : Fin n → ℝ)
    (h_sched : is_feasible_parallel_schedule m p M C)
    (S : Finset (Fin n)) :
    (1 / 2 : ℝ) * (∑ j ∈ S, (p j) ^ 2) +
    (1 / 2 : ℝ) * (∑ i : Fin m, (∑ j ∈ S, if M j = i then p j else 0) ^ 2) ≤
      ∑ j ∈ S, p j * C j := by
  let A (i : Fin m) := S.filter (fun j => M j = i)
  have h_sum : (∑ i : Fin m, ((1 / 2 : ℝ) * (∑ j ∈ A i, (p j) ^ 2) +
      (1 / 2 : ℝ) * (∑ j ∈ A i, p j) ^ 2)) ≤
      ∑ i : Fin m, ∑ j ∈ A i, p j * C j := by
    apply Finset.sum_le_sum
    intro i hi
    exact feasible_schedule_completion_time_ge_half_sum_sq_loads_single_machine_ineq
      m p hp M C h_sched i (A i) (fun j hj => (Finset.mem_filter.mp hj).2)
  have h_rhs : (∑ i : Fin m, ∑ j ∈ A i, p j * C j) = ∑ j ∈ S, p j * C j := by
    exact Finset.sum_fiberwise S M (fun j => p j * C j)
  have h_lhs1 : (∑ i : Fin m, (1 / 2 : ℝ) * (∑ j ∈ A i, (p j) ^ 2)) =
      (1 / 2 : ℝ) * ∑ j ∈ S, (p j) ^ 2 := by
    rw [← Finset.mul_sum, Finset.sum_fiberwise S M (fun j => (p j) ^ 2)]
  have h_lhs2 : (∑ i : Fin m, (1 / 2 : ℝ) * (∑ j ∈ A i, p j) ^ 2) =
      (1 / 2 : ℝ) * ∑ i : Fin m, (∑ j ∈ S, if M j = i then p j else 0) ^ 2 := by
    rw [← Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact Finset.sum_filter (fun j => M j = i) p
  rw [Finset.sum_add_distrib] at h_sum
  rw [h_lhs1, h_lhs2, h_rhs] at h_sum
  exact h_sum
