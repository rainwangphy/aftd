import AFTD.Prelude
import AFTD.Kb.Tcs.SingleMachineStartTime
import AFTD.Kb.Tcs.SingleMachineCompletionTime
import AFTD.Kb.Tcs.SingleMachineScheduleI3
import AFTD.Kb.Tcs.F

/-!
# single_machine_schedule_sum_identity_three

Topic: combinatorics   Node: b9e2f78429d4

Provenance: helper lemma. arXiv:2612.10978, Lemma 3.2 (NP-Completeness of the Airplane Refueling Problem)

For a finite set of jobs J with a linear order and positive processing times c : J → ℝ, the sum over all jobs j ∈ J of c j * single_machine_start_time c j * (single_machine_completion_time c j)^2 equals single_machine_schedule_I3 c + (1 / 2 : ℝ) * ∑ j : J, (c j)^2 * (single_machine_start_time c j)^2, where single_machine_schedule_I3 c = (W^4 - ∑_{j ∈ J} c j^4) / 4 and W = ∑_{j ∈ J} c j.
-/

private lemma single_machine_schedule_sum_identity_three_sum_range_prefix_pow_four (a : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (((∑ i ∈ Finset.range k, a i) + a k)^4
      - (∑ i ∈ Finset.range k, a i)^4)
      = (∑ i ∈ Finset.range n, a i)^4 := by
  have h := Finset.sum_range_sub (fun k => (∑ i ∈ Finset.range k, a i)^4) n
  simpa [Finset.sum_range_succ] using h

private lemma single_machine_schedule_sum_identity_three_start_time_sum_sub_pow_four
    {J : Type*} [Fintype J] [LinearOrder J] (c : J → ℝ) :
    ∑ j : J, ((single_machine_start_time c j + c j) ^ 4 -
      (single_machine_start_time c j) ^ 4) = (∑ j : J, c j) ^ 4 := by
  classical
  let n := Fintype.card J
  let e : Fin n ≃o J := Fintype.orderIsoFinOfCardEq J rfl
  let a : ℕ → ℝ := fun k => if h : k < n then c (e ⟨k, h⟩) else 0
  have hpre1 (i : Fin n) : (∑ k : Fin n, if k < i then c (e k) else 0)
      = ∑ k : Fin i, c (e (Fin.castLE (le_of_lt i.isLt) k)) := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun k _ => Fin.castLE (le_of_lt i.isLt) k) ?_ ?_ ?_ ?_
    · intro k _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact k.isLt
    · intro a _ b _ hab
      exact Fin.castLE_injective (le_of_lt i.isLt) hab
    · intro b hb
      refine ⟨⟨b.val, ?_⟩, Finset.mem_univ _, ?_⟩
      · simpa using (Finset.mem_filter.mp hb).2
      · ext
        simp
    · intro k _
      rfl
  have hpre2 (i : Fin n) : (∑ k ∈ Finset.range (i : ℕ), a k)
      = ∑ k : Fin i, c (e (Fin.castLE (le_of_lt i.isLt) k)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => a k) (i:ℕ)]
    apply Finset.sum_congr rfl
    intro k _
    have hk : (k : ℕ) < n := lt_trans k.isLt i.isLt
    simp [a, hk, Fin.castLE]
  have hstart (i : Fin n) : single_machine_start_time c (e i)
      = ∑ k ∈ Finset.range (i : ℕ), a k := by
    rw [single_machine_start_time]
    simp only [Finset.sum_filter]
    rw [← Equiv.sum_comp e.toEquiv (fun x : J => if x < e i then c x else 0)]
    simp only [OrderIso.coe_toEquiv]
    rw [show (∑ x : Fin n, if e x < e i then c (e x) else 0)
        = ∑ x : Fin n, if x < i then c (e x) else 0 by
          apply Finset.sum_congr rfl
          intro x _
          simp only [e.lt_iff_lt]]
    rw [hpre1 i]
    exact (hpre2 i).symm
  let F : ℕ → ℝ := fun k => ((∑ i ∈ Finset.range k, a i) + a k)^4
      - (∑ i ∈ Finset.range k, a i)^4
  have hterm (i : Fin n) :
      ((single_machine_start_time c (e i) + c (e i)) ^ 4 -
        (single_machine_start_time c (e i)) ^ 4) = F (i : ℕ) := by
    have hi : a (i : ℕ) = c (e i) := by simp [a, i.isLt]
    conv_lhs => rw [hstart i]
    rw [← hi]
  calc
    ∑ j : J, ((single_machine_start_time c j + c j) ^ 4 -
        (single_machine_start_time c j) ^ 4)
        = ∑ i : Fin n, ((single_machine_start_time c (e i) + c (e i)) ^ 4 -
            (single_machine_start_time c (e i)) ^ 4) := by
            rw [← Equiv.sum_comp e.toEquiv (fun j : J =>
              ((single_machine_start_time c j + c j) ^ 4 -
                (single_machine_start_time c j) ^ 4))]
            simp only [OrderIso.coe_toEquiv]
    _ = ∑ i : Fin n, F (i : ℕ) := by
            apply Finset.sum_congr rfl
            intro i _
            exact hterm i
    _ = ∑ k ∈ Finset.range n, F k := by
            rw [Fin.sum_univ_eq_sum_range F n]
    _ = (∑ j : J, c j) ^ 4 := by
            rw [single_machine_schedule_sum_identity_three_sum_range_prefix_pow_four a n]
            congr 1
            rw [← Equiv.sum_comp e.toEquiv c]
            simp only [OrderIso.coe_toEquiv]
            rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => a k) n]
            apply Finset.sum_congr rfl
            intro i _
            simp [a, i.isLt]

/-- Third single-machine sum identity: sum of c_j * s_j * z_j^2 equals I_3 + (1/2) * sum of c_j^2 * s_j^2. -/
theorem single_machine_schedule_sum_identity_three
    {J : Type*} [Fintype J] [LinearOrder J] (c : J → ℝ) (hc : ∀ j, 0 < c j) :
    ∑ j : J, c j * single_machine_start_time c j * (single_machine_completion_time c j) ^ 2 =
      single_machine_schedule_I3 c + (1 / 2 : ℝ) * ∑ j : J, (c j) ^ 2 * (single_machine_start_time c j) ^ 2 := by
  classical
  have hterm (j : J) :
      c j * single_machine_start_time c j * (single_machine_completion_time c j) ^ 2 =
        (1 / 4 : ℝ) * ((single_machine_start_time c j + c j) ^ 4 -
          (single_machine_start_time c j) ^ 4) +
        (1 / 2 : ℝ) * (c j) ^ 2 * (single_machine_start_time c j) ^ 2 -
        (1 / 4 : ℝ) * (c j) ^ 4 := by
    simp only [single_machine_completion_time]
    ring
  have hmiddle : (∑ j : J, (1 / 2 : ℝ) * (c j) ^ 2 * (single_machine_start_time c j) ^ 2)
      = (1 / 2 : ℝ) * ∑ j : J, (c j) ^ 2 * (single_machine_start_time c j) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    ∑ j : J, c j * single_machine_start_time c j * (single_machine_completion_time c j) ^ 2
        = ∑ j : J, ((1 / 4 : ℝ) * ((single_machine_start_time c j + c j) ^ 4 -
            (single_machine_start_time c j) ^ 4) +
          (1 / 2 : ℝ) * (c j) ^ 2 * (single_machine_start_time c j) ^ 2 -
          (1 / 4 : ℝ) * (c j) ^ 4) := by
            apply Finset.sum_congr rfl
            intro j _
            exact hterm j
    _ = (1 / 4 : ℝ) * ∑ j : J, ((single_machine_start_time c j + c j) ^ 4 -
            (single_machine_start_time c j) ^ 4) +
          (1 / 2 : ℝ) * ∑ j : J, (c j) ^ 2 * (single_machine_start_time c j) ^ 2 -
          (1 / 4 : ℝ) * ∑ j : J, (c j) ^ 4 := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
            rw [show (∑ j : J, (1 / 4 : ℝ) * ((single_machine_start_time c j + c j) ^ 4 -
                (single_machine_start_time c j) ^ 4)) =
                (1 / 4 : ℝ) * ∑ j : J, ((single_machine_start_time c j + c j) ^ 4 -
                (single_machine_start_time c j) ^ 4) by
              rw [Finset.mul_sum]]
            rw [show (∑ j : J, (1 / 4 : ℝ) * (c j) ^ 4) =
                (1 / 4 : ℝ) * ∑ j : J, (c j) ^ 4 by
              rw [Finset.mul_sum]]
            rw [hmiddle]
    _ = (1 / 4 : ℝ) * (∑ j : J, c j) ^ 4 +
          (1 / 2 : ℝ) * ∑ j : J, (c j) ^ 2 * (single_machine_start_time c j) ^ 2 -
          (1 / 4 : ℝ) * ∑ j : J, (c j) ^ 4 := by
            rw [single_machine_schedule_sum_identity_three_start_time_sum_sub_pow_four]
    _ = single_machine_schedule_I3 c +
          (1 / 2 : ℝ) * ∑ j : J, (c j) ^ 2 * (single_machine_start_time c j) ^ 2 := by
            simp only [single_machine_schedule_I3]
            ring
