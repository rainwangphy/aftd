import AFTD.Prelude
import AFTD.Kb.Tcs.SingleMachineStartTime
import AFTD.Kb.Tcs.SingleMachineScheduleI1
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# single_machine_schedule_sum_identity_one

Topic: combinatorics   Node: c4a7e1ae50ac

Provenance: helper lemma. arXiv:2612.10978, Lemma 3.2 (NP-Completeness of the Airplane Refueling Problem)

For a finite set of jobs J with a linear order and processing times c : J → ℝ, the sum over all jobs j ∈ J of c j * single_machine_start_time c j equals the order-independent quantity single_machine_schedule_I1 c = (W^2 - ∑_{j ∈ J} c j^2) / 2, where W = ∑_{j ∈ J} c j.
-/

theorem single_machine_schedule_sum_identity_one_start_comp_orderIso
    {J : Type*} [Fintype J] [LinearOrder J] {n : ℕ}
    (e : Fin n ≃o J) (c : J → ℝ) (i : Fin n) :
    single_machine_start_time (fun i => c (e i)) i = single_machine_start_time c (e i) := by
  simp only [single_machine_start_time]
  refine Finset.sum_bij (fun k _ => e k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact (OrderIso.lt_iff_lt e).mpr hk
  · intro k₁ _ k₂ _ h
    exact e.injective h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    refine ⟨e.symm b, ?_, by simp⟩
    rwa [← OrderIso.lt_iff_lt e, OrderIso.apply_symm_apply]
  · intro k _
    rfl

theorem single_machine_schedule_sum_identity_one_start_fin
    (n : ℕ) (c : Fin n → ℝ) (i : Fin n) :
    single_machine_start_time c i = ∑ k ∈ Finset.range ↑i, if h : k < n then c ⟨k, h⟩ else 0 := by
  simp only [single_machine_start_time]
  refine Finset.sum_bij (fun k _ => (k : ℕ)) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_range.mpr (Fin.lt_def.mp hk)
  · intro k₁ _ k₂ _ h
    exact Fin.ext h
  · intro b hb
    have hb' : b < i := Finset.mem_range.mp hb
    refine ⟨⟨b, lt_trans hb' i.isLt⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.lt_def.mpr hb'
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hkn : (k : ℕ) < n := k.isLt
    rw [dif_pos hkn]

theorem single_machine_schedule_sum_identity_one_range (n : ℕ) (d : ℕ → ℝ) :
    ∑ k ∈ Finset.range n, (d k * ∑ i ∈ Finset.range k, d i) =
      ((∑ i ∈ Finset.range n, d i) ^ 2 - ∑ i ∈ Finset.range n, d i ^ 2) / 2 := by
  induction' n with n ih
  · simp
  · rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

theorem single_machine_schedule_sum_identity_one_fin (n : ℕ) (c : Fin n → ℝ) :
    ∑ i, c i * single_machine_start_time c i = single_machine_schedule_I1 c := by
  let d : ℕ → ℝ := fun k => if h : k < n then c ⟨k, h⟩ else 0
  have hrange := single_machine_schedule_sum_identity_one_range n d
  have h1 : (∑ i : Fin n, c i * single_machine_start_time c i) =
      ∑ k ∈ Finset.range n, (d k * ∑ i ∈ Finset.range k, d i) := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    rw [dif_pos hkn]
    rw [single_machine_schedule_sum_identity_one_start_fin n c ⟨k, hkn⟩]
    dsimp [d]
    rw [dif_pos hkn]
  have h2 : (∑ i : Fin n, c i) = ∑ i ∈ Finset.range n, d i :=
    Finset.sum_fin_eq_sum_range c
  have h3 : (∑ i : Fin n, c i ^ 2) = ∑ i ∈ Finset.range n, d i ^ 2 := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    rw [dif_pos hkn]
    dsimp [d]
    rw [dif_pos hkn]
  simp only [single_machine_schedule_I1]
  rw [h1, hrange, ← h2, ← h3]

/-- First single-machine sum identity: sum of c_j * s_j equals I_1. -/
theorem single_machine_schedule_sum_identity_one
    {J : Type*} [Fintype J] [LinearOrder J] (c : J → ℝ) :
    ∑ j : J, c j * single_machine_start_time c j = single_machine_schedule_I1 c := by
  classical
  let n := Fintype.card J
  let e : Fin n ≃o J := Fintype.orderIsoFinOfCardEq J rfl
  let c' : Fin n → ℝ := fun i => c (e i)
  have hstart : ∀ i : Fin n, single_machine_start_time c' i =
      single_machine_start_time c (e i) := fun i =>
    single_machine_schedule_sum_identity_one_start_comp_orderIso e c i
  have hW : (∑ i : Fin n, c' i) = ∑ j : J, c j := by
    exact Equiv.sum_comp (e : Fin n ≃ J) c
  have hsq : (∑ i : Fin n, (c' i)^2) = ∑ j : J, (c j)^2 := by
    exact Equiv.sum_comp (e : Fin n ≃ J) (fun j : J => (c j)^2)
  have hI : single_machine_schedule_I1 c' = single_machine_schedule_I1 c := by
    simp only [single_machine_schedule_I1]
    rw [hW, hsq]
  calc
    (∑ j : J, c j * single_machine_start_time c j)
        = ∑ i : Fin n, c (e i) * single_machine_start_time c (e i) := by
          simpa using (Equiv.sum_comp (e : Fin n ≃ J)
            (fun j : J => c j * single_machine_start_time c j)).symm
    _ = ∑ i : Fin n, c' i * single_machine_start_time c' i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hstart i]
    _ = single_machine_schedule_I1 c' :=
          single_machine_schedule_sum_identity_one_fin n c'
    _ = single_machine_schedule_I1 c := hI
