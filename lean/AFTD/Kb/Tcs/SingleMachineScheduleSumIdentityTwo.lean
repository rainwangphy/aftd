import AFTD.Prelude
import AFTD.Kb.Tcs.SingleMachineStartTime
import AFTD.Kb.Tcs.SingleMachineCompletionTime
import AFTD.Kb.Tcs.SingleMachineScheduleI2
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# single_machine_schedule_sum_identity_two

Topic: combinatorics   Node: 5c00806e4e92

Provenance: helper lemma. arXiv:2612.10978, Lemma 3.2 (NP-Completeness of the Airplane Refueling Problem)

For a finite set of jobs J with a linear order and positive processing times c : J → ℝ, the sum over all jobs j ∈ J of c j * single_machine_start_time c j * single_machine_completion_time c j equals the order-independent quantity single_machine_schedule_I2 c = (W^3 - ∑_{j ∈ J} c j^3) / 3, where W = ∑_{j ∈ J} c j.
-/

open scoped BigOperators

private lemma single_machine_schedule_sum_identity_two_range (n : ℕ) (d : ℕ → ℝ) :
    (∑ k ∈ Finset.range n,
       d k * (∑ i ∈ Finset.range k, d i) * (∑ i ∈ Finset.range (k+1), d i)) =
      (((∑ i ∈ Finset.range n, d i) ^ 3 - ∑ i ∈ Finset.range n, (d i)^3) / 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun i => d i ^ 3),
        Finset.sum_range_succ (fun i => d i)]
      ring

private lemma single_machine_schedule_sum_identity_two_start_fin
    (n : ℕ) (c : Fin n → ℝ) (i : Fin n) :
    single_machine_start_time c i =
      ∑ k ∈ Finset.range i.val, (if h : k < n then c ⟨k,h⟩ else 0) := by
  simp only [single_machine_start_time]
  refine Finset.sum_bij (fun k hk => k.val) ?_ ?_ ?_ ?_
  · intro k hk
    have hklt : k < i := (Finset.mem_filter.mp hk).2
    exact Finset.mem_range.mpr (Fin.lt_def.mp hklt)
  · intro k hk l hl hkl
    exact Fin.ext hkl
  · intro b hb
    refine ⟨⟨b, lt_trans (Finset.mem_range.mp hb) i.isLt⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_range.mp hb)⟩
  · intro k hk
    have hklt : k < i := (Finset.mem_filter.mp hk).2
    have hkn : k.val < n := lt_trans (Fin.lt_def.mp hklt) i.isLt
    simp [hkn]

private lemma single_machine_schedule_sum_identity_two_completion_fin
    (n : ℕ) (c : Fin n → ℝ) (i : Fin n) :
    single_machine_completion_time c i =
      ∑ k ∈ Finset.range (i.val+1), (if h : k < n then c ⟨k,h⟩ else 0) := by
  rw [single_machine_completion_time, single_machine_schedule_sum_identity_two_start_fin,
    Finset.sum_range_succ]
  simp [i.isLt]

private lemma single_machine_schedule_sum_identity_two_fin (n : ℕ) (c : Fin n → ℝ) :
    ∑ i : Fin n, c i * single_machine_start_time c i * single_machine_completion_time c i =
      single_machine_schedule_I2 c := by
  let d : ℕ → ℝ := fun k => if h : k < n then c ⟨k,h⟩ else 0
  have hrange := single_machine_schedule_sum_identity_two_range n d
  calc
    (∑ i : Fin n, c i * single_machine_start_time c i * single_machine_completion_time c i)
        = ∑ k ∈ Finset.range n,
            d k * (∑ i ∈ Finset.range k, d i) * (∑ i ∈ Finset.range (k+1), d i) := by
          rw [Finset.sum_fin_eq_sum_range
            (fun i : Fin n => c i * single_machine_start_time c i *
                single_machine_completion_time c i)]
          apply Finset.sum_congr rfl
          intro k hk
          have hkn : k < n := Finset.mem_range.mp hk
          simp [d, hkn, single_machine_schedule_sum_identity_two_start_fin,
            single_machine_schedule_sum_identity_two_completion_fin]
    _ = (((∑ i ∈ Finset.range n, d i) ^ 3 - ∑ i ∈ Finset.range n, (d i)^3) / 3) := hrange
    _ = single_machine_schedule_I2 c := by
          simp [single_machine_schedule_I2, d, Finset.sum_fin_eq_sum_range]

private lemma single_machine_schedule_sum_identity_two_start_comp_orderIso
    {J : Type*} [Fintype J] [LinearOrder J]
    {n : ℕ} (e : Fin n ≃o J) (c : J → ℝ) (i : Fin n) :
    single_machine_start_time (fun i : Fin n => c (e i)) i =
      single_machine_start_time c (e i) := by
  simp only [single_machine_start_time]
  refine Finset.sum_bij (fun k hk => e k) ?_ ?_ ?_ ?_
  · intro k hk
    have hklt : k < i := (Finset.mem_filter.mp hk).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e.lt_iff_lt).mpr hklt⟩
  · intro k hk l hl hkl
    exact e.injective hkl
  · intro b hb
    have hblt : b < e i := (Finset.mem_filter.mp hb).2
    refine ⟨e.symm b, ?_, by simp⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e.lt_iff_lt).mp (by simpa using hblt)⟩
  · intro k hk
    rfl

private lemma single_machine_schedule_sum_identity_two_completion_comp_orderIso
    {J : Type*} [Fintype J] [LinearOrder J]
    {n : ℕ} (e : Fin n ≃o J) (c : J → ℝ) (i : Fin n) :
    single_machine_completion_time (fun i : Fin n => c (e i)) i =
      single_machine_completion_time c (e i) := by
  simp [single_machine_completion_time,
    single_machine_schedule_sum_identity_two_start_comp_orderIso]

/-- Second single-machine sum identity: sum of c_j * s_j * z_j equals I_2. -/
theorem single_machine_schedule_sum_identity_two
    {J : Type*} [Fintype J] [LinearOrder J] (c : J → ℝ) (hc : ∀ j, 0 < c j) :
    ∑ j : J, c j * single_machine_start_time c j * single_machine_completion_time c j =
      single_machine_schedule_I2 c := by
  have hcpos : ∀ j, 0 < c j := hc
  classical
  let n := Fintype.card J
  let e : Fin n ≃o J := Fintype.orderIsoFinOfCardEq J rfl
  let c' : Fin n → ℝ := fun i => c (e i)
  have hstart : ∀ i : Fin n, single_machine_start_time c' i =
      single_machine_start_time c (e i) := fun i =>
    single_machine_schedule_sum_identity_two_start_comp_orderIso e c i
  have hcomp : ∀ i : Fin n, single_machine_completion_time c' i =
      single_machine_completion_time c (e i) := fun i =>
    single_machine_schedule_sum_identity_two_completion_comp_orderIso e c i
  have hW : (∑ i : Fin n, c' i) = ∑ j : J, c j := by
    exact Equiv.sum_comp (e : Fin n ≃ J) c
  have hcube : (∑ i : Fin n, (c' i)^3) = ∑ j : J, (c j)^3 := by
    exact Equiv.sum_comp (e : Fin n ≃ J) (fun j : J => (c j)^3)
  have hI : single_machine_schedule_I2 c' = single_machine_schedule_I2 c := by
    simp only [single_machine_schedule_I2]
    rw [hW, hcube]
  calc
    (∑ j : J, c j * single_machine_start_time c j * single_machine_completion_time c j)
        = ∑ i : Fin n,
            c (e i) * single_machine_start_time c (e i) *
              single_machine_completion_time c (e i) := by
          simpa using (Equiv.sum_comp (e : Fin n ≃ J)
            (fun j : J => c j * single_machine_start_time c j *
              single_machine_completion_time c j)).symm
    _ = ∑ i : Fin n,
            c' i * single_machine_start_time c' i * single_machine_completion_time c' i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hstart i, hcomp i]
    _ = single_machine_schedule_I2 c' :=
          single_machine_schedule_sum_identity_two_fin n c'
    _ = single_machine_schedule_I2 c := hI
