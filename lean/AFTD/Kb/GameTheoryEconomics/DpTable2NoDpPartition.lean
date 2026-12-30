import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsDpPartition
import AFTD.Kb.GameTheoryEconomics.DpTable2Cost
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# dp_table2_no_dp_partition

Topic: fair_division   Node: 110a5869d0c2

Provenance: formalization of a published result. Source: arXiv:2612.46071, Table 2

For the instance of 3 agents and 4 chores with additive costs given by dp_table2_cost, there is no allocation σ : Fin 4 → Fin 3 that forms a discrete perfect partition.
-/

def dp_table2_no_dp_partition_cost_int : Fin 3 → Fin 4 → ℤ :=
  ![![1, 1, 0, 1], ![1, 0, 1, 1], ![0, 1, 1, 1]]

def dp_table2_no_dp_partition_is_dp_partition_int (σ : Fin 4 → Fin 3) : Prop :=
  ∀ (i j k : Fin 3),
    |(∑ e ∈ Finset.univ.filter (fun e => σ e = j), dp_table2_no_dp_partition_cost_int i e) -
     (∑ e ∈ Finset.univ.filter (fun e => σ e = k), dp_table2_no_dp_partition_cost_int i e)| ≤ 1

instance (σ : Fin 4 → Fin 3) : Decidable (dp_table2_no_dp_partition_is_dp_partition_int σ) := by
  unfold dp_table2_no_dp_partition_is_dp_partition_int
  infer_instance

instance : Decidable (∃ σ : Fin 4 → Fin 3, dp_table2_no_dp_partition_is_dp_partition_int σ) := by
  infer_instance

lemma dp_table2_no_dp_partition_no_dp_int :
    ¬ ∃ σ : Fin 4 → Fin 3, dp_table2_no_dp_partition_is_dp_partition_int σ := by
  decide

lemma dp_table2_no_dp_partition_cost_eq (i : Fin 3) (e : Fin 4) :
    dp_table2_cost i e = (dp_table2_no_dp_partition_cost_int i e : ℝ) := by
  fin_cases i <;> fin_cases e <;> norm_num [dp_table2_cost, dp_table2_no_dp_partition_cost_int]

lemma dp_table2_no_dp_partition_ciSup_le (i : Fin 3) : (⨆ e, dp_table2_cost i e) ≤ 1 := by
  apply ciSup_le
  intro e
  fin_cases i <;> fin_cases e <;> norm_num [dp_table2_cost]

lemma dp_table2_no_dp_partition_val_eq (i : Fin 3) (σ : Fin 4 → Fin 3) (j : Fin 3) :
    additive_valuation (dp_table2_cost i) (bundle_of σ j) =
      ((∑ e ∈ Finset.univ.filter (fun e => σ e = j), dp_table2_no_dp_partition_cost_int i e : ℤ) : ℝ) := by
  unfold additive_valuation bundle_of
  simp_rw [dp_table2_no_dp_partition_cost_eq]
  exact (map_sum (Int.castRingHom ℝ) (fun e => dp_table2_no_dp_partition_cost_int i e) (Finset.univ.filter (fun e => σ e = j))).symm

/-- No 3-partition is a discrete perfect partition for the 4-chore instance in Table 2 of arXiv:2612.46071. -/
theorem dp_table2_no_dp_partition : ¬ ∃ σ : Fin 4 → Fin 3, is_dp_partition dp_table2_cost σ := by
  rintro ⟨σ, hσ⟩
  apply dp_table2_no_dp_partition_no_dp_int
  use σ
  intro i j k
  have h := hσ i j k
  have h_le := dp_table2_no_dp_partition_ciSup_le i
  have h1 : |additive_valuation (dp_table2_cost i) (bundle_of σ j) -
             additive_valuation (dp_table2_cost i) (bundle_of σ k)| ≤ 1 :=
    h.trans h_le
  rw [dp_table2_no_dp_partition_val_eq, dp_table2_no_dp_partition_val_eq] at h1
  have h2 : |((∑ e ∈ Finset.univ.filter (fun e => σ e = j), dp_table2_no_dp_partition_cost_int i e : ℤ) : ℝ) -
             ((∑ e ∈ Finset.univ.filter (fun e => σ e = k), dp_table2_no_dp_partition_cost_int i e : ℤ) : ℝ)| =
            ((|∑ e ∈ Finset.univ.filter (fun e => σ e = j), dp_table2_no_dp_partition_cost_int i e -
              ∑ e ∈ Finset.univ.filter (fun e => σ e = k), dp_table2_no_dp_partition_cost_int i e| : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [h2] at h1
  exact_mod_cast h1
