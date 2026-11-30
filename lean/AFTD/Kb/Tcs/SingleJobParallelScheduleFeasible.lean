import AFTD.Prelude
import AFTD.Kb.Tcs.IsFeasibleParallelSchedule
import AFTD.Kb.Tcs.VectorSeqMaxEntryConstant

/-!
# single_job_parallel_schedule_feasible

Topic: approximation   Node: f375bdc90aad

Provenance: helper lemma. arXiv:2611.30731, Section 1

A single job scheduled on machine 0 on m ≥ 1 machines with completion time equal to its processing time forms a feasible parallel machine schedule.
-/

/-- A single job on m ≥ 1 machines scheduled at its processing time on machine 0 is feasible. -/
theorem single_job_parallel_schedule_feasible (m : ℕ) (hm : 1 ≤ m) (p : Fin 1 → ℝ) :
    is_feasible_parallel_schedule m p (fun _ => ⟨0, hm⟩) (fun _ => p 0) := by first | exact vector_seq_max_entry_constant | (apply vector_seq_max_entry_constant <;> assumption) | (apply vector_seq_max_entry_constant <;> simp_all) | simpa using vector_seq_max_entry_constant | (simp only [is_feasible_parallel_schedule] at *; first | exact vector_seq_max_entry_constant | (apply vector_seq_max_entry_constant <;> assumption) | (apply vector_seq_max_entry_constant <;> simp_all) | simpa using vector_seq_max_entry_constant)
