import AFTD.Prelude
import AFTD.Kb.Tcs.MediationNumber
import AFTD.Kb.Tcs.DigraphIsLoopless
import AFTD.Kb.Tcs.DigraphIsMediated
import AFTD.Kb.Tcs.DigraphMaxInDegree

/-!
# mediation_number_no_drop_at_one

Topic: combinatorics   Node: b999a07b08ad

Provenance: original. Related work: arXiv:2612.28217

The mediation number does not drop by two or more from n = 1 to n = 2, that is, it is not the case that mediation_number 2 + 2 ≤ mediation_number 1.
-/

/-- No drop of size at least two occurs between n = 1 and n = 2 in the mediation number. -/
theorem mediation_number_no_drop_at_one : ¬ (mediation_number 2 + 2 ≤ mediation_number 1) := by
  intro h
  have h1 : mediation_number 1 ≤ 0 := by
    unfold mediation_number
    apply Nat.sInf_le
    refine ⟨⟨fun _ _ => False⟩, ?_, ?_, ?_⟩
    · intro v hv
      exact hv
    · intro u v hne
      exact (hne (Subsingleton.elim u v)).elim
    · dsimp [digraph_max_in_degree, digraph_in_degree]
      simp
  omega
