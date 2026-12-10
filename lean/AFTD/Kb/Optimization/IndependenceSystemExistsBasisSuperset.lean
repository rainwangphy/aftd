import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsIndependenceSystem

/-!
# independence_system_exists_basis_superset

Topic: submodular   Node: 35c80fa71644

Provenance: helper lemma. arXiv:2612.12415 Appendix A

Let α be a type with decidable equality. In an independence system I on Finset α, for any finite subsets U and X of α such that X ⊆ U and I X, there exists a finite subset B of α such that B ⊆ U, I B, B is maximal among independent subsets of U (for all B' ⊆ U with I B' and B ⊆ B', B' = B), and X ⊆ B.
-/

open Finset in
/-- Every feasible subset in a finite independence system extends to a basis (inclusion-maximal feasible subset). -/
theorem independence_system_exists_basis_superset {α : Type*} [DecidableEq α]
    (I : Finset α → Prop) (hI : is_independence_system I)
    (U X : Finset α) (hXU : X ⊆ U) (hIX : I X) :
    ∃ B : Finset α, B ⊆ U ∧ I B ∧ (∀ B' : Finset α, B' ⊆ U → I B' → B ⊆ B' → B' = B) ∧ X ⊆ B := by
  classical
  let s : Finset (Finset α) := U.powerset.filter (fun B => I B ∧ X ⊆ B)
  have hs : s.Nonempty := by
    refine ⟨X, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hXU, hIX, subset_rfl⟩
  obtain ⟨B, hBmem, hBmax⟩ := Finset.exists_maximal (s := s) hs
  rw [Finset.mem_filter, Finset.mem_powerset] at hBmem
  rcases hBmem with ⟨hBU, hIB, hXB⟩
  refine ⟨B, hBU, hIB, ?_, hXB⟩
  intro B' hB'U hIB' hBB'
  have hB'mem : B' ∈ s := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hB'U, hIB', hXB.trans hBB'⟩
  have hle : B' ⊆ B := hBmax hB'mem hBB'
  exact subset_antisymm hle hBB'
