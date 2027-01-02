import AFTD.Prelude
import AFTD.Kb.Tcs.IsDeletionFeasible

/-!
# deletion_feasible_one

Topic: information   Node: a8c33c3a1691

Provenance: helper lemma. scout/2612-50645-intersection-sizes-of-binary-deletion-balls-settling-a-conj.md:1120

For every alphabet size $q \ge 2$ and radius $t$, the integer $1$ is $(q, t)$-deletion-feasible.
-/

/-- For every alphabet size q ≥ 2 and radius t, the intersection size 1 is (q, t)-deletion-feasible. -/
theorem deletion_feasible_one (q t : ℕ) (hq : 2 ≤ q) :
    is_deletion_feasible q t 1 := by
  dsimp [is_deletion_feasible]
  refine ⟨le_rfl, t, le_rfl, ?_⟩
  refine ⟨List.replicate t ⟨0, by omega⟩, List.replicate t ⟨1, by omega⟩, ?_, ?_, ?_, ?_⟩
  · exact List.length_replicate
  · exact List.length_replicate
  · intro w hw1 hw2
    cases w with
    | nil => simp
    | cons x xs =>
      have h1 : x ∈ List.replicate t (⟨0, by omega⟩ : Fin q) := hw1.subset List.mem_cons_self
      have h2 : x ∈ List.replicate t (⟨1, by omega⟩ : Fin q) := hw2.subset List.mem_cons_self
      rw [List.mem_replicate] at h1 h2
      have : (⟨0, by omega⟩ : Fin q) = ⟨1, by omega⟩ := by
        rw [← h1.2, ← h2.2]
      have h01 : (0 : ℕ) = 1 := by
        injection this
      omega
  · rw [Nat.sub_self, List.sublistsLen_zero, List.sublistsLen_zero]
    simp
