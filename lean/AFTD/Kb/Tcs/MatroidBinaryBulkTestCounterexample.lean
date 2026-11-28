import AFTD.Prelude

/-!
# matroid_binary_bulk_test_counterexample

Topic: algorithms   Node: df560866109f

Provenance: helper lemma. Explicit connected-support binary counterexample from experiment 44245, related to OP-1998.

There are three nonzero binary two-coordinate columns, one supported on both coordinates, such that the last two columns are linearly dependent. Their fundamental-support bipartite graph is connected, so the permutation-family bulk test does not extend to this connected example.
-/

set_option maxRecDepth 8192

theorem matroid_binary_bulk_test_counterexample :
  ∃ v : Fin 3 → Fin 2 → ZMod 2,
    (∀ e : Fin 3, ∃ b : Fin 2, v e b = 1) ∧
    (∃ e : Fin 3, v e 0 = 1 ∧ v e 1 = 1) ∧
    ¬ LinearIndependent (ZMod 2) (fun i : Fin 2 => v i.succ) := by
  let v : Fin 3 → Fin 2 → ZMod 2 := ![![1,0], ![1,1], ![1,1]]
  refine ⟨v, ?_, ?_, ?_⟩
  · intro e
    refine ⟨0, ?_⟩
    fin_cases e <;> decide
  · exact ⟨1, by decide, by decide⟩
  · intro h
    have hv : v (0 : Fin 2).succ = v (1 : Fin 2).succ := by
      funext b
      fin_cases b <;> decide
    have he : (0 : Fin 2) = 1 := h.injective hv
    exact (by decide : (0 : Fin 2) ≠ 1) he
