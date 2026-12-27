import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsConnectedVertexSet
import AFTD.Kb.GameTheoryEconomics.BoobyTrapMixedAttack
import AFTD.Kb.GameTheoryEconomics.BoobyTrapPolyTimeApproxAlgorithm

/-!
# not_op_4400_strictly_better_poly_time_approx

Topic: combinatorial_games   Node: 3eb5fd243a7c

Provenance: original. Related work: refutes `op_4400_strictly_better_poly_time_approx`

The statement `op_4400_strictly_better_poly_time_approx` is false: The type `BoobyTrapPolyTimeApproxAlgorithm c` is empty for every real number `c`.

Specifically, the structure field `compute_attack` requires a function:
  `compute_attack : (n : ℕ) → (G : SimpleGraph (Fin n)) → (Fin n → ℚ) → BoobyTrapMixedAttack G × ℕ`
which must evaluate for all `n : ℕ`, including `n = 0`.
When `n = 0`, the graph is on vertex type `Fin 0`. For any `σ : BoobyTrapMixedAttack (G : SimpleGraph (Fin 0))`, each `S ∈ σ.support` satisfies `is_connected_vertex_set G S`, which by definition means `(G.induce S).Connected`. By `SimpleGraph.Connected.nonempty`, this requires `Nonempty S`, which is impossible for subsets of `Fin 0`. Consequently, `σ.support = ∅`. But `σ.prob_sum` requires `∑ S ∈ σ.support, σ.prob S = 1`, so `0 = 1`, a contradiction.

Therefore `BoobyTrapMixedAttack (⊥ : SimpleGraph (Fin 0))` is empty (`IsEmpty`), meaning no function `compute_attack` can exist. Thus `BoobyTrapPolyTimeApproxAlgorithm c` is uninhabited for all `c : ℝ`, and no such `c` exists.
-/

theorem not_op_4400_strictly_better_poly_time_approx : ¬ (∃ c > (8 : ℝ) / (10 - Real.sqrt 2), Nonempty (BoobyTrapPolyTimeApproxAlgorithm c)) := by
  have h_empty : ∀ G : SimpleGraph (Fin 0), IsEmpty (BoobyTrapMixedAttack G) := by
    intro G
    refine ⟨fun σ => ?_⟩
    have h_supp : σ.support = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS
      have hc := σ.connected S hS
      have hne : Nonempty S := SimpleGraph.Connected.nonempty hc
      rcases hne with ⟨⟨x, _⟩⟩
      exact x.elim0
    have h_sum := σ.prob_sum
    rw [h_supp, Finset.sum_empty] at h_sum
    norm_num at h_sum
  intro ⟨c, hc, ⟨alg⟩⟩
  have p := (alg.compute_attack 0 ⊥ (fun _ => 0)).1
  exact (h_empty ⊥).false p
