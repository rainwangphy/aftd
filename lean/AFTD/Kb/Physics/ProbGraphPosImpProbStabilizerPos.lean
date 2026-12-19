import AFTD.Prelude
import AFTD.Kb.Physics.ExtractableGhzContent
import AFTD.Kb.Physics.ProbGraphTuple
import AFTD.Kb.Physics.LagrangianSubspaces
import AFTD.Kb.Physics.GraphSubspaceIsLagrangian
import AFTD.Kb.Physics.TripartiteGraphMatrices
import AFTD.Kb.Physics.GraphSubspace
import AFTD.Kb.Physics.BipartiteCutEntropy
import AFTD.Kb.Physics.ProbStabilizerTuple
import AFTD.Kb.Physics.TripartiteStateProfile

/-!
# prob_graph_pos_imp_prob_stabilizer_pos

Topic: quantum_mechanics   Node: 9ad6bdf28bfc

Provenance: formalization of a published result. Source: arXiv:2608.03102, §III

For any prime p, dimension N, finsets A, B, C of Fin N, and 4-tuple t : ℕ × ℕ × ℕ × ℕ, if prob_graph_tuple p N A B C t > 0 then prob_stabilizer_tuple p N A B C t > 0.
-/

/-- Every tuple occurring in ensemble G also occurs in ensemble S. -/
theorem prob_graph_pos_imp_prob_stabilizer_pos (p N : ℕ) [Fact p.Prime]
    (A B C : Finset (Fin N)) (t : ℕ × ℕ × ℕ × ℕ)
    (hG : prob_graph_tuple p N A B C t > 0) :
    prob_stabilizer_tuple p N A B C t > 0 := by
  let Sg : Finset (Matrix (Fin N) (Fin N) (ZMod p)) :=
    {Γ ∈ tripartite_graph_matrices p N A B C |
      (bipartite_cut_entropy p N (graph_subspace p N Γ) A,
       bipartite_cut_entropy p N (graph_subspace p N Γ) B,
       bipartite_cut_entropy p N (graph_subspace p N Γ) C,
       extractable_ghz_content p N (graph_subspace p N Γ) A B C) = t}
  have hG' : (0 : ℚ) < (Sg.card : ℚ) /
      ((tripartite_graph_matrices p N A B C).card : ℚ) := hG
  have hDg_nonneg : (0 : ℚ) ≤ ((tripartite_graph_matrices p N A B C).card : ℚ) := by
    positivity
  have hnum_pos : (0 : ℚ) < (Sg.card : ℚ) := by
    by_contra hcon
    have hle : (Sg.card : ℚ) ≤ 0 := by linarith
    have hdiv : (Sg.card : ℚ) /
        ((tripartite_graph_matrices p N A B C).card : ℚ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hle hDg_nonneg
    linarith
  have hSg_card : 0 < Sg.card := by exact_mod_cast hnum_pos
  obtain ⟨Γ, hΓ⟩ := Finset.card_pos.mp hSg_card
  rw [Finset.mem_filter] at hΓ
  obtain ⟨hΓmem, hΓprof⟩ := hΓ
  have hΓprop : Γ.IsSymm ∧ (∀ i : Fin N, Γ i i = 0) ∧
      ∀ i j : Fin N, i ∈ A ∧ j ∈ A ∨ i ∈ B ∧ j ∈ B ∨ i ∈ C ∧ j ∈ C →
        Γ i j = 0 := by
    simpa only [tripartite_graph_matrices, Finset.mem_filter, Finset.mem_univ,
      true_and] using hΓmem
  have hsymm : Γ.IsSymm := hΓprop.1
  let L : Submodule (ZMod p) ((Fin N → ZMod p) × (Fin N → ZMod p)) :=
    graph_subspace p N Γ
  have hLag : L ∈ lagrangian_subspaces p N := graph_subspace_is_lagrangian p N Γ hsymm
  have hLprof : tripartite_state_profile p N A B C L = t := hΓprof
  have hcard_stab : 0 < ({L ∈ lagrangian_subspaces p N |
      (bipartite_cut_entropy p N L A, bipartite_cut_entropy p N L B,
       bipartite_cut_entropy p N L C,
       extractable_ghz_content p N L A B C) = t} : Finset _).card := by
    apply Finset.card_pos.mpr
    refine ⟨L, ?_⟩
    simp only [Finset.mem_filter]
    exact ⟨hLag, hLprof⟩
  have hcard_lag : 0 < (lagrangian_subspaces p N).card :=
    Finset.card_pos.mpr ⟨L, hLag⟩
  show (0 : ℚ) < ({L ∈ lagrangian_subspaces p N |
      (bipartite_cut_entropy p N L A, bipartite_cut_entropy p N L B,
       bipartite_cut_entropy p N L C,
       extractable_ghz_content p N L A B C) = t} : Finset _).card /
      ((lagrangian_subspaces p N).card : ℚ)
  exact div_pos (by exact_mod_cast hcard_stab) (by exact_mod_cast hcard_lag)
