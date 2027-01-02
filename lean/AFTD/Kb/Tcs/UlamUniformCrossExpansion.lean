import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLayoutNeighborExpansion
import AFTD.Kb.Tcs.UlamLayoutExpansionThin
import AFTD.Kb.Tcs.UlamFiniteProgram

/-!
# ulam_uniform_cross_expansion

Topic: combinatorics   Node: 3ccafd95d135

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276. Cross-family step of ulam_finite_program, see state/campaigns/ulam_anticode_conjecture/grouping-3959.md.

For every natural t at least 39 and every positive natural k there exists a positive natural M with UTest.Thin t t k M, the uniform cross-extension estimate in two distinct order slices on the same t marks.
-/

theorem ulam_uniform_cross_expansion :
    ∀ t : ℕ, 39 ≤ t → ∀ k : ℕ, 0 < k → ∃ M : ℕ, 0 < M ∧ UTest.Thin t t k M := by
  intro t ht k hk
  obtain ⟨M, hM, hexp⟩ := ulam_layout_neighbor_expansion t ht k hk
  exact ⟨M, hM, ulam_layout_expansion_thin hexp⟩
