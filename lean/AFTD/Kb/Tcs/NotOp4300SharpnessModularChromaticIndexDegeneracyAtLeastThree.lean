import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsDDegenerate
import AFTD.Kb.Tcs.SimpleGraphModularChromaticIndex
import AFTD.Kb.Tcs.ModularChromaticIndexThreeLeTwentyFour

/-!
# not_op_4300_sharpness_modular_chromatic_index_degeneracy_at_least_three

Topic: graphs   Node: 1139beda2f1d

Provenance: original. Related work: Negation of the all-parameter conjecture proposed here as OP-4300 from arXiv:2612.35798, Theorem 1.2. Graph-independent bounds are already recorded in Section 1. The fixed-d, sufficiently-large-k variant is separate.

It is false that for every natural d ≥ 3 and every natural k ≥ 3 there exist a natural n and a finite simple graph G on Fin n with decidable adjacency such that G is d-degenerate and its 1 mod k chromatic index is k + 2d − 2.
-/

theorem not_op_4300_sharpness_modular_chromatic_index_degeneracy_at_least_three :
    ¬ (∀ (d : ℕ) (_ : 3 ≤ d) (k : ℕ) (_ : 3 ≤ k),
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        simple_graph_is_d_degenerate G d ∧
        simple_graph_modular_chromatic_index G k = k + 2 * d - 2) := by
  intro hall
  obtain ⟨n,G,hdec,_,heq⟩ := hall 12 (by decide) 3 (by decide)
  have := modular_chromatic_index_three_le_twenty_four G
  omega
