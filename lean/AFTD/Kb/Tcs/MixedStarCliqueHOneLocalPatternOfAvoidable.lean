import AFTD.Prelude
import AFTD.Kb.Tcs.MixedStarCliqueAvoidable
import AFTD.Kb.Tcs.DeletionGraphHasLocalPattern
import AFTD.Kb.Tcs.HasColoredCliqueRamseyThreshold
import AFTD.Kb.Tcs.StarTupleS
import AFTD.Kb.Tcs.StarTupleH
import AFTD.Kb.Tcs.MixedStarCliqueOddHIsolateFreeSetOfAvoidable
import AFTD.Kb.Tcs.ColoredClique

/-!
# mixed_star_clique_h_one_local_pattern_of_avoidable

Topic: combinatorics   Node: 05de2adf872a

Provenance: original. Related work: Partial answer to OP-3005. arXiv:2612.04750 (Edge Deletion in Multicolor Ramsey Problems for Stars and Complete Graphs), Section 2 and Theorem 2.3 proves this implication only under |supp(F)| ≤ 2S+2 and makes no sharpness claim for that bound.

Necessity of the local criterion without any support bound, when exactly one star has odd degree capacity. Let p : ℕ, t : Fin p → ℕ with t i ≥ 2 for all i, C_B a type, B : Set (ColoredClique C_B) and b : ℕ with has_colored_clique_ramsey_threshold B b. The binders p, t, C_B, B, b are explicit, in this order, and C_B : Type* lives in an arbitrary universe. Assume star_tuple_h t = 1. Let F be any simple graph on Fin ((star_tuple_S t + 1) * (b - 1) + 1) (no hypothesis on its support). If the complement Fᶜ (that is, K_N - E(F)) satisfies mixed_star_clique_avoidable t B Fᶜ, then deletion_graph_has_local_pattern F (star_tuple_S t + 2) ((star_tuple_S t + 2 + star_tuple_h t) / 2) holds (natural-number division, written with star_tuple_h t, not the literal 1): some set U of S+2 vertices has F[U] without isolated vertices and with at least (S+2+h)/2 edges.
-/

theorem mixed_star_clique_h_one_local_pattern_of_avoidable
    (p : ℕ) (t : Fin p → ℕ) (C_B : Type*) (B : Set (ColoredClique C_B)) (b : ℕ)
    (ht : ∀ i, 2 ≤ t i) (hh : star_tuple_h t = 1)
    (hB : has_colored_clique_ramsey_threshold B b)
    (F : SimpleGraph (Fin ((star_tuple_S t + 1) * (b - 1) + 1)))
    (hav : mixed_star_clique_avoidable t B Fᶜ) :
    deletion_graph_has_local_pattern F (star_tuple_S t + 2)
      ((star_tuple_S t + 2 + star_tuple_h t) / 2) := by
  rw [hh]
  exact mixed_star_clique_odd_h_isolate_free_set_of_avoidable p t C_B B b ht (by rw [hh]) hB F hav
