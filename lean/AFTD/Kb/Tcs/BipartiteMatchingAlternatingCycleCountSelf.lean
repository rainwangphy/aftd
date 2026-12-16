import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteMatchingAlternatingCycleCount
import AFTD.Kb.Tcs.BipartiteMatchingIsAlternatingCycle
import AFTD.Kb.Tcs.Order

/-!
# bipartite_matching_alternating_cycle_count_self

Topic: combinatorics   Node: 7682bae09a0c

Provenance: formalization of a published result. Source: arXiv:2612.20852 Section 2

For any graph P on U ⊕ V, the number of alternating cycles in the symmetric difference of P with itself is zero.
-/

/-- c(P, P) = 0 for any matching P. -/
lemma bipartite_matching_alternating_cycle_count_self {U V : Type*} (P : SimpleGraph (U ⊕ V)) :
    bipartite_matching_alternating_cycle_count P P = 0 := by
  classical
  rw [bipartite_matching_alternating_cycle_count]
  have hpf : symmDiff P P = ⊥ := by
    ext x y
    simp [symmDiff, SimpleGraph.bot_adj]
  have : IsEmpty { C : (symmDiff P P).ConnectedComponent //
      bipartite_matching_is_alternating_cycle P P C } := by
    constructor
    rintro ⟨C, hC⟩
    obtain ⟨v, hv⟩ := C.nonempty_supp
    have h2 := hC v hv
    rw [hpf] at h2
    have hne : (⊥ : SimpleGraph (U ⊕ V)).neighborSet v = ∅ := by
      ext w
      simp [SimpleGraph.mem_neighborSet]
    rw [hne] at h2
    simp at h2
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
