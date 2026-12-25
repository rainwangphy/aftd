import AFTD.Prelude
import AFTD.Kb.Tcs.RainbowIndepGuaranteed
import AFTD.Kb.Tcs.SimpleGraphHasRainbowIndepSet

/-!
# rainbow_indep_diagonal_one

Topic: graphs   Node: 8da564564990

Provenance: formalization of a published result. Source: arXiv:2612.38967, Rainbow Independent Sets in Cycles and Graphs of Maximum Degree Two, Section 3

For all integers k ≥ 3, every family of 1 independent set of size 1 in any finite simple graph of maximum degree at most k has a rainbow independent set of size 1.
-/

/-- Base case n = 1: one independent set of size 1 guarantees a rainbow independent set of size 1. -/
theorem rainbow_indep_diagonal_one (k : ℕ) (hk : 3 ≤ k) :
    rainbow_indep_guaranteed k 1 1 1 := by
  intro V _ _ G _ _ I hI
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (hI 0).card_eq
  refine ⟨{v}, ?_, ?_⟩
  · constructor
    · simp [SimpleGraph.IsIndepSet]
    · simp
  · refine ⟨fun _ => (0 : Fin 1), ?_, ?_⟩
    · intro x y _
      exact Subsingleton.elim x y
    · intro x
      have hx : (x : V) = v := Finset.mem_singleton.mp x.2
      rw [hx]
      simp [hv]
