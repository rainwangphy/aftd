import AFTD.Prelude

/-!
# g_star

Topic: graphs   Node: f034a433374c

Provenance: formalization of a published result. Source: arXiv:2612.10969, Section 4

The graph G* on Fin 96 defined as the join of a complete graph K_86 with the disjoint union of the complete tripartite graph K_{6,2,1} and an isolated vertex K_1.
-/

/-- The graph G* on 96 vertices obtained as the join of K_86 with the disjoint union of K_{6,2,1} and K_1. -/
def g_star : SimpleGraph (Fin 96) := {
  Adj := fun i j => i ≠ j ∧ (
    (i.val < 86 ∨ j.val < 86) ∨
    (i.val < 95 ∧ j.val < 95 ∧
      ¬ (86 ≤ i.val ∧ i.val < 92 ∧ 86 ≤ j.val ∧ j.val < 92) ∧
      ¬ (92 ≤ i.val ∧ i.val < 94 ∧ 92 ≤ j.val ∧ j.val < 94) ∧
      ¬ (i.val = 94 ∧ j.val = 94)))
  symm := ⟨by
    intro u v h
    rcases h with ⟨hne, h1 | h2⟩
    · refine ⟨hne.symm, Or.inl (h1.symm)⟩
    · refine ⟨hne.symm, Or.inr ⟨h2.2.1, h2.1, ?_, ?_, ?_⟩⟩
      · intro ⟨ha, hb, hc, hd⟩; exact h2.2.2.1 ⟨hc, hd, ha, hb⟩
      · intro ⟨ha, hb, hc, hd⟩; exact h2.2.2.2.1 ⟨hc, hd, ha, hb⟩
      · intro ⟨ha, hb⟩; exact h2.2.2.2.2 ⟨hb, ha⟩⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩
}
