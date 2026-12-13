import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PscReconfigGraph
import AFTD.Kb.GameTheoryEconomics.SatisfiesPsc

/-!
# psc_reconfig_adj_of_swap

Topic: social_choice   Node: 19b1bc30216c

Provenance: helper lemma. arXiv:2612.13647 Section 2 and Section 3

Let P be a preference profile over candidates C and k a target committee size. If W₁ and W₂ are size-k committees satisfying PSC such that W₂ is obtained from W₁ by adding a candidate y and removing a candidate x ∈ W₁, then W₁ and W₂ are adjacent in the reconfiguration graph psc_reconfig_graph P k.
-/

/-- Replacing one candidate in a PSC committee with another candidate produces an adjacent vertex in the PSC reconfiguration graph. -/
theorem psc_reconfig_adj_of_swap
    {V C : Type*} [Fintype V] [DecidableEq C]
    (P : V → C → C → Prop) (k : ℕ)
    (W₁ W₂ : {W : Finset C // W.card = k ∧ satisfies_psc P k W})
    (y x : C) (hx : x ∈ W₁.1)
    (h_eq : W₂.1 = (W₁.1 ∪ {y}) \ {x}) :
    (psc_reconfig_graph P k).Adj W₁ W₂ := by
  show (W₁.1 \ W₂.1).card = 1
  rw [h_eq]
  have hdiff : W₁.1 \ ((W₁.1 ∪ {y}) \ {x}) = {x} := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, h⟩
      by_contra hne
      exact h ⟨Or.inl ha, hne⟩
    · rintro rfl
      exact ⟨hx, fun h => h.2 rfl⟩
  rw [hdiff]
  simp
