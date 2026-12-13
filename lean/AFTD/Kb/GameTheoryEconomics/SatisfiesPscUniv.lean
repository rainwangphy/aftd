import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SatisfiesPsc

/-!
# satisfies_psc_univ

Topic: social_choice   Node: dc5a405afa07

Provenance: helper lemma. arXiv:2612.13647, Section 2

For any preference profile and target size k, the full candidate set Finset.univ satisfies Proportionality for Solid Coalitions.
-/

/-- The full candidate set satisfies Proportionality for Solid Coalitions for any target committee size. -/
theorem satisfies_psc_univ {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (P : V → C → C → Prop) (k : ℕ) :
    satisfies_psc P k (Finset.univ : Finset C) := by
  intro l S T hS hsolid
  rw [Finset.univ_inter]
  exact min_le_right _ _
