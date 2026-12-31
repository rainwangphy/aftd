import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PbBundleVal

/-!
# pb_is_efx

Topic: fair_division   Node: 90f98c60fef7

Provenance: formalization of a published result. Source: arXiv:2612.48002 Definition 1

Given a finite type G with decidable equality and n agents indexed by Fin n, an allocation X : Fin n → Finset G is envy-free up to any good (EFX) under valuation profile v : Fin n → G → ℝ if for all distinct agents i, j : Fin n and every good g ∈ X j, pb_bundle_val (v i) (X j \ {g}) ≤ pb_bundle_val (v i) (X i).
-/

/-- An allocation is envy-free up to any good (EFX) under additive valuations v. -/
def pb_is_efx {n : ℕ} {G : Type*} [DecidableEq G] [Fintype G]
    (v : Fin n → G → ℝ) (X : Fin n → Finset G) : Prop := ∀ (i j : Fin n), i ≠ j → ∀ g ∈ X j, pb_bundle_val (v i) (X j \ {g}) ≤ pb_bundle_val (v i) (X i)
