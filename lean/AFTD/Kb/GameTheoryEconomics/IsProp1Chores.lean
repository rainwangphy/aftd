import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.ChoresTotal
import AFTD.Kb.GameTheoryEconomics.MaxChoreInside

/-!
# is_prop1_chores

Topic: fair_division   Node: 680a8db128f7

Provenance: formalization of a published result. Source: arXiv:2612.48210 Definition 2.2

An allocation σ : Fin m → Fin n of items Fin m to n agents with valuations v : Fin n → Fin m → ℝ is PROP1 on chores if for every agent i : Fin n, chores_total (v i) (bundle_of σ i) - max_chore_inside (v i) (bundle_of σ i) ≤ chores_total (v i) Finset.univ / n.
-/

/-- PROP1 on chores: each agent receives at most 1/n of total chores up to one chore. -/
def is_prop1_chores {m n : ℕ} (v : Fin n → Fin m → ℝ) (σ : Fin m → Fin n) : Prop := ∀ i : Fin n,
    chores_total (v i) (bundle_of σ i) - max_chore_inside (v i) (bundle_of σ i) ≤
      chores_total (v i) Finset.univ / n
