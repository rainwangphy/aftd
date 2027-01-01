import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsProp1ThreeSenses
import AFTD.Kb.GameTheoryEconomics.OnlineAllocation

/-!
# has_online_simultaneous_prop1

Topic: fair_division   Node: 9bdabf4c0a95

Provenance: formalization of a published result. Source: arXiv:2612.48210 Section 2

There exists a deterministic online algorithm alg : (Fin n → ℝ) → (Fin n → ℝ) → List (Fin n → ℝ) → Fin n such that for all m : ℕ and all instances v : Fin n → Fin m → ℝ, the allocation online_allocation alg v satisfies is_prop1_three_senses v (online_allocation alg v).
-/

/-- Existence of an online algorithm achieving simultaneous PROP1 in all three senses with known totals. -/
def has_online_simultaneous_prop1 (n : ℕ) : Prop := ∃ alg : (Fin n → ℝ) → (Fin n → ℝ) → List (Fin n → ℝ) → Fin n,
    ∀ (m : ℕ) (v : Fin n → Fin m → ℝ), is_prop1_three_senses v (online_allocation alg v)
