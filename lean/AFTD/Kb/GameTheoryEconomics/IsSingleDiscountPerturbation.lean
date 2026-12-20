import AFTD.Prelude

/-!
# is_single_discount_perturbation

Topic: fair_division   Node: 15c2ebeb64b0

Provenance: formalization of a published result. Source: arXiv:2612.18859, OP-4061

For two agents Fin 2 and m indivisible goods Fin m, a valuation profile v' : Fin 2 → Fin m → ℝ is a single discount perturbation by factor d : ℝ of v : Fin 2 → Fin m → ℝ at an allocation A : Fin m → Fin 2 if there exists a good g : Fin m assigned to agent 0 (A g = 0) such that agent 0 has positive value v 0 g > 0, v' 0 g = v 0 g / d, and for every agent-good pair (i', g') ≠ (0, g), v' i' g' = v i' g'.
-/

/-- Perturbation dividing the first agent's positive value for one owned good by d. -/
def is_single_discount_perturbation (d : ℝ) {m : ℕ}
    (v v' : Fin 2 → Fin m → ℝ) (A : Fin m → Fin 2) : Prop :=
  ∃ g : Fin m, A g = 0 ∧ 0 < v 0 g ∧ v' 0 g = v 0 g / d ∧
    ∀ (i' : Fin 2) (g' : Fin m), (i', g') ≠ (0, g) → v' i' g' = v i' g'
