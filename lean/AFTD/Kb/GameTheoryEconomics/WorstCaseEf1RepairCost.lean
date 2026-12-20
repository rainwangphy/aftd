import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsSingleDiscountPerturbation
import AFTD.Kb.GameTheoryEconomics.IsEf1Goods
import AFTD.Kb.GameTheoryEconomics.AllocationDist

/-!
# worst_case_ef1_repair_cost

Topic: fair_division   Node: b4dfedd18bb9

Provenance: formalization of a published result. Source: arXiv:2612.18859, OP-4061

For discount factor d : ℝ and m indivisible goods Fin m, the worst-case EF1 repair cost R_d(m) : ℝ is the real number defined as the supremum sSup of all r : ℝ such that there exist valuation profiles v, v' : Fin 2 → Fin m → ℝ and an allocation A : Fin m → Fin 2 satisfying (∀ i g, 0 ≤ v i g), is_ef1_goods v A, is_single_discount_perturbation d v v' A, and r = sInf ((fun B => (allocation_dist A B : ℝ)) '' { B : Fin m → Fin 2 | is_ef1_goods v' B }).
-/

/-- Worst-case repair distance R_d(m) to restore EF1 after a single discount. -/
noncomputable def worst_case_ef1_repair_cost (d : ℝ) (m : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ (v v' : Fin 2 → Fin m → ℝ) (A : Fin m → Fin 2),
    (∀ i g, 0 ≤ v i g) ∧ is_ef1_goods v A ∧
    is_single_discount_perturbation d v v' A ∧
    r = sInf ((fun B => (allocation_dist A B : ℝ)) '' { B | is_ef1_goods v' B }) }
