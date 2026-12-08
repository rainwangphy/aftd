import AFTD.Prelude
import AFTD.Kb.Tcs.IsPosetRealizer
import AFTD.Kb.Tcs.FiniteAbelianGroupSubgroupPosetDimensionFinite

/-!
# truncated_prufer_square_subgroup_poset_dimension_finite

Topic: combinatorics   Node: c413762db0c9

Provenance: helper lemma. arXiv:2612.07407 after Sec. 4

For any prime number p and any natural number n, the subgroup lattice of the direct product (ZMod (p ^ n)) × (ZMod (p ^ n)), ordered by inclusion, has finite Dushnik-Miller dimension: there exist a natural number d and a family of d linear orders on its additive subgroups realizing the inclusion order.
-/

/-- For any prime p and natural number n, the subgroup lattice of the truncated square (ℤ/p^nℤ)^2 ordered by inclusion has finite Dushnik-Miller dimension. -/
theorem truncated_prufer_square_subgroup_poset_dimension_finite (p n : ℕ) [hp : Fact p.Prime] :
    ∃ (d : ℕ) (R : Fin d → LinearOrder (AddSubgroup (ZMod (p ^ n) × ZMod (p ^ n)))),
      is_poset_realizer (· ≤ ·) R := by
  exact finite_abelian_group_subgroup_poset_dimension_finite (ZMod (p ^ n) × ZMod (p ^ n))
