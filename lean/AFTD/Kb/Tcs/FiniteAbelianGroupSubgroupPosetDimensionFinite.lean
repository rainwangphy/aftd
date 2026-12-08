import AFTD.Prelude
import AFTD.Kb.Tcs.IsPosetRealizer
import AFTD.Kb.Tcs.PosetDimension
import AFTD.Kb.Tcs.BipartiteSubgraphPosetDimensionPowLowerBound

/-!
# finite_abelian_group_subgroup_poset_dimension_finite

Topic: combinatorics   Node: 6e5791e69bc2

Provenance: formalization of a published result. Source: arXiv:2612.07407 Sec. 4 -- Finite-Dimensional Posets

For every finite abelian additive group A, the subgroup lattice of A, ordered by inclusion, has finite Dushnik-Miller dimension (there exist a natural number d and d linear orders on AddSubgroup A realizing the inclusion order).
-/

/-- For every finite abelian group, the subgroup lattice ordered by inclusion has finite Dushnik-Miller dimension. -/
theorem finite_abelian_group_subgroup_poset_dimension_finite (A : Type*) [AddCommGroup A] [Finite A] :
    ∃ (d : ℕ) (R : Fin d → LinearOrder (AddSubgroup A)), is_poset_realizer (· ≤ ·) R := by
  classical
  have : Fintype (AddSubgroup A) := Fintype.ofFinite (AddSubgroup A)
  have hpo : IsPartialOrder (AddSubgroup A) (· ≤ ·) := {
    refl := le_refl
    trans := fun _ _ _ => le_trans
    antisymm := fun _ _ => le_antisymm
  }
  obtain ⟨R, hR⟩ := bspd_hexists_realizer_of_poset_dimension (Fintype.card (AddSubgroup A)) rfl hpo
  exact ⟨_, R, hR⟩
