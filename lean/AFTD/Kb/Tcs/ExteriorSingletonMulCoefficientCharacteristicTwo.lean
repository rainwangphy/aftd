import AFTD.Prelude
import AFTD.Kb.Tcs.ExteriorBasisSingletonMulCharacteristicTwo

/-!
# exterior_singleton_mul_coefficient_characteristic_two

Topic: combinatorics   Node: 8ab7357dc406

Provenance: helper lemma. Characteristic-two exterior coefficient recurrence toward https://arxiv.org/html/2607.17261v1, Section 3

Over a field of characteristic two, the coefficient of a squarefree exterior monomial T after left multiplication by the singleton basis element for j is the coefficient of T without j when j belongs to T, and zero otherwise.
-/

theorem exterior_singleton_mul_coefficient_characteristic_two
    (K : Type*) [Field K] [CharP K 2] (d : ℕ)
    (j : Fin d) (T : Finset (Fin d)) (x : ExteriorAlgebra K (Fin d → K)) :
    ((Pi.basisFun K (Fin d)).ExteriorAlgebra.coord T)
      ((Pi.basisFun K (Fin d)).ExteriorAlgebra {j} * x) =
      if j ∈ T then ((Pi.basisFun K (Fin d)).ExteriorAlgebra.coord (T.erase j)) x else 0 := by
  classical
  let b := (Pi.basisFun K (Fin d)).ExteriorAlgebra
  have hm : (b.coord T).comp (LinearMap.mulLeft K (b {j})) =
      if j ∈ T then b.coord (T.erase j) else 0 := by
    apply b.ext
    intro S
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [show b {j} * b S = if j ∈ S then 0 else b (insert j S) from
      exterior_basis_singleton_mul_characteristic_two K d j S]
    by_cases hjT : j ∈ T
    · by_cases hjS : j ∈ S
      · have hne : S ≠ T.erase j := by
          intro h
          subst S
          simpa using hjS
        simp [hjT, hjS, hne, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
      · have heq : insert j S = T ↔ S = T.erase j := by
          constructor
          · intro h
            rw [← h]
            simp [hjS]
          · intro h
            rw [h, Finset.insert_erase hjT]
        simp [hjT, hjS, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
        simp only [show (T = insert j S) ↔ (S = T.erase j) from eq_comm.trans heq]
    · have hne : insert j S ≠ T := by
        intro h
        apply hjT
        rw [← h]
        simp
      by_cases hjS : j ∈ S <;>
        simp [hjT, hjS, hne, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
  have hx := LinearMap.congr_fun hm x
  by_cases hjT : j ∈ T <;>
    simpa [b, hjT, LinearMap.comp_apply, LinearMap.mulLeft_apply] using hx
