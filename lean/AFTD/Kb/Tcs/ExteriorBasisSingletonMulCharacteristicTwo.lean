import AFTD.Prelude

/-!
# exterior_basis_singleton_mul_characteristic_two

Topic: combinatorics   Node: a61eac4c1224

Provenance: helper lemma. Characteristic-two specialization of the exterior basis multiplication law in Mathlib, toward https://arxiv.org/html/2607.17261v1, Section 3

Over a field of characteristic two, multiplying a squarefree exterior basis element by the singleton basis element for j yields zero if j is already present and otherwise yields the basis element indexed by inserting j.
-/

theorem exterior_basis_singleton_mul_characteristic_two
    (K : Type*) [Field K] [CharP K 2] (d : ℕ) (j : Fin d) (S : Finset (Fin d)) :
    (Pi.basisFun K (Fin d)).ExteriorAlgebra {j} * (Pi.basisFun K (Fin d)).ExteriorAlgebra S =
      if j ∈ S then 0 else (Pi.basisFun K (Fin d)).ExteriorAlgebra (insert j S) := by
  classical
  let A := ExteriorAlgebra K (Fin d → K)
  letI : CharP A 2 :=
    charP_of_injective_algebraMap (ExteriorAlgebra.algebraMap_leftInverse
      (R := K) (Fin d → K)).injective 2
  let b := Pi.basisFun K (Fin d)
  let s : Set.powersetCard (Fin d) 1 := ⟨{j}, by simp⟩
  let t : Set.powersetCard (Fin d) S.card := ⟨S, rfl⟩
  by_cases hj : j ∈ S
  · have hd : ¬ Disjoint s.val t.val := by simpa [s, t] using hj
    have h := ExteriorAlgebra.basis_mul_of_not_disjoint b s t hd
    simpa [b, s, t, hj] using h
  · have hd : Disjoint s.val t.val := by simpa [s, t] using hj
    have h := ExteriorAlgebra.basis_mul_of_disjoint b s t hd
    rcases Int.units_eq_one_or (Set.powersetCard.permOfDisjoint hd).sign with hsign | hsign
    · simpa [b, s, t, hj, hsign] using h
    · simpa [b, s, t, hj, hsign, CharTwo.neg_eq] using h
