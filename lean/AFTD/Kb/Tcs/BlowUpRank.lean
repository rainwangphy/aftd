import AFTD.Prelude

/-!
# blow_up_rank

Topic: algebraic_complexity   Node: 051f4330fde7

Provenance: formalization of a published result. Source: scout/2611-31963-blow-up-size-for-the-noncommutative-rank-of-linear-symbolic.md:278

For an explicit field F, implicit dimensions a and b, an arbitrary finite indexing type ι, a positive integer k, and a family of rectangular matrices A : ι → Matrix (Fin a) (Fin b) F, blow_up_rank F k A is the rank of the matrix sum over i in ι of Matrix.kronecker (A i mapped into the fraction field of MvPolynomial (ι × Fin k × Fin k) F) and the k × k matrix whose (p, q)-th entry is the variable (i, p, q).
-/

/-- The rank of the k-th blow-up sum of A_i ⊗ X_i over the rational function field in the matrix entries. -/
noncomputable def blow_up_rank (F : Type) [Field F] {a b : ℕ} {ι : Type} [Fintype ι] (k : ℕ)
    (A : ι → Matrix (Fin a) (Fin b) F) : ℕ := Matrix.rank (∑ i : ι,
    Matrix.kronecker
      ((A i).map (algebraMap F (FractionRing (MvPolynomial (ι × Fin k × Fin k) F))))
      (fun p q => algebraMap (MvPolynomial (ι × Fin k × Fin k) F)
        (FractionRing (MvPolynomial (ι × Fin k × Fin k) F)) (MvPolynomial.X (i, p, q))))
