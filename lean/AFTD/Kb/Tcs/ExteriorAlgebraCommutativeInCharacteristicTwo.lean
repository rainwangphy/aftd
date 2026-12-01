import AFTD.Prelude

/-!
# exterior_algebra_commutative_in_characteristic_two

Topic: combinatorics   Node: 28935bddb509

Provenance: helper lemma. Characteristic-two square-zero algebra in https://arxiv.org/html/2607.17261v1, Section 3

Over a field of characteristic two, any two elements of an exterior algebra commute.
-/

theorem exterior_algebra_commutative_in_characteristic_two
    (K : Type*) [Field K] [CharP K 2]
    (M : Type*) [AddCommGroup M] [Module K M]
    (a b : ExteriorAlgebra K M) : Commute a b := by
  letI : CharP (ExteriorAlgebra K M) 2 :=
    charP_of_injective_algebraMap (ExteriorAlgebra.algebraMap_leftInverse (R := K) M).injective 2
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => exact Algebra.commutes r b
  | ι x =>
    induction b using ExteriorAlgebra.induction with
    | algebraMap r => exact (Algebra.commutes r _).symm
    | ι y =>
      have h := ExteriorAlgebra.ι_add_mul_swap (R := K) x y
      have h' := eq_neg_of_add_eq_zero_left h
      change ExteriorAlgebra.ι K x * ExteriorAlgebra.ι K y =
        ExteriorAlgebra.ι K y * ExteriorAlgebra.ι K x
      simpa only [CharTwo.neg_eq] using h'
    | mul a b ha hb => exact ha.mul_right hb
    | add a b ha hb => exact ha.add_right hb
  | mul a b ha hb => exact ha.mul_left hb
  | add a b ha hb => exact ha.add_left hb
