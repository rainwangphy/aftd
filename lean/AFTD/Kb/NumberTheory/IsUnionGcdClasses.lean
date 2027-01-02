import AFTD.Prelude

/-!
# is_union_gcd_classes

Topic: elementary_number_theory   Node: b50767c7c849

Provenance: formalization of a published result. Source: arXiv:2612.49489, (1.2)

A set S of positive integers is a union of gcd classes modulo M if there exists a set D of divisors of M such that S is the union over d in D of the sets of positive integers m with gcd(m, M) = d.
-/

/-- A set S ⊆ ℕ is a union of gcd classes modulo M if it is a union of {m > 0 | gcd(m, M) = d} over divisors d of M. -/
def is_union_gcd_classes (M : ℕ) (S : Set ℕ) : Prop :=
  ∃ D : Set ℕ, (∀ d ∈ D, d ∣ M) ∧ S = ⋃ d ∈ D, {m : ℕ | 0 < m ∧ Nat.gcd m M = d}
