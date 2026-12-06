import AFTD.Prelude

/-!
# bruhat_le

Topic: combinatorics   Node: aebe012ff263

Provenance: formalization of a published result. Source: arXiv:2612.04841 Def 2.2

The Bruhat order on the symmetric group Equiv.Perm (Fin n) is the reflexive transitive closure of the relation where two permutations differ by right multiplication by a transposition and the second permutation has strictly more inversions than the first.
-/

/-- The Bruhat order on the symmetric group of Fin n, defined as the reflexive transitive closure of covers by transpositions that increase the number of inversions. -/
def bruhat_le {n : ℕ} (u v : Equiv.Perm (Fin n)) : Prop := Relation.ReflTransGen (fun a b => (a⁻¹ * b).IsSwap ∧
    (Finset.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ a p.2 < a p.1) Finset.univ).card <
    (Finset.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ b p.2 < b p.1) Finset.univ).card) u v
