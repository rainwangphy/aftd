import AFTD.Prelude

/-!
# avg_over_orderings

Topic: combinatorics   Node: 05359865d1f7

Provenance: helper lemma. step towards op_4224_variance_distinct_partial_sums_subquadratic

The uniform average of a rational-valued statistic over all orderings (bijections Fin |G| ≃ G) of the elements of a finite abelian group G, i.e. the sum over all bijections divided by |G|!.
-/

/-- Uniform average of a statistic over all bijections Fin |G| ≃ G. -/
def avg_over_orderings (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : (Fin (Fintype.card G) ≃ G) → ℚ) : ℚ := (∑ π : Fin (Fintype.card G) ≃ G, f π) / (Nat.factorial (Fintype.card G) : ℚ)
