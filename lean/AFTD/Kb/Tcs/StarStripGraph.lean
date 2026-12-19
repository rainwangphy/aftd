import AFTD.Prelude

/-!
# star_strip_graph

Topic: graphs   Node: 77e3a15b5bde

Provenance: helper lemma. OP-3848, generalizing the five-star exception to study external bisections.

A chain of n stars indexed from zero. Each has a centre at coordinate zero and leaves at coordinates 1, 2, 3. Join corresponding leaves of consecutive stars and add edges from leaf a in the last star to leaf b in the first whenever R a b holds. Symmetrize and remove loops.
-/

/-- A chain of n stars indexed from zero. Each has a centre at coordinate zero and leaves at coordinates 1, 2, 3. Join corresponding leaves of consecutive stars and add edges from leaf a in the last star to leaf b in the first whenever R a b holds. Symmetrize and remove loops. -/
def star_strip_graph (n : ℕ) (R : Fin 4 → Fin 4 → Prop) : SimpleGraph (Fin n × Fin 4) :=
  SimpleGraph.fromRel fun x y =>
    (x.1 = y.1 ∧ x.2 = 0 ∧ y.2 ≠ 0) ∨
    (x.1.val + 1 = y.1.val ∧ x.2 = y.2 ∧ x.2 ≠ 0) ∨
    (x.1.val + 1 = n ∧ y.1.val = 0 ∧ x.2 ≠ 0 ∧ y.2 ≠ 0 ∧ R x.2 y.2)
