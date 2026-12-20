import AFTD.Prelude

/-!
# broken_rung_ladder

Topic: combinatorics   Node: 987c8a1b85ab

Provenance: formalization of a published result. Source: arXiv:2612.29035 Section 2

The partial order relation of an `n`-element ladder with broken rungs specified by a finite set of natural numbers `B`, defined as the reflexive-transitive closure on `Fin n` of the relation where `x` and `y` satisfy `x.val + 2 = y.val` or (`x.val + 3 = y.val` and `x.val ∉ B`).
-/

/-- The ladder on Fin n with broken rungs B omitted. -/
def broken_rung_ladder (n : ℕ) (B : Finset ℕ) (a b : Fin n) : Prop := Relation.ReflTransGen (fun x y : Fin n =>
  (x.1 + 2 = y.1) ∨
  (x.1 + 3 = y.1 ∧ x.1 ∉ B)) a b
