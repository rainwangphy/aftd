import AFTD.Prelude

/-!
# is_frattini_class_at_most_two

Topic: graphs   Node: a38aeb67a5b8

Provenance: formalization of a published result. Source: arXiv:2612.47020 Sec. 3

A group G has Frattini class at most 2 with respect to prime p if its Frattini subgroup Φ(G) is contained in the center of G and every element of Φ(G) has order dividing p.
-/

/-- A group G has Frattini class at most 2 with respect to prime p if its Frattini subgroup is central and has exponent p. -/
def is_frattini_class_at_most_two (G : Type*) [Group G] (p : ℕ) : Prop := frattini G ≤ Subgroup.center G ∧ ∀ x ∈ frattini G, x ^ p = 1
