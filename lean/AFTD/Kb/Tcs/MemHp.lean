import AFTD.Prelude

/-!
# mem_hp

Topic: graphs   Node: 9c14b939d2e6

Provenance: formalization of a published result. Source: arXiv:2612.47020 Sec. 3

A finite group G belongs to the family H_p(d, n) of p-groups of Frattini class at most 2 if G is a p-group, its Frattini subgroup Φ(G) is central of exponent p, the index of Φ(G) in G is p^d, and the cardinality of Φ(G) is p^n.
-/

/-- A finite group G belongs to the family H_p(d, n) if G is a p-group of Frattini class at most 2 with [G : Φ(G)] = p^d and |Φ(G)| = p^n. -/
def mem_hp (p d n : ℕ) (G : Type*) [Group G] [Finite G] : Prop := IsPGroup p G ∧
  frattini G ≤ Subgroup.center G ∧ (∀ x ∈ frattini G, x ^ p = 1) ∧
  (frattini G).index = p ^ d ∧
  Nat.card (frattini G) = p ^ n
