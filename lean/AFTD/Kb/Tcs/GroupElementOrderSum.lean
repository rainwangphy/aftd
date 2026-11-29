import AFTD.Prelude

/-!
# group_element_order_sum

Topic: combinatorics   Node: 999e9fd58009

Provenance: formalization of a published result. Source: arXiv:2611.29409; Amiri, Jafarian Amiri, Isaacs, Comm. Algebra 37 (2009), 2978–2980

For a finite group (or monoid) G, group_element_order_sum G is the sum of element orders ψ(G) = ∑_{g ∈ G} o(g), returning a natural number.
-/

/-- The sum of element orders ψ(G) = ∑_{g ∈ G} o(g) of a finite group G. -/
noncomputable def group_element_order_sum (G : Type*) [Monoid G] [Fintype G] : ℕ := ∑ g : G, orderOf g
