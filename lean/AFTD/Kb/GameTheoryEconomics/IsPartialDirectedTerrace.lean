import AFTD.Prelude

/-!
# is_partial_directed_terrace

Topic: combinatorial_games   Node: 2367a21164ce

Provenance: formalization of a published result. Source: arXiv:2612.15582: Section 1.1

A list of elements in a group is a partial directed terrace if it starts at the identity, has no duplicate elements, and has no duplicate successive quotients.
-/

/-- A partial directed terrace in a group is a sequence of distinct elements starting at the identity with distinct successive quotients. -/
def is_partial_directed_terrace {G : Type*} [Group G] (s : List G) : Prop :=
  s.head? = some 1 ∧ s.Nodup ∧ (List.zipWith (fun a b => a⁻¹ * b) s s.tail).Nodup
