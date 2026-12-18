import AFTD.Prelude

/-!
# coloring_covers_all_pairs

Topic: information   Node: 732ce4941510

Provenance: formalization of a published result. Source: scout/2612-27023-capacity-and-reconstructibility-of-coloring-channels.md:443

Given a type α with decidable equality and a list of finite subsets calI : List (Finset α), coloring_covers_all_pairs calI asserts that for every pair of elements a, b : α, if a ≠ b, then there exists some finite set I in calI such that both a ∈ I and b ∈ I.
-/

/-- A coloring profile covers all pairs of distinct symbols of the alphabet. -/
def coloring_covers_all_pairs {α : Type*} [DecidableEq α] (calI : List (Finset α)) : Prop := ∀ a b : α, a ≠ b → ∃ I ∈ calI, a ∈ I ∧ b ∈ I
