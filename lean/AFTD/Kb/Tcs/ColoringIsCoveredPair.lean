import AFTD.Prelude

/-!
# coloring_is_covered_pair

Topic: information   Node: 55f16123db02

Provenance: formalization of a published result. Source: scout/2612-27023-capacity-and-reconstructibility-of-coloring-channels.md:443

Given a type α with decidable equality, a list calI of finite subsets of α, and elements a, b of α, coloring_is_covered_pair calI a b asserts that there exists some finite set I in calI such that a ∈ I and b ∈ I.
-/

/-- A pair of symbols is covered by a coloring profile if some coloring contains both. -/
def coloring_is_covered_pair {α : Type*} [DecidableEq α] (calI : List (Finset α)) (a b : α) : Prop := ∃ I ∈ calI, a ∈ I ∧ b ∈ I
