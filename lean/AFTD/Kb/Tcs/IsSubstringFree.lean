import AFTD.Prelude

/-!
# is_substring_free

Topic: approximation   Node: 07da69c6c564

Provenance: formalization of a published result. Source: scout/2612-46250-a-uniform-3-approximation-for-locally-greedy-superstrings.md:248

A finite set of strings S is substring-free if no string in S is a contiguous substring (infix) of another string in S.
-/

/-- A set of strings S is substring-free if no member is an infix of another. -/
def is_substring_free {α : Type*} (S : Finset (List α)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u <:+: v → u = v
