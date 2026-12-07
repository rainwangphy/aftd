import AFTD.Prelude

/-!
# ThreeSidedCyclicMarket

Topic: matching_markets   Node: 5a0b8decae28

Provenance: formalization of a published result. Source: arXiv:2612.06382 Section 1

A three-sided cyclic matching market on a type α consists of linear orders representing agents' strict preferences: each man has a linear order over women (pref_m), each woman has a linear order over dogs (pref_w), and each dog has a linear order over men (pref_d).
-/

/-- An instance of three-sided matching with cyclic preferences on a type α, given by linear orders for each agent. -/
structure ThreeSidedCyclicMarket (α : Type*) where
  pref_m : α → LinearOrder α
  pref_w : α → LinearOrder α
  pref_d : α → LinearOrder α
