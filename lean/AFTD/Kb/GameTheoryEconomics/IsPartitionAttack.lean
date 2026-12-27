import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BoobyTrapMixedAttack

/-!
# is_partition_attack

Topic: combinatorial_games   Node: ece4967d2633

Provenance: formalization of a published result. Source: arXiv:2612.38048 Sec. 2.1

For an implicit type V and simple graph G on V, and a mixed attack σ : BoobyTrapMixedAttack G, is_partition_attack σ asserts that for all S₁ ∈ σ.support and S₂ ∈ σ.support, if S₁ ≠ S₂ then Disjoint S₁ S₂.
-/

/-- A partition attack is an attack whose chosen connected sets are pairwise disjoint. -/
def is_partition_attack {V : Type*} {G : SimpleGraph V} (σ : BoobyTrapMixedAttack G) : Prop := ∀ S₁ ∈ σ.support, ∀ S₂ ∈ σ.support, S₁ ≠ S₂ → Disjoint S₁ S₂
