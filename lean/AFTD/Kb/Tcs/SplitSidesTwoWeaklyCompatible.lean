import AFTD.Prelude

/-!
# split_sides_two_weakly_compatible

Topic: combinatorics   Node: 22bb6bc65042

Provenance: formalization of a published result. Source: Pei Wu, A near-quadratic upper bound for 2-weakly compatible split systems, arXiv:2612.01710, section 2, configuration F₂.

A finite family S of sides of unordered splits of Fin n is 2-weakly compatible if it avoids the following pattern. There must not exist distinct anchors p and q and a four-element set A disjoint from them such that, for each a in A, some B in S puts p and q on the same side of the split B | Bᶜ, with exactly a from A on their side. Other restricted splits may also occur.
-/

def split_sides_two_weakly_compatible {n : ℕ}
    (S : Finset (Finset (Fin n))) : Prop := ¬ ∃ (p q : Fin n) (A : Finset (Fin n)), p ≠ q ∧ p ∉ A ∧ q ∉ A ∧ A.card = 4 ∧
    ∀ a ∈ A, ∃ B ∈ S, (p ∈ B ↔ q ∈ B) ∧
      (∀ b ∈ A, ((b ∈ B ↔ p ∈ B) ↔ b = a))
