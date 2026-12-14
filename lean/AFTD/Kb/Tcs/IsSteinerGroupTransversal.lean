import AFTD.Prelude
import AFTD.Kb.Tcs.IsSteinerTripleSystem

/-!
# is_steiner_group_transversal

Topic: combinatorics   Node: 57da3e5d6ff0

Provenance: formalization of a published result. Source: OP-3552; arXiv:2612.01710

A family H of finsets of Fin n is a Steiner group transversal system if there exist a family G of 3-element subsets of Fin n that partitions Finset.univ and a family B of 3-element subsets of G forming a Steiner triple system on G, such that H consists of all 3-element subsets of Fin n that intersect each group of some block in B in exactly one element.
-/

/-- A Steiner group transversal system of triples on Fin n. -/
def is_steiner_group_transversal {n : ℕ} (H : Finset (Finset (Fin n))) : Prop :=
  ∃ (G : Finset (Finset (Fin n))) (B : Finset (Finset (Finset (Fin n)))),
    (∀ g ∈ G, g.card = 3) ∧
    (∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint g₁ g₂) ∧
    G.biUnion id = Finset.univ ∧
    is_steiner_triple_system G B ∧
    H = {T ∈ (Finset.univ : Finset (Fin n)).powerset | T.card = 3 ∧
      ∃ b ∈ B, ∀ g ∈ b, (T ∩ g).card = 1}
