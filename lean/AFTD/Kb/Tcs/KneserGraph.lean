import AFTD.Prelude

/-!
# kneser_graph

Topic: combinatorics   Node: ed61fdb5949c

Provenance: formalization of a published result. Source: arXiv:2612.24373 Section 7, line 1753

The Kneser graph KG(n, k) is the simple graph whose vertices are the k-element subsets of Fin n, where two distinct subsets are adjacent if and only if they are disjoint.
-/

/-- The Kneser graph KG(n, k) on the k-element subsets of Fin n. -/
def kneser_graph (n k : ℕ) : SimpleGraph {s : Finset (Fin n) // s.card = k} where
  Adj s t := Disjoint s.1 t.1 ∧ s ≠ t
  symm := ⟨fun _ _ ⟨hd, hne⟩ => ⟨hd.symm, hne.symm⟩⟩
  loopless := ⟨fun _ ⟨_, hne⟩ => hne rfl⟩
