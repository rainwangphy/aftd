import AFTD.Prelude

/-!
# exchange_swap_coords

Topic: graphs   Node: d82716003ca1

Provenance: helper lemma. step towards parity_of_perfect_edge_selections_in_cycles

For a selection s (one edge e_i of Q_i per coordinate i), the set of coordinates i at which a swap is possible: those i for which some label y of the edge s_i either equals ζ or occurs exactly twice among the 2k end-vertices of s.
-/

/-- The Finset of coordinates of a selection at which the exchange move can be applied. -/
noncomputable def exchange_swap_coords
    {α : Type*} [DecidableEq α] {k : ℕ} (ζ : α)
    (Q : Fin k → SimpleGraph α) [∀ i, Fintype (Q i).edgeSet]
    (s : (j : Fin k) → (Q j).edgeSet) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun i => ∃ y ∈ (s i).val,
    y = ζ ∨ Multiset.count y (∑ j : Fin k, (s j).val.toMultiset) = 2)
