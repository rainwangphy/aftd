import AFTD.Prelude

/-!
# cyclic_gap

Topic: algorithms   Node: bd7c8cb59ac7

Provenance: formalization of a published result. Source: arXiv:2612.27613 Section Words, gaps, and ages

For an implicit natural number L with hypothesis hL : 0 < L, a cyclic word w : Fin L → Fin 7, and a letter a : Fin 7, cyclic_gap hL w a is defined as 1 plus the Finset.sup (with id) over all k in Finset.range (L + 1) such that there exists t < L with w ⟨(t + j) % L, Nat.mod_lt _ hL⟩ ≠ a for all j < k.
-/

/-- The cyclic gap of a letter in a cyclic word, equal to one plus the maximum length of a block of consecutive positions in the periodic repetition that does not contain that letter. -/
noncomputable def cyclic_gap {L : ℕ} (hL : 0 < L) (w : Fin L → Fin 7) (a : Fin 7) : ℕ := 1 + Finset.sup (Finset.filter (fun k => ∃ t < L, ∀ j < k, w ⟨(t + j) % L, Nat.mod_lt _ hL⟩ ≠ a) (Finset.range (L + 1))) id
