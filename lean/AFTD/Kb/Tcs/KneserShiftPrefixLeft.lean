import AFTD.Prelude
import AFTD.Kb.Tcs.KneserShiftCompressMove
import AFTD.Kb.Tcs.KneserShiftPrefixChain

/-!
# kneser_shift_prefix_left

Topic: combinatorics   Node: 4c4481734f5e

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum. Opposite shifts for two intersecting families, arXiv:2612.43430, and the prefix-count order.

A family on the first N positions closed under every left compression on individual members is closed under prefix domination among sets of equal size.
-/

open Finset in
theorem kneser_shift_prefix_left {N : ℕ} (R : Finset (Finset ℕ))
    (bound : ∀ X ∈ R, X ⊆ range N)
    (stable : ∀ i j : ℕ, i < j → j < N → ∀ X ∈ R, UV.compress {i} {j} X ∈ R) :
    ∀ X ∈ R, ∀ T ⊆ range N, T.card = X.card →
      (∀ j ≤ N, (X ∩ range j).card ≤ (T ∩ range j).card) → T ∈ R := by
  intro X hx T hT he hp
  refine kneser_shift_prefix_chain (N := N) (fun S => S ∈ R) ?_ X T (bound X hx) hT he hp hx
  intro i j hij hjN S hi hj hs
  have hm := stable i j hij hjN S hs
  rw [kneser_shift_compress_move hi hj] at hm
  exact hm
