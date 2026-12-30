import AFTD.Prelude
import AFTD.Kb.Tcs.KneserShiftCompressMove
import AFTD.Kb.Tcs.KneserShiftPrefixChain

/-!
# kneser_shift_prefix_right

Topic: combinatorics   Node: ffe8c9be129c

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum. Opposite shifts for two intersecting families, arXiv:2612.43430, and the prefix-count order.

A family on the first N positions closed under every right compression on individual members is closed under decreasing all prefix counts among sets of equal size.
-/

open Finset in
theorem kneser_shift_prefix_right {N : ℕ} (R : Finset (Finset ℕ))
    (bound : ∀ X ∈ R, X ⊆ range N)
    (stable : ∀ i j : ℕ, i < j → j < N → ∀ X ∈ R, UV.compress {j} {i} X ∈ R) :
    ∀ X ∈ R, ∀ T ⊆ range N, T.card = X.card →
      (∀ j ≤ N, (T ∩ range j).card ≤ (X ∩ range j).card) → T ∈ R := by
  intro X hx T hT he hp
  by_contra h
  suffices hn : X ∉ R from hn hx
  refine kneser_shift_prefix_chain (N := N) (fun S => S ∉ R) ?_ T X hT (bound X hx) he.symm hp h
  intro i j hij hjN S hi hj hs hv
  have hnj : j ∉ insert i (S.erase j) := by simp [hij.ne']
  have hni : i ∉ S.erase j := fun hm => hi (mem_erase.mp hm).2
  have hh := stable i j hij hjN (insert i (S.erase j)) hv
  rw [kneser_shift_compress_move hnj (mem_insert_self _ _), erase_insert hni, insert_erase hj] at hh
  exact hs hh
