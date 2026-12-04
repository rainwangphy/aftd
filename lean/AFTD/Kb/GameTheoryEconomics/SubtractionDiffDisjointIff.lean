import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubtractionDiff

/-!
# subtraction_diff_disjoint_iff

Topic: combinatorial_games   Node: a8157edc8033

Provenance: formalization of a published result. Source: arXiv:2612.03786, Lemma 2.2

For subsets T, U, and V of Fin n → ℕ, the sum T + V is disjoint from U if and only if T is disjoint from the subtraction set subtraction_diff U V.
-/

open scoped Pointwise in
/-- Lemma 2.2 of arXiv:2612.03786: Disjointness of T + V and U is equivalent to disjointness of T and U - V. -/
theorem subtraction_diff_disjoint_iff {n : ℕ} (T U V : Set (Fin n → ℕ)) :
    Disjoint (T + V) U ↔ Disjoint T (subtraction_diff U V) := by
  rw [Set.disjoint_left, Set.disjoint_left]
  constructor
  · intro h t ht hts
    rcases hts with ⟨u, hu, v, hv, huv⟩
    exact h (Set.add_mem_add ht hv) (huv ▸ hu)
  · intro h w hw hwU
    rw [Set.mem_add] at hw
    rcases hw with ⟨t, ht, v, hv, hvw⟩
    exact h ht ⟨w, hwU, v, hv, hvw.symm⟩
