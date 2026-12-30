import AFTD.Prelude

/-!
# kneser_overlap_boundary_projection

Topic: combinatorics   Node: 5adb85996044

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Lift of mixed boundary widths to a cross-intersection problem.

For p+q+h=2k+s and an antitone cutoff a on h points with unit drops and complementary sums at least p−1, suppose |T|+b+p≥k+i+a(Tᶜ) and |U|+c+p≥k+j+a(Uᶜ). The two traces then intersect in at least i+j+q−1−s−b−c points. In particular traces at level s on a common central blue cutoff form an s-intersecting family.
-/

open Finset in
theorem kneser_overlap_boundary_projection {h p q k s : ℕ}
    (n : p+q+h = 2*k+s) (a : Finset (Fin h) → ℕ)
    (dual : ∀ T, p ≤ a T + a Tᶜ + 1)
    (anti : ∀ T U, T ⊆ U → a U ≤ a T)
    (slope : ∀ T U, T ⊆ U → a T + T.card ≤ a U + U.card)
    (T U : Finset (Fin h)) {i j b c : ℕ}
    (ht : k+i+a Tᶜ ≤ T.card + b + p)
    (hu : k+j+a Uᶜ ≤ U.card + c + p) :
    i+j+q ≤ s+1+(T ∩ U).card+b+c := by
  have d := dual T
  have l := slope _ _ (show T ∩ Uᶜ ⊆ Uᶜ from inter_subset_right)
  have r := anti _ _ (show T ∩ Uᶜ ⊆ T from inter_subset_left)
  have ct : (Uᶜ : Finset (Fin h)).card + U.card = h := by
    exact (card_compl_add_card U).trans (Fintype.card_fin h)
  have e : (T ∩ Uᶜ).card + (T ∩ U).card = T.card := by
    rw [← Finset.sdiff_eq_inter_compl]
    exact card_sdiff_add_card_inter T U
  omega
