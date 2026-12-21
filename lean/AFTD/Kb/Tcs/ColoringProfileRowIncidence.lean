import AFTD.Prelude

/-!
# coloring_profile_row_incidence

Topic: information   Node: fee1f0a79e2b

Provenance: helper lemma. Whole-row refinement toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

For a family of rows F and symbol sets T and I, the total number of incidences of symbols of T ∩ I with rows in F.erase I is the sum of the sizes of the intersections of those rows with T ∩ I.
-/

open Finset in
theorem coloring_profile_row_incidence
    {q : ℕ} {F : Finset (Finset (Fin q))} (T I : Finset (Fin q)) :
    (∑ x ∈ T ∩ I, ((F.erase I).filter (fun J => x ∈ J)).card) =
      ∑ J ∈ F.erase I, ((T ∩ I) ∩ J).card := by
  simp only [Finset.card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun J _ => by
    rw [← Finset.card_filter]
    congr 1
