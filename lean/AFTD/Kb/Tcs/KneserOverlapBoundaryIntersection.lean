import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapBoundaryProjection

/-!
# kneser_overlap_boundary_intersection

Topic: combinatorics   Node: cb3430e656d9

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Lift of mixed boundary widths to a cross-intersection problem.

Let p+q+h=2k+s, q positive, and let a be an antitone cutoff on subsets of h points with unit drops and complementary sums at least p−1. Give each trace T a set A of ordinary blue points among q−1. Put the pair at level i when |T|+|A|+p≥k+i+a(Tᶜ). Then a level-i pair and level-j pair intersect in at least i+j−s points across the two blocks.
-/

open Finset in
theorem kneser_overlap_boundary_intersection {h p q k s : ℕ}
    (n : p+q+h = 2*k+s) (a : Finset (Fin h) → ℕ)
    (dual : ∀ T, p ≤ a T + a Tᶜ + 1)
    (anti : ∀ T U, T ⊆ U → a U ≤ a T)
    (slope : ∀ T U, T ⊆ U → a T + T.card ≤ a U + U.card)
    (T U : Finset (Fin h)) (A B : Finset (Fin (q-1))) (hq : 1 ≤ q)
    {i j : ℕ}
    (ht : k+i+a Tᶜ ≤ T.card + A.card + p)
    (hu : k+j+a Uᶜ ≤ U.card + B.card + p) :
    i+j ≤ s + (T ∩ U).card + (A ∩ B).card := by
  have proj := kneser_overlap_boundary_projection n a dual anti slope T U ht hu
  have u := card_union_add_card_inter A B
  have b : (A ∪ B).card ≤ q-1 := by simpa using card_le_univ (A ∪ B)
  omega
