import AFTD.Prelude

/-!
# edge_join_deletion_shuffle_symmetry_of_proportional_root_histograms

Topic: graphs   Node: 887864143a19

Provenance: helper lemma. arXiv:2612.02091v1, Conjecture 4.4, Corollary 4.6 and Appendix G. The known core has unit edges.

In an edge join of equally large rooted sides, the order-shuffle sum of a test on the two root positions is unchanged by swapping its arguments whenever the individual root-rank histograms are proportional to the opposite planted order counts. The two terms pair the orientation of each shuffle with its exchanged orientation.
-/

namespace MarkedEdgeShuffle
def early (pattern : List Bool) (j : ℕ) : ℕ :=
  (pattern.zipIdx.filter (fun z => !z.1))[j]?.map Prod.snd |>.getD pattern.length
def late (pattern : List Bool) (j : ℕ) : ℕ :=
  (pattern.zipIdx.filter (fun z => z.1))[j]?.map Prod.snd |>.getD pattern.length

def joined {n : ℕ} (patterns : List (List Bool)) (A B : Fin n → ℕ) (a b : ℕ)
    (test : ℕ → ℕ → ℤ) : ℤ :=
  (patterns.map fun w => ∑ j : Fin n,
    if early w (n-1)<late w j.val then
      (a*B j : ℕ)*test (early w (n-1)) (late w j.val) +
      (b*A j : ℕ)*test (late w j.val) (early w (n-1))
    else 0).sum
end MarkedEdgeShuffle

open MarkedEdgeShuffle in
theorem edge_join_deletion_shuffle_symmetry_of_proportional_root_histograms
    {n : ℕ} (patterns : List (List Bool)) (A B : Fin n → ℕ) (a b : ℕ)
    (h : ∀ j,a*B j=b*A j) (test : ℕ → ℕ → ℤ) :
    joined patterns A B a b test=joined patterns A B a b (fun x y => test y x) := by
  unfold joined
  congr 1
  apply List.map_congr_left
  intro w _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs
  · rw [h j]; ring
  · rfl
