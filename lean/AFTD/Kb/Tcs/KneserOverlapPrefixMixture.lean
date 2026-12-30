import AFTD.Prelude

/-!
# kneser_overlap_prefix_mixture

Topic: combinatorics   Node: 2f3187f1bec2

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Shadow bound in the marked-head reduction.

Given natural n and functions w,f from the natural numbers to the rationals, assume 0≤w(i)≤1 for i<n and w(i)≥w(j) whenever i≤j<n. Then the sum of w(i)f(i) over i<n is at most the sum of f(i) over i<a for some natural a≤n.
-/

open Finset in
theorem kneser_overlap_prefix_mixture (n : ℕ) (w f : ℕ → ℚ)
    (lo : ∀ i < n, 0 ≤ w i) (hi : ∀ i < n, w i ≤ 1)
    (mono : ∀ i j, i ≤ j → j < n → w j ≤ w i) :
    ∃ a ≤ n, (∑ i ∈ range n, w i * f i) ≤ ∑ i ∈ range a, f i := by
  let W (i) := if i < n then w i else 0
  let G (i) := ∑ j ∈ range i, f j
  have low : ∀ i, 0 ≤ W i := fun i => by unfold W; split; exact lo i ‹_›; exact le_rfl
  have high : W 0 ≤ 1 := by unfold W; split; exact hi 0 ‹_›; norm_num
  have dec (i) : W (i+1) ≤ W i := by
    by_cases h : i+1 < n
    · simpa only [W,if_pos h,if_pos (show i < n by omega)] using mono i (i+1) (by omega) h
    simpa only [W,if_neg h] using low i
  obtain ⟨a,ha,le⟩ := exists_max_image (range (n+1)) G
    (nonempty_range_iff.mpr (by omega))
  have pos : 0 ≤ G a := (show 0 = G 0 by simp [G]).le.trans (le 0 (mem_range.mpr (by omega)))
  have bound (k : ℕ) (hk : k ≤ n) :
      (∑ i ∈ range k, W i * f i) ≤ (W 0 - W k)*G a + W k * G k := by
    induction k with
    | zero => simp [G]
    | succ k ih =>
      have h := ih (by omega)
      have g := mul_le_mul_of_nonneg_left (le (k+1) (mem_range.mpr (by omega)))
        (sub_nonneg.mpr (dec k))
      have eq : G (k+1) = G k + f k := sum_range_succ _ k
      rw [sum_range_succ]
      rw [eq] at g ⊢
      linarith only [h,g]
  have ans := bound n le_rfl
  rw [show W n = 0 by simp [W],sub_zero,zero_mul,add_zero] at ans
  refine ⟨a,by have := mem_range.mp ha; omega,?_⟩
  refine le_trans (b := ∑ i ∈ range n, W i * f i) ?_
    (ans.trans (mul_le_of_le_one_left pos high))
  exact (sum_congr rfl fun i hi => by simp [W,mem_range.mp hi]).le
