import AFTD.Prelude

/-!
# op3440_height_sum

Topic: graphs   Node: e070467825f2

Provenance: helper lemma. For OP-3440, arXiv:2612.14683, Conjecture 1. Extend op3440_mixed_intersection_graded_set to arbitrary integral endpoint scores.

For h nonnegative integer scores f(i)≤2 indexed from 0, if every positive score occurs before l and every score of two occurs before r, with l,r≤h, then the sum is at most l+r.
-/

theorem op3440_height_sum (h l r : ℕ) (hl : l ≤ h) (hr : r ≤ h) (f : ℕ → ℕ)
    (hf : ∀ i ∈ Finset.range h, f i ≤ 2)
    (h1 : ∀ i ∈ Finset.range h, 1 ≤ f i → i < l)
    (h2 : ∀ i ∈ Finset.range h, 2 ≤ f i → i < r) :
    ∑ i ∈ Finset.range h, f i ≤ l+r := by
  have hsum (m : ℕ) (hm : m ≤ h) :
      (∑ i ∈ Finset.range h, if i < m then 1 else 0 : ℕ) = m := by
    have he : (Finset.range h).filter (fun i => i < m) = Finset.range m := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [← Finset.sum_filter,he]
    simp
  refine le_trans (Finset.sum_le_sum (s := Finset.range h)
    (g := fun i => (if i < l then 1 else 0 : ℕ) + (if i < r then 1 else 0 : ℕ)) ?_) ?_
  · intro i hi
    have := hf i hi
    have := h1 i hi
    have := h2 i hi
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,hsum l hl,hsum r hr]
