import AFTD.Prelude
import AFTD.Kb.Tcs.PrefixTwoSparseControlledSigning

/-!
# prefix_two_sparse_from_one_sided_intervals

Topic: combinatorics   Node: 4effbb5db241

Provenance: original. Related work: OP-4561. The scheduling interval parameter is from arXiv:2202.02217, section 4, equations preceding Theorem 14. The conversion using a protected coordinate is derived here.

Fix natural numbers d and n and a real G. Suppose that for every sequence u of n vectors in dimension d, each entry bounded in absolute value by 1/2 and every product of two distinct coordinates of the same vector nonpositive, there is a signing by +1 or -1 such that the signed sum in every coordinate on every half-open time interval [l,r) with natural endpoints (including empty intervals) is at most G. Then for every sequence v of n vectors in dimension d with entries bounded in absolute value by 1 and at most two nonzero entries per vector, there is a signing by +1 or -1 such that every coordinate of every signed prefix sum has absolute value at most 1+2G.
-/

theorem prefix_two_sparse_from_one_sided_intervals (d n : ℕ) (G : ℝ)
    (hg : ∀ u : Fin n → Fin d → ℝ, (∀ t i, |u t i| ≤ 1 / 2) →
      (∀ t i j, i ≠ j → u t i * u t j ≤ 0) →
      ∃ δ : Fin n → ℝ, (∀ t, δ t = 1 ∨ δ t = -1) ∧
        ∀ (l r : ℕ) (i : Fin d),
          (∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r), δ t * u t i) ≤ G)
    (v : Fin n → Fin d → ℝ) (hv : ∀ t i, |v t i| ≤ 1)
    (hs : ∀ t, (Finset.univ.filter (fun i => v t i ≠ 0)).card ≤ 2) :
    ∃ ε : Fin n → ℝ, (∀ t, ε t = 1 ∨ ε t = -1) ∧
      ∀ (k : Fin n) (i : Fin d), |∑ t ∈ Finset.univ.filter (fun t => t ≤ k), ε t * v t i| ≤ 1 + 2 * G := by
  have hrow (t : Fin n) :
      ∃ w : Fin d → ℝ, (∀ i, |w i| = |v t i| / 2) ∧
        ∀ i j, i ≠ j → w i * w j ≤ 0 := by
    by_cases h : ∃ a, v t a ≠ 0
    · obtain ⟨a,ha⟩ := h
      refine ⟨fun i => if i = a then |v t i| / 2 else -(|v t i| / 2), fun i => ?_, ?_⟩
      · by_cases hi : i = a <;> simp [hi,abs_div]
      intro i j hij
      by_cases hi : i = a
      · simp only [if_pos hi, if_neg (show j ≠ a from by grind)]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (by positivity))
      by_cases hj : j = a
      · simp only [if_neg hi, if_pos hj]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
      by_cases hvi : v t i = 0
      · simp [hvi]
      by_cases hvj : v t j = 0
      · simp [hvj]
      exact ((not_lt.mpr (hs t)) (Finset.two_lt_card_iff.mpr
        ⟨i,j,a,by simp [hvi],by simp [hvj],by simp [ha],hij,hi,hj⟩)).elim
    · push Not at h
      exact ⟨fun _ => 0, by simp [h], by simp⟩
  choose u hu hpair using hrow
  obtain ⟨δ,hδ,hg'⟩ := hg u (fun t i => by rw [hu]; linarith [hv t i]) hpair
  let b := fun t i => 2 * (δ t * u t i)
  refine prefix_two_sparse_controlled_signing v b hv ?_ ?_ (2*G) ?_
  · intro t i
    have h : |δ t| = 1 := by rcases hδ t with h|h <;> simp [h]
    dsimp [b]
    rw [abs_mul,abs_mul,h,hu,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    ring
  · intro t i j hi hj
    by_contra hij
    have hh : 0 < b t i * b t j := mul_pos_of_neg_of_neg hi hj
    have e : b t i * b t j = 4 * (u t i * u t j) := by
      dsimp [b]
      rcases hδ t with h|h <;> rw [h] <;> ring
    rw [e] at hh
    linarith [hpair t i j hij]
  · intro l r i
    dsimp [b]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hg' l r i) (by norm_num)
