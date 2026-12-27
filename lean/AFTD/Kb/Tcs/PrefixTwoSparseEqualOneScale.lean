import AFTD.Prelude

/-!
# prefix_two_sparse_equal_one_scale

Topic: combinatorics   Node: 198977bcbbc4

Provenance: helper lemma. OP-4561. Direction 7 in the campaign for prefix_beck_fiala_sparsity_two. Apply the geometric decomposition of prefix_two_sparse_from_close_transfers with a shared exponent for both endpoints, before applying prefix_two_sparse_iff_equal_transfers.

Fix d,n and G ≥ 0. Suppose every sequence of n equal transfers in dimension d with nonzero magnitudes between 1/2 and 1 inclusive has a signing with every coordinate sum over every half-open interval at most G. A transfer is zero or has just two nonzero coordinates summing to zero. Then the same holds with bound 2G for arbitrary equal transfers of magnitude at most 1.
-/

open Finset
set_option maxHeartbeats 800000

theorem prefix_two_sparse_equal_one_scale (d n : ℕ) (G : ℝ) (hg : 0 ≤ G)
    (h : ∀ w : Fin n → Fin d → ℝ,
      (∀ t i, |w t i| ≤ 1) → (∀ t i, w t i ≠ 0 → 1/2 ≤ |w t i|) →
      (∀ t i j, i ≠ j → w t i * w t j ≤ 0) → (∀ t, ∑ i, w t i = 0) →
      ∃ s : Fin n → ℝ, (∀ t, s t = 1 ∨ s t = -1) ∧
        ∀ (l r : ℕ) (i : Fin d),
          (∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r),
            s t * w t i) ≤ G)
    (v : Fin n → Fin d → ℝ) (hv : ∀ t i, |v t i| ≤ 1)
    (hp : ∀ t i j, i ≠ j → v t i * v t j ≤ 0) (hz : ∀ t, ∑ i, v t i = 0) :
    ∃ s : Fin n → ℝ, (∀ t, s t = 1 ∨ s t = -1) ∧
      ∀ (l r : ℕ) (i : Fin d),
        (∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r),
          s t * v t i) ≤ 2*G := by
  classical
  let q : ℝ := 1/2
  have hq : 0 < q := by norm_num [q]
  have hq' : q < 1 := by norm_num [q]
  have equal (t i j) (hi : v t i ≠ 0) (hj : v t j ≠ 0) : |v t i| = |v t j| := by
    by_cases e : i = j
    · rw [e]
    have hsum : ∑ a, v t a = ∑ a ∈ ({i,j} : Finset (Fin d)), v t a := by
      refine (sum_subset (subset_univ _) ?_).symm
      intro a _ ha
      simp only [mem_insert,mem_singleton,not_or] at ha
      by_contra hn
      have hm := mul_nonneg_of_nonpos_of_nonpos (hp t a i ha.1) (hp t a j ha.2)
      rw [mul_mul_mul_comm] at hm
      exact hm.not_gt (mul_neg_of_pos_of_neg (mul_self_pos.mpr hn)
        (lt_of_le_of_ne (hp t i j e) (mul_ne_zero hi hj)))
    rw [hz, sum_pair e] at hsum
    rw [show v t i = -v t j by linarith,abs_neg]
  have cls (t) : ∃ k : ℕ, ∀ i, v t i ≠ 0 → q ^ (k+1) < |v t i| ∧ |v t i| ≤ q^k := by
    by_cases ht : ∃ i, v t i ≠ 0
    · obtain ⟨i,hi⟩ := ht
      obtain ⟨k,h₁,h₂⟩ := exists_nat_pow_near_of_lt_one (abs_pos.mpr hi) (hv t i) hq hq'
      refine ⟨k,?_⟩
      intro j hj
      rw [equal _ _ _ hj hi]
      exact ⟨h₁,h₂⟩
    exact ⟨0,fun i hi => (ht ⟨i,hi⟩).elim⟩
  choose k hk using cls
  let w := fun (j : ℕ) t i => if k t = j then v t i / q^j else 0
  have get (j : ℕ) := h (w j)
    (by
      intro t i
      by_cases h0 : v t i = 0
      · simp [w,h0]
      by_cases he : k t = j
      · subst j
        simpa [w,abs_div,abs_of_pos (pow_pos hq (k t)),div_le_iff₀ (pow_pos hq (k t))]
          using (hk t i h0).2
      simp [w,he])
    (by
      intro t i hn
      by_cases he : k t = j
      · subst j
        have hi : v t i ≠ 0 := by intro h0; simp [w,h0] at hn
        simp only [w,if_true,abs_div,abs_of_pos (pow_pos hq (k t))]
        rw [le_div_iff₀ (pow_pos hq _),mul_comm]
        exact (pow_succ q (k t)) ▸ (hk t i hi).1.le
      simp [w,he] at hn)
    (by
      intro t i a hia
      by_cases he : k t = j
      · simp only [w,he,if_true,div_mul_div_comm]
        exact div_nonpos_of_nonpos_of_nonneg (hp _ _ _ hia) (by positivity)
      simp [w,he])
    (by
      intro t
      by_cases he : k t = j
      · simp [w,he,← sum_div,hz]
      simp [w,he])
  choose s hs hsum using get
  refine ⟨fun t => s (k t) t,fun t => hs _ _,?_⟩
  intro l r i
  let m := univ.sup k + 1
  have rep (t : Fin n) : s (k t) t * v t i =
      ∑ j ∈ range m, q^j * (s j t * w j t i) := by
    rw [sum_eq_single_of_mem (k t) (mem_range.mpr (Nat.lt_succ_of_le (le_sup (mem_univ t))))]
    · simp only [w,if_true]
      rw [mul_left_comm,mul_div_cancel₀ _ (pow_pos hq _).ne']
    · intro j _ e
      simp [w,Ne.symm e]
  have geo : ∑ j ∈ range m, q^j ≤ 2 := by
    have hm := geom_sum_mul_of_le_one (n := m) hq'.le
    have h0 := pow_nonneg hq.le m
    unfold q at hm h0 ⊢
    linarith
  simp_rw [rep]
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ range m, q^j * G := by
      apply sum_le_sum
      intro j _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum j l r i) (pow_nonneg hq.le _)
    _ ≤ 2*G := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right geo hg
