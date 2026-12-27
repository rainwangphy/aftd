import AFTD.Prelude

/-!
# prefix_two_sparse_fractional_from_masks

Topic: combinatorics   Node: 9f55fe93cbc6

Provenance: helper lemma. IN-2935, OP-4561. Standard binary expansion argument for hereditary discrepancy adapted to one-sided errors and fixed entries.

Let d,n be natural numbers and G a nonnegative real. Let u be a real n by d matrix with entries of absolute value at most 1. Assume for every subset of rows there is a choice of signs ±1 whose signed sum restricted to that subset is at most G in each coordinate on every half-open interval [l,r) of row indices, with natural endpoints. For any real x(t) of absolute value at most 1 there are signs s(t) equal to x(t) wherever |x(t)|=1, with every interval sum of (s(t)−x(t))u(t,i) at most 2G+1 in every coordinate.
-/

theorem prefix_two_sparse_fractional_from_masks {d n : ℕ} (G : ℝ) (hg : 0 ≤ G)
    (u : Fin n → Fin d → ℝ) (hu : ∀ t i, |u t i| ≤ 1)
    (hmask : ∀ A : Finset (Fin n),
      ∃ s : Fin n → ℝ, (∀ t, s t = 1 ∨ s t = -1) ∧
        ∀ (l r : ℕ) (i : Fin d),
          (∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r),
            if t ∈ A then s t * u t i else 0) ≤ G)
    (x : Fin n → ℝ) (hx : ∀ t, |x t| ≤ 1) :
    ∃ s : Fin n → ℝ, (∀ t, s t = 1 ∨ s t = -1) ∧ (∀ t, |x t| = 1 → s t = x t) ∧
      ∀ (l r : ℕ) (i : Fin d),
        (∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r),
          (s t - x t) * u t i) ≤ 2*G+1 := by
  classical
  have aux (k : ℕ) :
      ∃ s : Fin n → ℝ, (∀ t, s t = 1 ∨ s t = -1) ∧ (∀ t, |x t| = 1 → s t = x t) ∧
        ∀ (l r : ℕ) (i : Fin d),
          (∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r),
            (s t - x t) * u t i) ≤ 2*G + 2*(n:ℝ)/2^k := by
    induction k generalizing x with
    | zero =>
      let a : Fin n → ℝ := fun t => if 0 ≤ x t then 1 else -1
      have sa (t) : a t = 1 ∨ a t = -1 := by unfold a; split <;> simp
      have fix (t) (ht : |x t| = 1) : a t = x t := by
        unfold a
        split
        · rename_i h; rw [abs_of_nonneg h] at ht; exact ht.symm
        · rename_i h; rw [abs_of_neg (lt_of_not_ge h)] at ht; linarith
      refine ⟨a,sa,fix,fun l r i => ?_⟩
      let S := Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r)
      have b : (S.card : ℝ) ≤ (n:ℝ) := by
        exact_mod_cast (show S.card ≤ n by simpa using Finset.card_le_card (Finset.subset_univ S))
      calc
        _ ≤ ∑ _t ∈ S, (2:ℝ) := by
          apply Finset.sum_le_sum
          intro t _
          have ha : |a t| = 1 := by rcases sa t with u|u <;> simp [u]
          have e : |a t - x t| ≤ 2 := by
            linarith [abs_sub (a t) (x t),hx t]
          apply (le_abs_self _).trans
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hu t i)).trans e
        _ = (S.card:ℝ) * 2 := by rw [Finset.sum_const,nsmul_eq_mul]
        _ ≤ _ := by rw [pow_zero,div_one]; linarith
    | succ k ih =>
      let a : Fin n → ℝ := fun t => if 0 ≤ x t then 1 else -1
      let y : Fin n → ℝ := fun t => 2*x t - a t
      have sa (t) : a t = 1 ∨ a t = -1 := by unfold a; split <;> simp
      have hy (t) : |y t| ≤ 1 := by
        obtain ⟨lo,hi⟩ := abs_le.mp (hx t)
        unfold y a
        split <;> apply abs_le.mpr <;> constructor <;> linarith
      obtain ⟨b,sb,fixb,eb⟩ := ih y hy
      let A := Finset.univ.filter (fun t => a t ≠ b t)
      obtain ⟨w,sw,ew⟩ := hmask A
      let s : Fin n → ℝ := fun t => if t ∈ A then w t else a t
      have ss (t) : s t = 1 ∨ s t = -1 := by
        unfold s
        split
        · exact sw t
        · exact sa t
      have fix (t) (ht : |x t| = 1) : s t = x t := by
        have ha : a t = x t := by
          unfold a
          split
          · rename_i h; rw [abs_of_nonneg h] at ht; exact ht.symm
          · rename_i h; rw [abs_of_neg (lt_of_not_ge h)] at ht; linarith
        have e : y t = x t := by unfold y; rw [ha]; ring
        have hb := (fixb t (e.symm ▸ ht : |y t| = 1)).trans e
        have out : t ∉ A := fun h => (Finset.mem_filter.mp h).2 (ha.trans hb.symm)
        exact (if_neg out).trans ha
      refine ⟨s,ss,fix,fun l r i => ?_⟩
      let S := Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r)
      calc
        _ = ∑ t ∈ S, ((if t ∈ A then w t * u t i else 0) +
            (1/2:ℝ) * ((b t - y t) * u t i)) := by
          apply Finset.sum_congr rfl
          intro t _
          by_cases ht : t ∈ A
          · have ne : a t ≠ b t := (Finset.mem_filter.mp ht).2
            have e : a t = -b t := by
              rcases sa t with ha|ha <;> rcases sb t with hb|hb <;>
                simp_all only [ha,hb,ne_eq,not_true_eq_false,neg_neg]
            simp only [s,ht,if_true,y,e]
            ring
          have e : a t = b t := by
            by_contra ne
            exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩)
          simp only [s,ht,if_false,y,e]
          ring
        _ ≤ G + (1/2:ℝ) * (2*G + 2*(n:ℝ)/2^k) := by
          rw [Finset.sum_add_distrib,←Finset.mul_sum]
          exact add_le_add (ew l r i) (mul_le_mul_of_nonneg_left (eb l r i) (by norm_num))
        _ = _ := by rw [pow_succ]; ring
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2*(n:ℝ)) (by norm_num : (1:ℝ) < 2)
  obtain ⟨s,ss,fix,err⟩ := aux k
  exact ⟨s,ss,fix,fun l r i => (err l r i).trans
    (add_le_add_right ((div_le_one (by positivity : (0:ℝ) < 2^k)).mpr hk.le) _)⟩
