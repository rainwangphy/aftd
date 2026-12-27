import AFTD.Prelude

/-!
# balanced_chain_float

Topic: combinatorics   Node: 7ab8718e528b

Provenance: helper lemma. OP-4444, arXiv:2612.39219 §§2, 6 and 7. Helper for balanced_chain_projection_product and the size question balanced_chain_quadratic.

For every real matrix with b rows and p columns, there is a vector in the kernel with all coordinates in the interval from −1 to 1 and at most b coordinates strictly inside it.
-/

open Finset
set_option maxHeartbeats 1300000 in

theorem balanced_chain_float {p b : ℕ} (v : Fin b → Fin p → ℝ) :
    ∃ x : Fin p → ℝ, (∀ i, |x i| ≤ 1) ∧ (∀ j, ∑ i, v j i * x i = 0) ∧
      (univ.filter fun i => |x i| < 1).card ≤ b := by
  classical
  let live := fun x : Fin p → ℝ => univ.filter fun i => |x i| < 1
  have feasible : ∃ m : ℕ, ∃ x : Fin p → ℝ, (∀ i, |x i| ≤ 1) ∧
      (∀ j, ∑ i, v j i * x i = 0) ∧ (live x).card = m :=
    ⟨_, fun _ => 0, by simp, by simp, rfl⟩
  obtain ⟨x, hx, hz, hm⟩ := Nat.find_spec feasible
  refine ⟨x, hx, hz, ?_⟩
  let S := live x
  change S.card ≤ b
  by_contra! hbig
  -- A nonzero direction supported on the unfixed coordinates.
  have hd : ¬ LinearIndepOn ℝ (fun i j => v j i) (S : Set (Fin p)) := by
    intro hl
    change LinearIndependent ℝ (fun i : ↥S => fun j => v j i) at hl
    have hc : S.card ≤ b := by
      simpa [Module.finrank_pi] using hl.fintype_card_le_finrank
    exact hbig.not_ge hc
  obtain ⟨w, hw, a, ha, hwa⟩ := not_linearIndepOn_finset_iff.mp hd
  have row (j : Fin b) : (∑ i ∈ S, w i * v j i) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      using congrFun hw j
  -- Advance to the first time any of these coordinates hits the boundary.
  let T := S.filter fun i => w i ≠ 0
  let u := fun i => if 0 < w i then (1 - x i) / w i else (-1 - x i) / w i
  have ht : T.Nonempty := ⟨a, mem_filter.mpr ⟨ha, hwa⟩⟩
  obtain ⟨r, hr, hmin⟩ := T.exists_min_image u ht
  have hit (i) (hi : i ∈ T) : 0 < u i ∧ |x i + u i * w i| = 1 ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ u i → |x i + t * w i| ≤ 1 := by
    obtain ⟨hS, hne⟩ := mem_filter.mp hi
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (show |x i| < 1 from (mem_filter.mp hS).2)
    dsimp only [u]
    by_cases hp : 0 < w i
    · rw [if_pos hp]
      refine ⟨div_pos (sub_pos.mpr hhi) hp, ?_, ?_⟩
      · rw [div_mul_cancel₀ _ hne, show x i + (1 - x i) = 1 by ring, abs_one]
      · intro t ht₀ ht₁
        have lo := mul_nonneg ht₀ hp.le
        have hi' := mul_le_mul_of_nonneg_right ht₁ hp.le
        rw [div_mul_cancel₀ _ hne] at hi'
        exact abs_le.mpr ⟨by linarith only [hlo, lo], by linarith only [hi']⟩
    · have hn : w i < 0 := lt_of_le_of_ne (le_of_not_gt hp) hne
      rw [if_neg hp]
      refine ⟨div_pos_of_neg_of_neg (sub_neg.mpr hlo) hn, ?_, ?_⟩
      · rw [div_mul_cancel₀ _ hne, show x i + (-1 - x i) = -1 by ring, abs_neg, abs_one]
      · intro t ht₀ ht₁
        have hi' := mul_nonpos_of_nonneg_of_nonpos ht₀ hn.le
        have lo := mul_le_mul_of_nonpos_right ht₁ hn.le
        rw [div_mul_cancel₀ _ hne] at lo
        exact abs_le.mpr ⟨by linarith only [lo], by linarith only [hhi, hi']⟩
  let y := fun i => if i ∈ S then x i + u r * w i else x i
  have hout (i) (hi : i ∉ S) : y i = x i := if_neg hi
  have hy (i) : |y i| ≤ 1 := by
    by_cases hi : i ∈ S
    · dsimp only [y]
      rw [if_pos hi]
      by_cases hv : w i = 0
      · simpa [hv] using hx i
      · have hiT : i ∈ T := mem_filter.mpr ⟨hi, hv⟩
        exact (hit i hiT).2.2 _ (hit r hr).1.le (hmin i hiT)
    · rw [hout i hi]
      exact hx i
  have keep (j) : (∑ i, v j i * y i) = 0 := by
    calc
      _ = (∑ i, v j i * x i) + ∑ i, v j i * (y i - x i) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ = ∑ i ∈ S, v j i * (y i - x i) := by
        rw [hz, zero_add]
        symm
        refine sum_subset (subset_univ S) ?_
        intro i _ hi
        rw [hout i hi, sub_self, mul_zero]
      _ = u r * ∑ i ∈ S, w i * v j i := by
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro i hi
        have he : y i = x i + u r * w i := if_pos hi
        rw [he]
        ring
      _ = 0 := by rw [row, mul_zero]
  have hsub : live y ⊆ S := by
    intro i hi
    by_contra hi'
    have hlt : |y i| < 1 := (mem_filter.mp hi).2
    rw [hout i hi'] at hlt
    exact hi' (mem_filter.mpr ⟨mem_univ i, hlt⟩)
  have hrS : r ∈ S := (mem_filter.mp hr).1
  have hfreeze : r ∉ live y := by
    intro hr'
    have hlt : |y r| < 1 := (mem_filter.mp hr').2
    have he : y r = x r + u r * w r := if_pos hrS
    rw [he, (hit r hr).2.1] at hlt
    exact lt_irrefl _ hlt
  have hcard := card_lt_card ((ssubset_iff_of_subset hsub).mpr ⟨r, hrS, hfreeze⟩)
  exact Nat.find_min feasible (lt_of_lt_of_eq hcard hm) ⟨y, hy, keep, rfl⟩
