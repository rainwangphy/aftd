import AFTD.Prelude

/-!
# coloring_profile_row_product

Topic: information   Node: fcb6f8d1d4cb

Provenance: helper lemma. Scalar certificate for coloring_profile_shared_budget toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

Let F be a finite set of rows, 0≤R(i)≤u on F, s,u positive and s+u≤1. For every T⊆F, the product of s+R(i) over T is at least the exponential of |F| log s plus (sum of all R over F) times (log(s+u)−log s)/u.
-/

open Finset in
theorem coloring_profile_row_product
    {ι : Type} (F : Finset ι) (R : ι → ℝ) {s u : ℝ} (hs : 0 < s) (hu : 0 < u)
    (hpos : ∀ i ∈ F, 0 ≤ R i) (hcap : ∀ i ∈ F, R i ≤ u) (hmax : s+u ≤ 1)
    (T : Finset ι) (ht : T ⊆ F) :
    Real.exp ((F.card : ℝ)*Real.log s +
      (∑ i ∈ F, R i)*((Real.log (s+u)-Real.log s)/u)) ≤ ∏ i ∈ T, (s+R i) := by
  classical
  have hd (i) (hi : i ∈ F) : 0 < s+R i := add_pos_of_pos_of_nonneg hs (hpos i hi)
  have h1 (i) (hi : i ∈ F) :
      Real.log s + R i*((Real.log (s+u)-Real.log s)/u) ≤ Real.log (s+R i) := by
    have hr := div_nonneg (hpos i hi) hu.le
    have hle : 0 ≤ 1 - R i/u := sub_nonneg.mpr ((div_le_one hu).mpr (hcap i hi))
    have hc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr hs)
      (Set.mem_Ioi.mpr (add_pos hs hu)) hle hr (by ring)
    simp only [smul_eq_mul] at hc
    rw [show (1-R i/u)*s+R i/u*(s+u) = s+R i by field_simp; ring] at hc
    refine le_trans (le_of_eq ?_) hc
    ring
  have hh := sum_le_sum h1
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,← Real.log_prod
    (fun i hi => (hd i hi).ne')] at hh
  refine (Real.exp_le_exp.mpr hh).trans ?_
  rw [Real.exp_log (prod_pos hd),← prod_sdiff ht]
  apply mul_le_of_le_one_left (prod_nonneg fun i hi => (hd i (ht hi)).le)
  exact prod_le_one (fun i hi => (hd i (mem_sdiff.mp hi).1).le)
    fun i hi => (add_le_add_right (hcap i (mem_sdiff.mp hi).1) s).trans hmax
