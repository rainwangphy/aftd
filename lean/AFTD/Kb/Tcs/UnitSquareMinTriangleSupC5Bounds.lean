import AFTD.Prelude
import AFTD.Kb.Tcs.UnitSquareMinTriangleSup
import AFTD.Kb.Tcs.IsUnitSquareConvexPointSet
import AFTD.Kb.Tcs.MinTriangleArea
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.TriangleArea

/-!
# unit_square_min_triangle_sup_c5_bounds

Topic: combinatorics   Node: 324764105632

Provenance: helper lemma. arXiv:2611.33233, Theorem 1.1; experiment 42551

The supremum unit_square_min_triangle_sup 5 satisfies (1 / 8 : ℝ) ≤ unit_square_min_triangle_sup 5 and unit_square_min_triangle_sup 5 < 32 / 125.
-/

noncomputable def unit_square_min_triangle_sup_c5_bounds_pt0 : Fin 2 → ℝ := ![0, 0]
noncomputable def unit_square_min_triangle_sup_c5_bounds_pt1 : Fin 2 → ℝ := ![1, 0]
noncomputable def unit_square_min_triangle_sup_c5_bounds_pt2 : Fin 2 → ℝ := ![1, 1]
noncomputable def unit_square_min_triangle_sup_c5_bounds_pt3 : Fin 2 → ℝ := ![(1/2 : ℝ), 1]
noncomputable def unit_square_min_triangle_sup_c5_bounds_pt4 : Fin 2 → ℝ := ![0, (1/2 : ℝ)]

/-- The pentagon with three corners of the unit square and the two adjacent edge midpoints. -/
noncomputable def unit_square_min_triangle_sup_c5_bounds_set : Finset (Fin 2 → ℝ) :=
  {unit_square_min_triangle_sup_c5_bounds_pt0, unit_square_min_triangle_sup_c5_bounds_pt1,
    unit_square_min_triangle_sup_c5_bounds_pt2, unit_square_min_triangle_sup_c5_bounds_pt3,
    unit_square_min_triangle_sup_c5_bounds_pt4}

private lemma unit_square_min_triangle_sup_c5_bounds_card :
    unit_square_min_triangle_sup_c5_bounds_set.card = 5 := by
  have h01 : unit_square_min_triangle_sup_c5_bounds_pt0 ≠ unit_square_min_triangle_sup_c5_bounds_pt1 := by
    intro h; have := congrFun h 0
    simp [unit_square_min_triangle_sup_c5_bounds_pt0, unit_square_min_triangle_sup_c5_bounds_pt1] at this
  have h02 : unit_square_min_triangle_sup_c5_bounds_pt0 ≠ unit_square_min_triangle_sup_c5_bounds_pt2 := by
    intro h; have := congrFun h 0
    simp [unit_square_min_triangle_sup_c5_bounds_pt0, unit_square_min_triangle_sup_c5_bounds_pt2] at this
  have h03 : unit_square_min_triangle_sup_c5_bounds_pt0 ≠ unit_square_min_triangle_sup_c5_bounds_pt3 := by
    intro h; have := congrFun h 0
    simp [unit_square_min_triangle_sup_c5_bounds_pt0, unit_square_min_triangle_sup_c5_bounds_pt3] at this
  have h04 : unit_square_min_triangle_sup_c5_bounds_pt0 ≠ unit_square_min_triangle_sup_c5_bounds_pt4 := by
    intro h; have := congrFun h 1
    simp [unit_square_min_triangle_sup_c5_bounds_pt0, unit_square_min_triangle_sup_c5_bounds_pt4] at this
  have h12 : unit_square_min_triangle_sup_c5_bounds_pt1 ≠ unit_square_min_triangle_sup_c5_bounds_pt2 := by
    intro h; have := congrFun h 1
    simp [unit_square_min_triangle_sup_c5_bounds_pt1, unit_square_min_triangle_sup_c5_bounds_pt2] at this
  have h13 : unit_square_min_triangle_sup_c5_bounds_pt1 ≠ unit_square_min_triangle_sup_c5_bounds_pt3 := by
    intro h; have := congrFun h 0
    simp [unit_square_min_triangle_sup_c5_bounds_pt1, unit_square_min_triangle_sup_c5_bounds_pt3] at this
  have h14 : unit_square_min_triangle_sup_c5_bounds_pt1 ≠ unit_square_min_triangle_sup_c5_bounds_pt4 := by
    intro h; have := congrFun h 0
    simp [unit_square_min_triangle_sup_c5_bounds_pt1, unit_square_min_triangle_sup_c5_bounds_pt4] at this
  have h23 : unit_square_min_triangle_sup_c5_bounds_pt2 ≠ unit_square_min_triangle_sup_c5_bounds_pt3 := by
    intro h; have := congrFun h 0
    simp [unit_square_min_triangle_sup_c5_bounds_pt2, unit_square_min_triangle_sup_c5_bounds_pt3] at this
  have h24 : unit_square_min_triangle_sup_c5_bounds_pt2 ≠ unit_square_min_triangle_sup_c5_bounds_pt4 := by
    intro h; have := congrFun h 0
    simp [unit_square_min_triangle_sup_c5_bounds_pt2, unit_square_min_triangle_sup_c5_bounds_pt4] at this
  have h34 : unit_square_min_triangle_sup_c5_bounds_pt3 ≠ unit_square_min_triangle_sup_c5_bounds_pt4 := by
    intro h; have := congrFun h 0
    simp [unit_square_min_triangle_sup_c5_bounds_pt3, unit_square_min_triangle_sup_c5_bounds_pt4] at this
  rw [unit_square_min_triangle_sup_c5_bounds_set, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  all_goals first
    | rfl
    | (simp [Finset.mem_insert, Finset.mem_singleton, h01, h02, h03, h04, h12, h13, h14, h23,
        h24, h34])

private lemma unit_square_min_triangle_sup_c5_bounds_coords :
    ∀ p ∈ unit_square_min_triangle_sup_c5_bounds_set, ∀ i : Fin 2, p i ∈ Set.Icc (0:ℝ) 1 := by
  intro p hp i
  simp only [unit_square_min_triangle_sup_c5_bounds_set, Finset.mem_insert,
    Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> fin_cases i
  all_goals
    simp [unit_square_min_triangle_sup_c5_bounds_pt0, unit_square_min_triangle_sup_c5_bounds_pt1,
      unit_square_min_triangle_sup_c5_bounds_pt2, unit_square_min_triangle_sup_c5_bounds_pt3,
      unit_square_min_triangle_sup_c5_bounds_pt4]
    try norm_num

private lemma unit_square_min_triangle_sup_c5_bounds_extreme_of_strict_max {E : Type*}
    [AddCommGroup E] [Module ℝ E] {P : Finset E} {p : E} (hp : p ∈ P) (φ : E →ₗ[ℝ] ℝ)
    (h : ∀ q ∈ P, q ≠ p → φ q < φ p) :
    p ∈ Set.extremePoints ℝ (convexHull ℝ (↑P : Set E)) := by
  classical
  rw [mem_extremePoints]
  constructor
  · exact subset_convexHull ℝ (↑P : Set E) hp
  · have hle : ∀ w ∈ convexHull ℝ (↑P : Set E), φ w ≤ φ p := by
      have hconv : Convex ℝ {w : E | φ w ≤ φ p} :=
        convex_halfSpace_le (φ.isLinear) (φ p)
      refine fun w hw => convexHull_min ?_ hconv hw
      intro q hq
      simp only [Set.mem_ofPred_eq]
      rcases eq_or_ne q p with rfl | hne
      · exact le_rfl
      · exact le_of_lt (h q (by simpa using hq) hne)
    have heq : ∀ w ∈ convexHull ℝ (↑P : Set E), φ w = φ p → w = p := by
      intro w hw hwp
      rw [Finset.mem_convexHull'] at hw
      obtain ⟨c, hc0, hc1, hcx⟩ := hw
      have hterms : ∀ q ∈ P, c q * φ q ≤ c q * φ p := by
        intro q hq
        rcases eq_or_ne q p with rfl | hne
        · simp
        · exact mul_le_mul_of_nonneg_left (le_of_lt (h q hq hne)) (hc0 q hq)
      have key : ∀ q ∈ P, c q * φ q = c q * φ p := by
        refine (Finset.sum_eq_sum_iff_of_le hterms).1 ?_
        have hL : ∑ q ∈ P, c q * φ q = φ p := by
          rw [← hwp, ← hcx, map_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [map_smul, smul_eq_mul]
        have hR : ∑ q ∈ P, c q * φ p = φ p := by
          rw [← Finset.sum_mul, hc1, one_mul]
        rw [hL, hR]
      have hone : ∀ q ∈ P, c q ≠ 0 → q = p := by
        intro q hq hne0
        by_contra hqp
        have hlt : φ q < φ p := h q hq hqp
        have h1 := hterms q hq
        have h2 := key q hq
        have hpos : 0 < c q := lt_of_le_of_ne (hc0 q hq) (Ne.symm hne0)
        nlinarith
      have hstep : ∑ q ∈ P, c q • q = ∑ q ∈ P, c q • p := by
        refine Finset.sum_congr rfl fun q hq => ?_
        by_cases h0 : c q = 0
        · rw [h0, zero_smul, zero_smul]
        · rw [hone q hq h0]
      rw [← hcx, hstep, ← Finset.sum_smul, hc1, one_smul]
    intro y hy z hz hseg
    rw [openSegment_eq_image] at hseg
    obtain ⟨t, ht, hpt⟩ := hseg
    rw [Set.mem_Ioo] at ht
    obtain ⟨ht0, ht1⟩ := ht
    have hy' : φ y ≤ φ p := hle y hy
    have hz' : φ z ≤ φ p := hle z hz
    have hφp : φ p = (1 - t) * φ y + t * φ z := by
      rw [← hpt, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : φ y = φ p := by nlinarith
    have h2 : φ z = φ p := by nlinarith
    exact ⟨heq y hy h1, heq z hz h2⟩

private lemma unit_square_min_triangle_sup_c5_bounds_extreme_of_coeffs
    {P : Finset (Fin 2 → ℝ)} {p : Fin 2 → ℝ} (hp : p ∈ P) (a b : ℝ)
    (h : ∀ q ∈ P, q ≠ p → a * q 0 + b * q 1 < a * p 0 + b * p 1) :
    p ∈ Set.extremePoints ℝ (convexHull ℝ (↑P : Set (Fin 2 → ℝ))) := by
  refine unit_square_min_triangle_sup_c5_bounds_extreme_of_strict_max hp
    (a • LinearMap.proj (0 : Fin 2) + b • LinearMap.proj (1 : Fin 2)) ?_
  intro q hq hne
  simpa using h q hq hne

private lemma unit_square_min_triangle_sup_c5_bounds_strict_max_all :
    (∀ q ∈ unit_square_min_triangle_sup_c5_bounds_set, q ≠ unit_square_min_triangle_sup_c5_bounds_pt0 →
      (-1 : ℝ) * q 0 + (-1) * q 1 <
        (-1) * unit_square_min_triangle_sup_c5_bounds_pt0 0 +
          (-1) * unit_square_min_triangle_sup_c5_bounds_pt0 1) ∧
    (∀ q ∈ unit_square_min_triangle_sup_c5_bounds_set, q ≠ unit_square_min_triangle_sup_c5_bounds_pt1 →
      (1 : ℝ) * q 0 + (-1) * q 1 <
        (1) * unit_square_min_triangle_sup_c5_bounds_pt1 0 +
          (-1) * unit_square_min_triangle_sup_c5_bounds_pt1 1) ∧
    (∀ q ∈ unit_square_min_triangle_sup_c5_bounds_set, q ≠ unit_square_min_triangle_sup_c5_bounds_pt2 →
      (1 : ℝ) * q 0 + (1) * q 1 <
        (1) * unit_square_min_triangle_sup_c5_bounds_pt2 0 +
          (1) * unit_square_min_triangle_sup_c5_bounds_pt2 1) ∧
    (∀ q ∈ unit_square_min_triangle_sup_c5_bounds_set, q ≠ unit_square_min_triangle_sup_c5_bounds_pt3 →
      (-1 : ℝ) * q 0 + (2) * q 1 <
        (-1) * unit_square_min_triangle_sup_c5_bounds_pt3 0 +
          (2) * unit_square_min_triangle_sup_c5_bounds_pt3 1) ∧
    (∀ q ∈ unit_square_min_triangle_sup_c5_bounds_set, q ≠ unit_square_min_triangle_sup_c5_bounds_pt4 →
      (-3 : ℝ) * q 0 + (2) * q 1 <
        (-3) * unit_square_min_triangle_sup_c5_bounds_pt4 0 +
          (2) * unit_square_min_triangle_sup_c5_bounds_pt4 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    intro q hq hne <;>
    simp only [unit_square_min_triangle_sup_c5_bounds_set, Finset.mem_insert,
      Finset.mem_singleton] at hq <;>
    rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hne
    | (simp [unit_square_min_triangle_sup_c5_bounds_pt0, unit_square_min_triangle_sup_c5_bounds_pt1,
        unit_square_min_triangle_sup_c5_bounds_pt2, unit_square_min_triangle_sup_c5_bounds_pt3,
        unit_square_min_triangle_sup_c5_bounds_pt4]; try norm_num)

private lemma unit_square_min_triangle_sup_c5_bounds_extreme :
    ∀ p ∈ unit_square_min_triangle_sup_c5_bounds_set,
      p ∈ Set.extremePoints ℝ
        (convexHull ℝ (↑unit_square_min_triangle_sup_c5_bounds_set : Set (Fin 2 → ℝ))) := by
  intro p hp
  obtain ⟨h0, h1, h2, h3, h4⟩ := unit_square_min_triangle_sup_c5_bounds_strict_max_all
  simp only [unit_square_min_triangle_sup_c5_bounds_set, Finset.mem_insert,
    Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact unit_square_min_triangle_sup_c5_bounds_extreme_of_coeffs
      (by simp [unit_square_min_triangle_sup_c5_bounds_set]) (-1) (-1) h0
  · exact unit_square_min_triangle_sup_c5_bounds_extreme_of_coeffs
      (by simp [unit_square_min_triangle_sup_c5_bounds_set]) 1 (-1) h1
  · exact unit_square_min_triangle_sup_c5_bounds_extreme_of_coeffs
      (by simp [unit_square_min_triangle_sup_c5_bounds_set]) 1 1 h2
  · exact unit_square_min_triangle_sup_c5_bounds_extreme_of_coeffs
      (by simp [unit_square_min_triangle_sup_c5_bounds_set]) (-1) 2 h3
  · exact unit_square_min_triangle_sup_c5_bounds_extreme_of_coeffs
      (by simp [unit_square_min_triangle_sup_c5_bounds_set]) (-3) 2 h4

private lemma unit_square_min_triangle_sup_c5_bounds_convex :
    is_unit_square_convex_point_set unit_square_min_triangle_sup_c5_bounds_set :=
  ⟨unit_square_min_triangle_sup_c5_bounds_coords, unit_square_min_triangle_sup_c5_bounds_extreme⟩

private lemma unit_square_min_triangle_sup_c5_bounds_min_ge :
    (1/8 : ℝ) ≤ min_triangle_area unit_square_min_triangle_sup_c5_bounds_set := by
  have h01 : unit_square_min_triangle_sup_c5_bounds_pt0 ≠ unit_square_min_triangle_sup_c5_bounds_pt1 := by
    intro h; have := congrFun h 0
    simp [unit_square_min_triangle_sup_c5_bounds_pt0, unit_square_min_triangle_sup_c5_bounds_pt1] at this
  have h02 : unit_square_min_triangle_sup_c5_bounds_pt0 ≠ unit_square_min_triangle_sup_c5_bounds_pt2 := by
    intro h; have := congrFun h 0
    simp [unit_square_min_triangle_sup_c5_bounds_pt0, unit_square_min_triangle_sup_c5_bounds_pt2] at this
  have h12 : unit_square_min_triangle_sup_c5_bounds_pt1 ≠ unit_square_min_triangle_sup_c5_bounds_pt2 := by
    intro h; have := congrFun h 1
    simp [unit_square_min_triangle_sup_c5_bounds_pt1, unit_square_min_triangle_sup_c5_bounds_pt2] at this
  rw [min_triangle_area]
  refine le_csInf ?hne ?hall
  · exact ⟨triangle_area unit_square_min_triangle_sup_c5_bounds_pt0
        unit_square_min_triangle_sup_c5_bounds_pt1 unit_square_min_triangle_sup_c5_bounds_pt2,
      unit_square_min_triangle_sup_c5_bounds_pt0, by simp [unit_square_min_triangle_sup_c5_bounds_set],
      unit_square_min_triangle_sup_c5_bounds_pt1, by simp [unit_square_min_triangle_sup_c5_bounds_set],
      unit_square_min_triangle_sup_c5_bounds_pt2, by simp [unit_square_min_triangle_sup_c5_bounds_set],
      h01, h12, h02, rfl⟩
  · rintro b ⟨p, hp, q, hq, r, hr, hpq, hqr, hpr, rfl⟩
    simp only [unit_square_min_triangle_sup_c5_bounds_set, Finset.mem_insert,
      Finset.mem_singleton] at hp hq hr
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hpq
      | exact absurd rfl hqr
      | exact absurd rfl hpr
      | (simp [triangle_area, unit_square_min_triangle_sup_c5_bounds_pt0,
          unit_square_min_triangle_sup_c5_bounds_pt1, unit_square_min_triangle_sup_c5_bounds_pt2,
          unit_square_min_triangle_sup_c5_bounds_pt3, unit_square_min_triangle_sup_c5_bounds_pt4];
          try norm_num)

private lemma unit_square_min_triangle_sup_c5_bounds_exists_triple_sorted_x
    {S : Finset (Fin 2 → ℝ)} (h3 : 3 ≤ S.card) :
    ∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S, A ≠ B ∧ B ≠ C ∧ A ≠ C ∧ A 0 ≤ B 0 ∧ B 0 ≤ C 0 := by
  classical
  have hS1 : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨A, hA_mem, hA_min⟩ := Finset.exists_min_image S (fun p => p 0) hS1
  have hcard1 : (S.erase A).card = S.card - 1 := Finset.card_erase_of_mem hA_mem
  have hS2 : (S.erase A).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨B, hB_mem, hB_min⟩ := Finset.exists_min_image (S.erase A) (fun p => p 0) hS2
  have hB_memS : B ∈ S := Finset.mem_of_mem_erase hB_mem
  have hBA : B ≠ A := (Finset.mem_erase.1 hB_mem).1
  have hcard2 : ((S.erase A).erase B).card = (S.erase A).card - 1 := Finset.card_erase_of_mem hB_mem
  have hS3 : ((S.erase A).erase B).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨C, hC_mem, hC_min⟩ := Finset.exists_min_image ((S.erase A).erase B) (fun p => p 0) hS3
  have hC_mem' : C ∈ S.erase A := Finset.mem_of_mem_erase hC_mem
  have hC_memS : C ∈ S := Finset.mem_of_mem_erase hC_mem'
  refine ⟨A, hA_mem, B, hB_memS, C, hC_memS, Ne.symm hBA, ?_, ?_, hA_min B hB_memS,
    hB_min C hC_mem'⟩
  · exact Ne.symm (Finset.mem_erase.1 hC_mem).1
  · exact Ne.symm (Finset.mem_erase.1 hC_mem').1

private lemma unit_square_min_triangle_sup_c5_bounds_triangle_area_box_le {A B C : Fin 2 → ℝ}
    (hAB : A 0 ≤ B 0) (hBC : B 0 ≤ C 0) {L M : ℝ} (hM : 0 ≤ M)
    (hL : C 0 - A 0 ≤ L) (hM1 : |C 1 - B 1| ≤ M) (hM2 : |B 1 - A 1| ≤ M) :
    triangle_area A B C ≤ L * M / 2 := by
  have hid : (B 0 - A 0) * (C 1 - B 1) + (B 0 - C 0) * (B 1 - A 1)
      = (B 0 - A 0) * (C 1 - A 1) - (C 0 - A 0) * (B 1 - A 1) := by ring
  have h1 : |B 0 - A 0| = B 0 - A 0 := abs_of_nonneg (by linarith)
  have h2 : |B 0 - C 0| = C 0 - B 0 := by
    rw [abs_of_nonpos (by linarith)]; ring
  have h3 : |(B 0 - A 0) * (C 1 - B 1) + (B 0 - C 0) * (B 1 - A 1)| ≤ (C 0 - A 0) * M := by
    calc |(B 0 - A 0) * (C 1 - B 1) + (B 0 - C 0) * (B 1 - A 1)|
        ≤ |(B 0 - A 0) * (C 1 - B 1)| + |(B 0 - C 0) * (B 1 - A 1)| := abs_add_le _ _
      _ = (B 0 - A 0) * |C 1 - B 1| + (C 0 - B 0) * |B 1 - A 1| := by
          rw [abs_mul, abs_mul, h1, h2]
      _ ≤ (B 0 - A 0) * M + (C 0 - B 0) * M := by
          exact add_le_add (mul_le_mul_of_nonneg_left hM1 (by linarith))
            (mul_le_mul_of_nonneg_left hM2 (by linarith))
      _ = (C 0 - A 0) * M := by ring
  have hstep : (C 0 - A 0) * M ≤ L * M := mul_le_mul_of_nonneg_right hL hM
  have h3' : |(B 0 - A 0) * (C 1 - B 1) + (B 0 - C 0) * (B 1 - A 1)| ≤ L * M := le_trans h3 hstep
  simp only [triangle_area]
  rw [← hid]
  nlinarith [h3', abs_nonneg ((B 0 - A 0) * (C 1 - B 1) + (B 0 - C 0) * (B 1 - A 1))]

private lemma unit_square_min_triangle_sup_c5_bounds_exists_triple_area_quarter
    {P T : Finset (Fin 2 → ℝ)} (hTP : T ⊆ P) (h3 : 3 ≤ T.card) {xlo xhi : ℝ}
    (hx : ∀ p ∈ T, xlo ≤ p 0 ∧ p 0 ≤ xhi) (hwidth : xhi - xlo ≤ 1/2)
    (hy : ∀ p ∈ P, p 1 ∈ Set.Icc (0:ℝ) 1) :
    ∃ A ∈ P, ∃ B ∈ P, ∃ C ∈ P, A ≠ B ∧ B ≠ C ∧ A ≠ C ∧ triangle_area A B C ≤ 1/4 := by
  classical
  obtain ⟨A, hA, B, hB, C, hC, hAB, hBC, hAC, hAxB, hBxC⟩ :=
    unit_square_min_triangle_sup_c5_bounds_exists_triple_sorted_x h3
  refine ⟨A, hTP hA, B, hTP hB, C, hTP hC, hAB, hBC, hAC, ?_⟩
  have hA0 := hx A hA
  have hC0 := hx C hC
  have hL : C 0 - A 0 ≤ 1/2 := by linarith [hA0.1, hC0.2]
  have h1 := hy A (hTP hA)
  have h2 := hy B (hTP hB)
  have h3' := hy C (hTP hC)
  have hb1 : |C 1 - B 1| ≤ 1 := by
    rw [abs_sub_le_iff]; exact ⟨by linarith [h3'.2, h2.1], by linarith [h2.2, h3'.1]⟩
  have hb2 : |B 1 - A 1| ≤ 1 := by
    rw [abs_sub_le_iff]; exact ⟨by linarith [h2.2, h1.1], by linarith [h1.2, h2.1]⟩
  have hres := unit_square_min_triangle_sup_c5_bounds_triangle_area_box_le hAxB hBxC
    (L := 1/2) (M := 1) (by norm_num) hL hb1 hb2
  have hval : (1:ℝ)/2 * 1 / 2 = 1/4 := by norm_num
  rw [hval] at hres
  exact hres

private lemma unit_square_min_triangle_sup_c5_bounds_min_triangle_area_le_quarter
    {P : Finset (Fin 2 → ℝ)} (hcard : P.card = 5)
    (hbox : ∀ p ∈ P, ∀ i : Fin 2, p i ∈ Set.Icc (0:ℝ) 1) :
    min_triangle_area P ≤ 1/4 := by
  classical
  have hsplit : (P.filter (fun p : Fin 2 → ℝ => p 0 ≤ 1/2)).card
      + (P.filter (fun p : Fin 2 → ℝ => ¬ p 0 ≤ 1/2)).card = P.card :=
    Finset.card_filter_add_card_filter_not _
  have hcase : 3 ≤ (P.filter (fun p : Fin 2 → ℝ => p 0 ≤ 1/2)).card ∨
      3 ≤ (P.filter (fun p : Fin 2 → ℝ => ¬ p 0 ≤ 1/2)).card := by omega
  have hy : ∀ p ∈ P, p 1 ∈ Set.Icc (0:ℝ) 1 := fun p hp => hbox p hp 1
  have hmain : ∃ A ∈ P, ∃ B ∈ P, ∃ C ∈ P, A ≠ B ∧ B ≠ C ∧ A ≠ C ∧ triangle_area A B C ≤ 1/4 := by
    rcases hcase with h3 | h3
    · refine unit_square_min_triangle_sup_c5_bounds_exists_triple_area_quarter
        (T := P.filter (fun p : Fin 2 → ℝ => p 0 ≤ 1/2)) (Finset.filter_subset _ _) h3
        (xlo := 0) (xhi := 1/2) ?_ (by norm_num) hy
      intro p hp
      exact ⟨(hbox p (Finset.filter_subset _ _ hp) 0).1, (Finset.mem_filter.1 hp).2⟩
    · refine unit_square_min_triangle_sup_c5_bounds_exists_triple_area_quarter
        (T := P.filter (fun p : Fin 2 → ℝ => ¬ p 0 ≤ 1/2)) (Finset.filter_subset _ _) h3
        (xlo := 1/2) (xhi := 1) ?_ (by norm_num) hy
      intro p hp
      exact ⟨le_of_lt (not_le.1 (Finset.mem_filter.1 hp).2),
        (hbox p (Finset.filter_subset _ _ hp) 0).2⟩
  obtain ⟨A, hA, B, hB, C, hC, hAB, hBC, hAC, hArea⟩ := hmain
  have hle : min_triangle_area P ≤ triangle_area A B C := by
    rw [min_triangle_area]
    refine csInf_le ?hbdd ⟨A, hA, B, hB, C, hC, hAB, hBC, hAC, rfl⟩
    refine ⟨0, ?_⟩
    rintro a ⟨p, -, q, -, r, -, -, -, -, rfl⟩
    exact mul_nonneg (by norm_num) (abs_nonneg _)
  linarith

/-- Bounds on C_5(Q): 1/8 ≤ C_5(Q) < 32/125. -/
theorem unit_square_min_triangle_sup_c5_bounds : (1 / 8 : ℝ) ≤ unit_square_min_triangle_sup 5 ∧ unit_square_min_triangle_sup 5 < 32 / 125 := by
  classical
  have hdef : unit_square_min_triangle_sup 5
      = sSup {m : ℝ | ∃ P : Finset (Fin 2 → ℝ), P.card = 5 ∧
          is_unit_square_convex_point_set P ∧ m = min_triangle_area P} := rfl
  rw [hdef]
  have hmem : min_triangle_area unit_square_min_triangle_sup_c5_bounds_set ∈
      {m : ℝ | ∃ P : Finset (Fin 2 → ℝ), P.card = 5 ∧
        is_unit_square_convex_point_set P ∧ m = min_triangle_area P} :=
    ⟨unit_square_min_triangle_sup_c5_bounds_set, unit_square_min_triangle_sup_c5_bounds_card,
      unit_square_min_triangle_sup_c5_bounds_convex, rfl⟩
  have hne : ({m : ℝ | ∃ P : Finset (Fin 2 → ℝ), P.card = 5 ∧
      is_unit_square_convex_point_set P ∧ m = min_triangle_area P} : Set ℝ).Nonempty := ⟨_, hmem⟩
  have hub : ∀ m ∈ {m : ℝ | ∃ P : Finset (Fin 2 → ℝ), P.card = 5 ∧
      is_unit_square_convex_point_set P ∧ m = min_triangle_area P}, m ≤ 1/4 := by
    rintro m ⟨P, hPcard, hPconv, rfl⟩
    exact unit_square_min_triangle_sup_c5_bounds_min_triangle_area_le_quarter hPcard hPconv.1
  have hbdd : BddAbove {m : ℝ | ∃ P : Finset (Fin 2 → ℝ), P.card = 5 ∧
      is_unit_square_convex_point_set P ∧ m = min_triangle_area P} :=
    ⟨1/4, fun m hm => hub m hm⟩
  constructor
  · have h1 := le_csSup hbdd hmem
    have h2 := unit_square_min_triangle_sup_c5_bounds_min_ge
    linarith
  · have h2 := csSup_le hne hub
    linarith
