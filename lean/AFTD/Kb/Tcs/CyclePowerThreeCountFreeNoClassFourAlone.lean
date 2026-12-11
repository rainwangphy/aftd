import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight

/-!
# cycle_power_three_count_free_no_class_four_alone

Topic: combinatorics   Node: 8a55050d1783

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-11); no claim about the open problem itself.

Let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent 3, D = 8 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < 3 and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+8-2^i); covered: for 1 <= d < 8 and every v some a < 8-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Then the class rooted at 0 is not one that contains the offset 4 and contains none of the offsets 1, 6, 3; stated as: these hypotheses on x 0 give a contradiction (False).
-/

theorem cycle_power_three_count_free_no_class_four_alone (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight 3 (x p) =
      (Finset.range (2^3)).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < 3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^3-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^3 → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^3-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (h_0_4 : x (0) 4 = true) (h_0_1 : x (0) 1 = false) (h_0_6 : x (0) 6 = false) (h_0_3 : x (0) 3 = false) : False := by
  have htree : ∀ q : ℤ, ((!x q 1 || x q 7) && (!x q 3 || x q 7) && (!x q 6 || x q 0) && (!x q 4 || x q 0) && (!x q 2 || x q 6) && (!x q 5 || x q 1)) = true := by
    intro q
    have h0 := hexact 0 (by norm_num) q
    have h := htight q
    unfold cycle_power_dyadic_class_weight at h
    norm_num [Finset.sum_range_succ] at h h0
    revert h h0
    generalize x q 0 = c0; generalize x q 1 = c1; generalize x q 2 = c2; generalize x q 3 = c3
    generalize x q 4 = c4; generalize x q 5 = c5; generalize x q 6 = c6; generalize x q 7 = c7
    revert c0 c1 c2 c3 c4 c5 c6 c7
    decide
  have C_cov_1_m4 : ((x (-4) 0 && x (-4) 1) || (x (-5) 1 && x (-5) 2) || (x (-6) 2 && x (-6) 3) || (x (-7) 3 && x (-7) 4) || (x (-8) 4 && x (-8) 5) || (x (-9) 5 && x (-9) 6) || (x (-10) 6 && x (-10) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 1 (by norm_num) (by norm_num) (-4)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_1_m8 : ((x (-8) 0 && x (-8) 1) || (x (-9) 1 && x (-9) 2) || (x (-10) 2 && x (-10) 3) || (x (-11) 3 && x (-11) 4) || (x (-12) 4 && x (-12) 5) || (x (-13) 5 && x (-13) 6) || (x (-14) 6 && x (-14) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 1 (by norm_num) (by norm_num) (-8)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_1_0 : ((x (0) 0 && x (0) 1) || (x (-1) 1 && x (-1) 2) || (x (-2) 2 && x (-2) 3) || (x (-3) 3 && x (-3) 4) || (x (-4) 4 && x (-4) 5) || (x (-5) 5 && x (-5) 6) || (x (-6) 6 && x (-6) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 1 (by norm_num) (by norm_num) (0)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_2_m2 : ((x (-2) 0 && x (-2) 2) || (x (-3) 1 && x (-3) 3) || (x (-4) 2 && x (-4) 4) || (x (-5) 3 && x (-5) 5) || (x (-6) 4 && x (-6) 6) || (x (-7) 5 && x (-7) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 2 (by norm_num) (by norm_num) (-2)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_2_m4 : ((x (-4) 0 && x (-4) 2) || (x (-5) 1 && x (-5) 3) || (x (-6) 2 && x (-6) 4) || (x (-7) 3 && x (-7) 5) || (x (-8) 4 && x (-8) 6) || (x (-9) 5 && x (-9) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 2 (by norm_num) (by norm_num) (-4)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_2_m6 : ((x (-6) 0 && x (-6) 2) || (x (-7) 1 && x (-7) 3) || (x (-8) 2 && x (-8) 4) || (x (-9) 3 && x (-9) 5) || (x (-10) 4 && x (-10) 6) || (x (-11) 5 && x (-11) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 2 (by norm_num) (by norm_num) (-6)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_2_m8 : ((x (-8) 0 && x (-8) 2) || (x (-9) 1 && x (-9) 3) || (x (-10) 2 && x (-10) 4) || (x (-11) 3 && x (-11) 5) || (x (-12) 4 && x (-12) 6) || (x (-13) 5 && x (-13) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 2 (by norm_num) (by norm_num) (-8)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_2_0 : ((x (0) 0 && x (0) 2) || (x (-1) 1 && x (-1) 3) || (x (-2) 2 && x (-2) 4) || (x (-3) 3 && x (-3) 5) || (x (-4) 4 && x (-4) 6) || (x (-5) 5 && x (-5) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 2 (by norm_num) (by norm_num) (0)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_2_1 : ((x (1) 0 && x (1) 2) || (x (0) 1 && x (0) 3) || (x (-1) 2 && x (-1) 4) || (x (-2) 3 && x (-2) 5) || (x (-3) 4 && x (-3) 6) || (x (-4) 5 && x (-4) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 2 (by norm_num) (by norm_num) (1)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_3_m3 : ((x (-3) 0 && x (-3) 3) || (x (-4) 1 && x (-4) 4) || (x (-5) 2 && x (-5) 5) || (x (-6) 3 && x (-6) 6) || (x (-7) 4 && x (-7) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 3 (by norm_num) (by norm_num) (-3)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_3_m4 : ((x (-4) 0 && x (-4) 3) || (x (-5) 1 && x (-5) 4) || (x (-6) 2 && x (-6) 5) || (x (-7) 3 && x (-7) 6) || (x (-8) 4 && x (-8) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 3 (by norm_num) (by norm_num) (-4)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_3_m7 : ((x (-7) 0 && x (-7) 3) || (x (-8) 1 && x (-8) 4) || (x (-9) 2 && x (-9) 5) || (x (-10) 3 && x (-10) 6) || (x (-11) 4 && x (-11) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 3 (by norm_num) (by norm_num) (-7)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_3_m8 : ((x (-8) 0 && x (-8) 3) || (x (-9) 1 && x (-9) 4) || (x (-10) 2 && x (-10) 5) || (x (-11) 3 && x (-11) 6) || (x (-12) 4 && x (-12) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 3 (by norm_num) (by norm_num) (-8)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_3_m9 : ((x (-9) 0 && x (-9) 3) || (x (-10) 1 && x (-10) 4) || (x (-11) 2 && x (-11) 5) || (x (-12) 3 && x (-12) 6) || (x (-13) 4 && x (-13) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 3 (by norm_num) (by norm_num) (-9)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_3_0 : ((x (0) 0 && x (0) 3) || (x (-1) 1 && x (-1) 4) || (x (-2) 2 && x (-2) 5) || (x (-3) 3 && x (-3) 6) || (x (-4) 4 && x (-4) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 3 (by norm_num) (by norm_num) (0)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_3_1 : ((x (1) 0 && x (1) 3) || (x (0) 1 && x (0) 4) || (x (-1) 2 && x (-1) 5) || (x (-2) 3 && x (-2) 6) || (x (-3) 4 && x (-3) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 3 (by norm_num) (by norm_num) (1)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_m1 : ((x (-1) 0 && x (-1) 5) || (x (-2) 1 && x (-2) 6) || (x (-3) 2 && x (-3) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (-1)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_m10 : ((x (-10) 0 && x (-10) 5) || (x (-11) 1 && x (-11) 6) || (x (-12) 2 && x (-12) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (-10)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_m11 : ((x (-11) 0 && x (-11) 5) || (x (-12) 1 && x (-12) 6) || (x (-13) 2 && x (-13) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (-11)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_m12 : ((x (-12) 0 && x (-12) 5) || (x (-13) 1 && x (-13) 6) || (x (-14) 2 && x (-14) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (-12)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_m2 : ((x (-2) 0 && x (-2) 5) || (x (-3) 1 && x (-3) 6) || (x (-4) 2 && x (-4) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (-2)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_m3 : ((x (-3) 0 && x (-3) 5) || (x (-4) 1 && x (-4) 6) || (x (-5) 2 && x (-5) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (-3)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_m4 : ((x (-4) 0 && x (-4) 5) || (x (-5) 1 && x (-5) 6) || (x (-6) 2 && x (-6) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (-4)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_m5 : ((x (-5) 0 && x (-5) 5) || (x (-6) 1 && x (-6) 6) || (x (-7) 2 && x (-7) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (-5)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_m6 : ((x (-6) 0 && x (-6) 5) || (x (-7) 1 && x (-7) 6) || (x (-8) 2 && x (-8) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (-6)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_m7 : ((x (-7) 0 && x (-7) 5) || (x (-8) 1 && x (-8) 6) || (x (-9) 2 && x (-9) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (-7)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_m8 : ((x (-8) 0 && x (-8) 5) || (x (-9) 1 && x (-9) 6) || (x (-10) 2 && x (-10) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (-8)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_m9 : ((x (-9) 0 && x (-9) 5) || (x (-10) 1 && x (-10) 6) || (x (-11) 2 && x (-11) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (-9)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_0 : ((x (0) 0 && x (0) 5) || (x (-1) 1 && x (-1) 6) || (x (-2) 2 && x (-2) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (0)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_ex_0_m1 : (x (-1) 0 && x (-1) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-1); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m10 : (x (-10) 0 && x (-10) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-10); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m11 : (x (-11) 0 && x (-11) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-11); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m12 : (x (-12) 0 && x (-12) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-12); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m13 : (x (-13) 0 && x (-13) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-13); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m14 : (x (-14) 0 && x (-14) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-14); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m15 : (x (-15) 0 && x (-15) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-15); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m16 : (x (-16) 0 && x (-16) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-16); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m17 : (x (-17) 0 && x (-17) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-17); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m2 : (x (-2) 0 && x (-2) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-2); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m3 : (x (-3) 0 && x (-3) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-3); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m4 : (x (-4) 0 && x (-4) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-4); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m5 : (x (-5) 0 && x (-5) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-5); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m6 : (x (-6) 0 && x (-6) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-6); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m7 : (x (-7) 0 && x (-7) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-7); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m8 : (x (-8) 0 && x (-8) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-8); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m9 : (x (-9) 0 && x (-9) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-9); simpa [Finset.sum_range_succ] using h
  have C_ex_0_0 : (x (0) 0 && x (0) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (0); simpa [Finset.sum_range_succ] using h
  have C_ex_0_1 : (x (1) 0 && x (1) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (1); simpa [Finset.sum_range_succ] using h
  have C_ex_0_2 : (x (2) 0 && x (2) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (2); simpa [Finset.sum_range_succ] using h
  have C_ex_1_m1 : (x (-1) 0 && x (-1) 6).toNat + (x (-2) 1 && x (-2) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (-1); simpa [Finset.sum_range_succ] using h
  have C_ex_1_m10 : (x (-10) 0 && x (-10) 6).toNat + (x (-11) 1 && x (-11) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (-10); simpa [Finset.sum_range_succ] using h
  have C_ex_1_m11 : (x (-11) 0 && x (-11) 6).toNat + (x (-12) 1 && x (-12) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (-11); simpa [Finset.sum_range_succ] using h
  have C_ex_1_m12 : (x (-12) 0 && x (-12) 6).toNat + (x (-13) 1 && x (-13) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (-12); simpa [Finset.sum_range_succ] using h
  have C_ex_1_m13 : (x (-13) 0 && x (-13) 6).toNat + (x (-14) 1 && x (-14) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (-13); simpa [Finset.sum_range_succ] using h
  have C_ex_1_m14 : (x (-14) 0 && x (-14) 6).toNat + (x (-15) 1 && x (-15) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (-14); simpa [Finset.sum_range_succ] using h
  have C_ex_1_m2 : (x (-2) 0 && x (-2) 6).toNat + (x (-3) 1 && x (-3) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (-2); simpa [Finset.sum_range_succ] using h
  have C_ex_1_m3 : (x (-3) 0 && x (-3) 6).toNat + (x (-4) 1 && x (-4) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (-3); simpa [Finset.sum_range_succ] using h
  have C_ex_1_m4 : (x (-4) 0 && x (-4) 6).toNat + (x (-5) 1 && x (-5) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (-4); simpa [Finset.sum_range_succ] using h
  have C_ex_1_m5 : (x (-5) 0 && x (-5) 6).toNat + (x (-6) 1 && x (-6) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (-5); simpa [Finset.sum_range_succ] using h
  have C_ex_1_m6 : (x (-6) 0 && x (-6) 6).toNat + (x (-7) 1 && x (-7) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (-6); simpa [Finset.sum_range_succ] using h
  have C_ex_1_m7 : (x (-7) 0 && x (-7) 6).toNat + (x (-8) 1 && x (-8) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (-7); simpa [Finset.sum_range_succ] using h
  have C_ex_1_m8 : (x (-8) 0 && x (-8) 6).toNat + (x (-9) 1 && x (-9) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (-8); simpa [Finset.sum_range_succ] using h
  have C_ex_1_m9 : (x (-9) 0 && x (-9) 6).toNat + (x (-10) 1 && x (-10) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (-9); simpa [Finset.sum_range_succ] using h
  have C_ex_1_0 : (x (0) 0 && x (0) 6).toNat + (x (-1) 1 && x (-1) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (0); simpa [Finset.sum_range_succ] using h
  have C_ex_1_1 : (x (1) 0 && x (1) 6).toNat + (x (0) 1 && x (0) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (1); simpa [Finset.sum_range_succ] using h
  have C_ex_2_m1 : (x (-1) 0 && x (-1) 4).toNat + (x (-2) 1 && x (-2) 5).toNat + (x (-3) 2 && x (-3) 6).toNat + (x (-4) 3 && x (-4) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (-1); simpa [Finset.sum_range_succ] using h
  have C_ex_2_m10 : (x (-10) 0 && x (-10) 4).toNat + (x (-11) 1 && x (-11) 5).toNat + (x (-12) 2 && x (-12) 6).toNat + (x (-13) 3 && x (-13) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (-10); simpa [Finset.sum_range_succ] using h
  have C_ex_2_m11 : (x (-11) 0 && x (-11) 4).toNat + (x (-12) 1 && x (-12) 5).toNat + (x (-13) 2 && x (-13) 6).toNat + (x (-14) 3 && x (-14) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (-11); simpa [Finset.sum_range_succ] using h
  have C_ex_2_m12 : (x (-12) 0 && x (-12) 4).toNat + (x (-13) 1 && x (-13) 5).toNat + (x (-14) 2 && x (-14) 6).toNat + (x (-15) 3 && x (-15) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (-12); simpa [Finset.sum_range_succ] using h
  have C_ex_2_m13 : (x (-13) 0 && x (-13) 4).toNat + (x (-14) 1 && x (-14) 5).toNat + (x (-15) 2 && x (-15) 6).toNat + (x (-16) 3 && x (-16) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (-13); simpa [Finset.sum_range_succ] using h
  have C_ex_2_m2 : (x (-2) 0 && x (-2) 4).toNat + (x (-3) 1 && x (-3) 5).toNat + (x (-4) 2 && x (-4) 6).toNat + (x (-5) 3 && x (-5) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (-2); simpa [Finset.sum_range_succ] using h
  have C_ex_2_m3 : (x (-3) 0 && x (-3) 4).toNat + (x (-4) 1 && x (-4) 5).toNat + (x (-5) 2 && x (-5) 6).toNat + (x (-6) 3 && x (-6) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (-3); simpa [Finset.sum_range_succ] using h
  have C_ex_2_m4 : (x (-4) 0 && x (-4) 4).toNat + (x (-5) 1 && x (-5) 5).toNat + (x (-6) 2 && x (-6) 6).toNat + (x (-7) 3 && x (-7) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (-4); simpa [Finset.sum_range_succ] using h
  have C_ex_2_m5 : (x (-5) 0 && x (-5) 4).toNat + (x (-6) 1 && x (-6) 5).toNat + (x (-7) 2 && x (-7) 6).toNat + (x (-8) 3 && x (-8) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (-5); simpa [Finset.sum_range_succ] using h
  have C_ex_2_m6 : (x (-6) 0 && x (-6) 4).toNat + (x (-7) 1 && x (-7) 5).toNat + (x (-8) 2 && x (-8) 6).toNat + (x (-9) 3 && x (-9) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (-6); simpa [Finset.sum_range_succ] using h
  have C_ex_2_m7 : (x (-7) 0 && x (-7) 4).toNat + (x (-8) 1 && x (-8) 5).toNat + (x (-9) 2 && x (-9) 6).toNat + (x (-10) 3 && x (-10) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (-7); simpa [Finset.sum_range_succ] using h
  have C_ex_2_m8 : (x (-8) 0 && x (-8) 4).toNat + (x (-9) 1 && x (-9) 5).toNat + (x (-10) 2 && x (-10) 6).toNat + (x (-11) 3 && x (-11) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (-8); simpa [Finset.sum_range_succ] using h
  have C_ex_2_m9 : (x (-9) 0 && x (-9) 4).toNat + (x (-10) 1 && x (-10) 5).toNat + (x (-11) 2 && x (-11) 6).toNat + (x (-12) 3 && x (-12) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (-9); simpa [Finset.sum_range_succ] using h
  have C_ex_2_0 : (x (0) 0 && x (0) 4).toNat + (x (-1) 1 && x (-1) 5).toNat + (x (-2) 2 && x (-2) 6).toNat + (x (-3) 3 && x (-3) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (0); simpa [Finset.sum_range_succ] using h
  have C_ex_2_1 : (x (1) 0 && x (1) 4).toNat + (x (0) 1 && x (0) 5).toNat + (x (-1) 2 && x (-1) 6).toNat + (x (-2) 3 && x (-2) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (1); simpa [Finset.sum_range_succ] using h
  have C_ex_2_2 : (x (2) 0 && x (2) 4).toNat + (x (1) 1 && x (1) 5).toNat + (x (0) 2 && x (0) 6).toNat + (x (-1) 3 && x (-1) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (2); simpa [Finset.sum_range_succ] using h
  have C_tight_m10 : ((!x (-10) 1 || x (-10) 7) && (!x (-10) 3 || x (-10) 7) && (!x (-10) 6 || x (-10) 0) && (!x (-10) 4 || x (-10) 0) && (!x (-10) 2 || x (-10) 6) && (!x (-10) 5 || x (-10) 1)) = true := htree (-10)
  have C_tight_m11 : ((!x (-11) 1 || x (-11) 7) && (!x (-11) 3 || x (-11) 7) && (!x (-11) 6 || x (-11) 0) && (!x (-11) 4 || x (-11) 0) && (!x (-11) 2 || x (-11) 6) && (!x (-11) 5 || x (-11) 1)) = true := htree (-11)
  have C_tight_m12 : ((!x (-12) 1 || x (-12) 7) && (!x (-12) 3 || x (-12) 7) && (!x (-12) 6 || x (-12) 0) && (!x (-12) 4 || x (-12) 0) && (!x (-12) 2 || x (-12) 6) && (!x (-12) 5 || x (-12) 1)) = true := htree (-12)
  have C_tight_m13 : ((!x (-13) 1 || x (-13) 7) && (!x (-13) 3 || x (-13) 7) && (!x (-13) 6 || x (-13) 0) && (!x (-13) 4 || x (-13) 0) && (!x (-13) 2 || x (-13) 6) && (!x (-13) 5 || x (-13) 1)) = true := htree (-13)
  have C_tight_m14 : ((!x (-14) 1 || x (-14) 7) && (!x (-14) 3 || x (-14) 7) && (!x (-14) 6 || x (-14) 0) && (!x (-14) 4 || x (-14) 0) && (!x (-14) 2 || x (-14) 6) && (!x (-14) 5 || x (-14) 1)) = true := htree (-14)
  have C_tight_m15 : ((!x (-15) 1 || x (-15) 7) && (!x (-15) 3 || x (-15) 7) && (!x (-15) 6 || x (-15) 0) && (!x (-15) 4 || x (-15) 0) && (!x (-15) 2 || x (-15) 6) && (!x (-15) 5 || x (-15) 1)) = true := htree (-15)
  have C_tight_m2 : ((!x (-2) 1 || x (-2) 7) && (!x (-2) 3 || x (-2) 7) && (!x (-2) 6 || x (-2) 0) && (!x (-2) 4 || x (-2) 0) && (!x (-2) 2 || x (-2) 6) && (!x (-2) 5 || x (-2) 1)) = true := htree (-2)
  have C_tight_m3 : ((!x (-3) 1 || x (-3) 7) && (!x (-3) 3 || x (-3) 7) && (!x (-3) 6 || x (-3) 0) && (!x (-3) 4 || x (-3) 0) && (!x (-3) 2 || x (-3) 6) && (!x (-3) 5 || x (-3) 1)) = true := htree (-3)
  have C_tight_m4 : ((!x (-4) 1 || x (-4) 7) && (!x (-4) 3 || x (-4) 7) && (!x (-4) 6 || x (-4) 0) && (!x (-4) 4 || x (-4) 0) && (!x (-4) 2 || x (-4) 6) && (!x (-4) 5 || x (-4) 1)) = true := htree (-4)
  have C_tight_m5 : ((!x (-5) 1 || x (-5) 7) && (!x (-5) 3 || x (-5) 7) && (!x (-5) 6 || x (-5) 0) && (!x (-5) 4 || x (-5) 0) && (!x (-5) 2 || x (-5) 6) && (!x (-5) 5 || x (-5) 1)) = true := htree (-5)
  have C_tight_m6 : ((!x (-6) 1 || x (-6) 7) && (!x (-6) 3 || x (-6) 7) && (!x (-6) 6 || x (-6) 0) && (!x (-6) 4 || x (-6) 0) && (!x (-6) 2 || x (-6) 6) && (!x (-6) 5 || x (-6) 1)) = true := htree (-6)
  have C_tight_m7 : ((!x (-7) 1 || x (-7) 7) && (!x (-7) 3 || x (-7) 7) && (!x (-7) 6 || x (-7) 0) && (!x (-7) 4 || x (-7) 0) && (!x (-7) 2 || x (-7) 6) && (!x (-7) 5 || x (-7) 1)) = true := htree (-7)
  have C_tight_m8 : ((!x (-8) 1 || x (-8) 7) && (!x (-8) 3 || x (-8) 7) && (!x (-8) 6 || x (-8) 0) && (!x (-8) 4 || x (-8) 0) && (!x (-8) 2 || x (-8) 6) && (!x (-8) 5 || x (-8) 1)) = true := htree (-8)
  have C_tight_m9 : ((!x (-9) 1 || x (-9) 7) && (!x (-9) 3 || x (-9) 7) && (!x (-9) 6 || x (-9) 0) && (!x (-9) 4 || x (-9) 0) && (!x (-9) 2 || x (-9) 6) && (!x (-9) 5 || x (-9) 1)) = true := htree (-9)
  have C_tight_0 : ((!x (0) 1 || x (0) 7) && (!x (0) 3 || x (0) 7) && (!x (0) 6 || x (0) 0) && (!x (0) 4 || x (0) 0) && (!x (0) 2 || x (0) 6) && (!x (0) 5 || x (0) 1)) = true := htree (0)
  have s1 : x (0) 0 = true := by
    have h := C_tight_0
    rw [h_0_1, h_0_3, h_0_4, h_0_6] at h
    revert h
    generalize x (0) 0 = u_0_0
    generalize x (0) 2 = u_0_2
    generalize x (0) 5 = u_0_5
    generalize x (0) 7 = u_0_7
    revert u_0_0 u_0_2 u_0_5 u_0_7
    decide
  have s2 : x (0) 2 = false := by
    have h := C_tight_0
    rw [s1, h_0_1, h_0_3, h_0_4, h_0_6] at h
    revert h
    generalize x (0) 2 = u_0_2
    generalize x (0) 5 = u_0_5
    generalize x (0) 7 = u_0_7
    revert u_0_2 u_0_5 u_0_7
    decide
  have s3 : x (0) 5 = false := by
    have h := C_tight_0
    rw [s1, h_0_1, s2, h_0_3, h_0_4, h_0_6] at h
    revert h
    generalize x (0) 5 = u_0_5
    generalize x (0) 7 = u_0_7
    revert u_0_5 u_0_7
    decide
  have s4 : x (-17) 0 = true := by
    have h := C_ex_0_m17
    revert h
    generalize x (-17) 0 = u_m17_0
    generalize x (-17) 7 = u_m17_7
    revert u_m17_0 u_m17_7
    decide
  have s5 : x (-17) 7 = true := by
    have h := C_ex_0_m17
    rw [s4] at h
    revert h
    generalize x (-17) 7 = u_m17_7
    revert u_m17_7
    decide
  have s6 : x (-16) 0 = true := by
    have h := C_ex_0_m16
    revert h
    generalize x (-16) 0 = u_m16_0
    generalize x (-16) 7 = u_m16_7
    revert u_m16_0 u_m16_7
    decide
  have s7 : x (-16) 7 = true := by
    have h := C_ex_0_m16
    rw [s6] at h
    revert h
    generalize x (-16) 7 = u_m16_7
    revert u_m16_7
    decide
  have s8 : x (-15) 0 = true := by
    have h := C_ex_0_m15
    revert h
    generalize x (-15) 0 = u_m15_0
    generalize x (-15) 7 = u_m15_7
    revert u_m15_0 u_m15_7
    decide
  have s9 : x (-15) 7 = true := by
    have h := C_ex_0_m15
    rw [s8] at h
    revert h
    generalize x (-15) 7 = u_m15_7
    revert u_m15_7
    decide
  have s10 : x (-14) 0 = true := by
    have h := C_ex_0_m14
    revert h
    generalize x (-14) 0 = u_m14_0
    generalize x (-14) 7 = u_m14_7
    revert u_m14_0 u_m14_7
    decide
  have s11 : x (-14) 7 = true := by
    have h := C_ex_0_m14
    rw [s10] at h
    revert h
    generalize x (-14) 7 = u_m14_7
    revert u_m14_7
    decide
  have s12 : x (-13) 0 = true := by
    have h := C_ex_0_m13
    revert h
    generalize x (-13) 0 = u_m13_0
    generalize x (-13) 7 = u_m13_7
    revert u_m13_0 u_m13_7
    decide
  have s13 : x (-13) 7 = true := by
    have h := C_ex_0_m13
    rw [s12] at h
    revert h
    generalize x (-13) 7 = u_m13_7
    revert u_m13_7
    decide
  have s14 : x (-12) 0 = true := by
    have h := C_ex_0_m12
    revert h
    generalize x (-12) 0 = u_m12_0
    generalize x (-12) 7 = u_m12_7
    revert u_m12_0 u_m12_7
    decide
  have s15 : x (-12) 7 = true := by
    have h := C_ex_0_m12
    rw [s14] at h
    revert h
    generalize x (-12) 7 = u_m12_7
    revert u_m12_7
    decide
  have s16 : x (-11) 0 = true := by
    have h := C_ex_0_m11
    revert h
    generalize x (-11) 0 = u_m11_0
    generalize x (-11) 7 = u_m11_7
    revert u_m11_0 u_m11_7
    decide
  have s17 : x (-11) 7 = true := by
    have h := C_ex_0_m11
    rw [s16] at h
    revert h
    generalize x (-11) 7 = u_m11_7
    revert u_m11_7
    decide
  have s18 : x (-10) 0 = true := by
    have h := C_ex_0_m10
    revert h
    generalize x (-10) 0 = u_m10_0
    generalize x (-10) 7 = u_m10_7
    revert u_m10_0 u_m10_7
    decide
  have s19 : x (-10) 7 = true := by
    have h := C_ex_0_m10
    rw [s18] at h
    revert h
    generalize x (-10) 7 = u_m10_7
    revert u_m10_7
    decide
  have s20 : x (-9) 0 = true := by
    have h := C_ex_0_m9
    revert h
    generalize x (-9) 0 = u_m9_0
    generalize x (-9) 7 = u_m9_7
    revert u_m9_0 u_m9_7
    decide
  have s21 : x (-9) 7 = true := by
    have h := C_ex_0_m9
    rw [s20] at h
    revert h
    generalize x (-9) 7 = u_m9_7
    revert u_m9_7
    decide
  have s22 : x (-8) 0 = true := by
    have h := C_ex_0_m8
    revert h
    generalize x (-8) 0 = u_m8_0
    generalize x (-8) 7 = u_m8_7
    revert u_m8_0 u_m8_7
    decide
  have s23 : x (-8) 7 = true := by
    have h := C_ex_0_m8
    rw [s22] at h
    revert h
    generalize x (-8) 7 = u_m8_7
    revert u_m8_7
    decide
  have s24 : x (-7) 0 = true := by
    have h := C_ex_0_m7
    revert h
    generalize x (-7) 0 = u_m7_0
    generalize x (-7) 7 = u_m7_7
    revert u_m7_0 u_m7_7
    decide
  have s25 : x (-7) 7 = true := by
    have h := C_ex_0_m7
    rw [s24] at h
    revert h
    generalize x (-7) 7 = u_m7_7
    revert u_m7_7
    decide
  have s26 : x (-6) 0 = true := by
    have h := C_ex_0_m6
    revert h
    generalize x (-6) 0 = u_m6_0
    generalize x (-6) 7 = u_m6_7
    revert u_m6_0 u_m6_7
    decide
  have s27 : x (-6) 7 = true := by
    have h := C_ex_0_m6
    rw [s26] at h
    revert h
    generalize x (-6) 7 = u_m6_7
    revert u_m6_7
    decide
  have s28 : x (-5) 0 = true := by
    have h := C_ex_0_m5
    revert h
    generalize x (-5) 0 = u_m5_0
    generalize x (-5) 7 = u_m5_7
    revert u_m5_0 u_m5_7
    decide
  have s29 : x (-5) 7 = true := by
    have h := C_ex_0_m5
    rw [s28] at h
    revert h
    generalize x (-5) 7 = u_m5_7
    revert u_m5_7
    decide
  have s30 : x (-4) 0 = true := by
    have h := C_ex_0_m4
    revert h
    generalize x (-4) 0 = u_m4_0
    generalize x (-4) 7 = u_m4_7
    revert u_m4_0 u_m4_7
    decide
  have s31 : x (-4) 7 = true := by
    have h := C_ex_0_m4
    rw [s30] at h
    revert h
    generalize x (-4) 7 = u_m4_7
    revert u_m4_7
    decide
  have s32 : x (-3) 0 = true := by
    have h := C_ex_0_m3
    revert h
    generalize x (-3) 0 = u_m3_0
    generalize x (-3) 7 = u_m3_7
    revert u_m3_0 u_m3_7
    decide
  have s33 : x (-3) 7 = true := by
    have h := C_ex_0_m3
    rw [s32] at h
    revert h
    generalize x (-3) 7 = u_m3_7
    revert u_m3_7
    decide
  have s34 : x (-2) 0 = true := by
    have h := C_ex_0_m2
    revert h
    generalize x (-2) 0 = u_m2_0
    generalize x (-2) 7 = u_m2_7
    revert u_m2_0 u_m2_7
    decide
  have s35 : x (-2) 7 = true := by
    have h := C_ex_0_m2
    rw [s34] at h
    revert h
    generalize x (-2) 7 = u_m2_7
    revert u_m2_7
    decide
  have s36 : x (-1) 0 = true := by
    have h := C_ex_0_m1
    revert h
    generalize x (-1) 0 = u_m1_0
    generalize x (-1) 7 = u_m1_7
    revert u_m1_0 u_m1_7
    decide
  have s37 : x (-1) 7 = true := by
    have h := C_ex_0_m1
    rw [s36] at h
    revert h
    generalize x (-1) 7 = u_m1_7
    revert u_m1_7
    decide
  have s38 : x (0) 7 = true := by
    have h := C_ex_0_0
    rw [s1] at h
    revert h
    generalize x (0) 7 = u_0_7
    revert u_0_7
    decide
  have s39 : x (1) 0 = true := by
    have h := C_ex_0_1
    revert h
    generalize x (1) 0 = u_1_0
    generalize x (1) 7 = u_1_7
    revert u_1_0 u_1_7
    decide
  have s40 : x (1) 7 = true := by
    have h := C_ex_0_1
    rw [s39] at h
    revert h
    generalize x (1) 7 = u_1_7
    revert u_1_7
    decide
  have s41 : x (2) 0 = true := by
    have h := C_ex_0_2
    revert h
    generalize x (2) 0 = u_2_0
    generalize x (2) 7 = u_2_7
    revert u_2_0 u_2_7
    decide
  have s42 : x (2) 7 = true := by
    have h := C_ex_0_2
    rw [s41] at h
    revert h
    generalize x (2) 7 = u_2_7
    revert u_2_7
    decide
  have s43 : x (-1) 1 = true := by
    have h := C_ex_1_0
    rw [s1, h_0_6, s37] at h
    revert h
    generalize x (-1) 1 = u_m1_1
    revert u_m1_1
    decide
  have s44 : x (1) 6 = true := by
    have h := C_ex_1_1
    rw [s39, h_0_1, s38] at h
    revert h
    generalize x (1) 6 = u_1_6
    revert u_1_6
    decide
  have s45 : x (-1) 5 = false := by
    have h := C_ex_2_0
    rw [s1, h_0_4, s43, s33] at h
    revert h
    generalize x (-1) 5 = u_m1_5
    generalize x (-2) 2 = u_m2_2
    generalize x (-2) 6 = u_m2_6
    generalize x (-3) 3 = u_m3_3
    revert u_m1_5 u_m2_2 u_m2_6 u_m3_3
    decide
  have s46 : x (-3) 3 = false := by
    have h := C_ex_2_0
    rw [s1, h_0_4, s43, s45, s33] at h
    revert h
    generalize x (-2) 2 = u_m2_2
    generalize x (-2) 6 = u_m2_6
    generalize x (-3) 3 = u_m3_3
    revert u_m2_2 u_m2_6 u_m3_3
    decide
  cases c47 : x (-3) 1
  · have s48 : x (-3) 5 = false := by
      have h := C_tight_m3
      rw [s32, c47, s46, s33] at h
      revert h
      generalize x (-3) 2 = u_m3_2
      generalize x (-3) 4 = u_m3_4
      generalize x (-3) 5 = u_m3_5
      generalize x (-3) 6 = u_m3_6
      revert u_m3_2 u_m3_4 u_m3_5 u_m3_6
      decide
    have s49 : x (-2) 6 = true := by
      have h := C_ex_1_m2
      rw [s34, c47, s33] at h
      revert h
      generalize x (-2) 6 = u_m2_6
      revert u_m2_6
      decide
    have s50 : x (-2) 2 = false := by
      have h := C_ex_2_0
      rw [s1, h_0_4, s43, s45, s49, s46, s33] at h
      revert h
      generalize x (-2) 2 = u_m2_2
      revert u_m2_2
      decide
    have s51 : x (-1) 6 = true := by
      have h := C_cov_5_0
      rw [s1, s3, s43, s50, s35] at h
      revert h
      generalize x (-1) 6 = u_m1_6
      revert u_m1_6
      decide
    have s52 : x (-2) 1 = false := by
      have h := C_ex_1_m1
      rw [s36, s51, s35] at h
      revert h
      generalize x (-2) 1 = u_m2_1
      revert u_m2_1
      decide
    have s53 : x (-3) 2 = true := by
      have h := C_cov_5_m1
      rw [s36, s45, s52, s49, s33] at h
      revert h
      generalize x (-3) 2 = u_m3_2
      revert u_m3_2
      decide
    have s54 : x (-3) 6 = true := by
      have h := C_tight_m3
      rw [s32, c47, s53, s46, s48, s33] at h
      revert h
      generalize x (-3) 4 = u_m3_4
      generalize x (-3) 6 = u_m3_6
      revert u_m3_4 u_m3_6
      decide
    have s55 : x (-2) 5 = false := by
      have h := C_tight_m2
      rw [s34, s52, s50, s49, s35] at h
      revert h
      generalize x (-2) 3 = u_m2_3
      generalize x (-2) 4 = u_m2_4
      generalize x (-2) 5 = u_m2_5
      revert u_m2_3 u_m2_4 u_m2_5
      decide
    have s56 : x (-4) 1 = false := by
      have h := C_ex_1_m3
      rw [s32, s54, s31] at h
      revert h
      generalize x (-4) 1 = u_m4_1
      revert u_m4_1
      decide
    have s57 : x (-1) 4 = false := by
      have h := C_ex_2_m1
      rw [s36, s52, s55, s53, s54, s31] at h
      revert h
      generalize x (-1) 4 = u_m1_4
      generalize x (-4) 3 = u_m4_3
      revert u_m1_4 u_m4_3
      decide
    have s58 : x (-4) 3 = false := by
      have h := C_ex_2_m1
      rw [s36, s57, s52, s55, s53, s54, s31] at h
      revert h
      generalize x (-4) 3 = u_m4_3
      revert u_m4_3
      decide
    have s59 : x (-4) 4 = true := by
      have h := C_cov_3_0
      rw [s1, h_0_3, s43, s57, s50, s55, s46, s54, s31] at h
      revert h
      generalize x (-4) 4 = u_m4_4
      revert u_m4_4
      decide
    have s60 : x (-5) 2 = true := by
      have h := C_cov_5_m3
      rw [s32, s48, s56, s29] at h
      revert h
      generalize x (-4) 6 = u_m4_6
      generalize x (-5) 2 = u_m5_2
      revert u_m4_6 u_m5_2
      decide
    have s61 : x (-4) 2 = true := by
      have h := C_cov_5_m2
      rw [s34, s55, c47, s54, s31] at h
      revert h
      generalize x (-4) 2 = u_m4_2
      revert u_m4_2
      decide
    have s62 : x (-5) 6 = true := by
      have h := C_tight_m5
      rw [s28, s60, s29] at h
      revert h
      generalize x (-5) 1 = u_m5_1
      generalize x (-5) 3 = u_m5_3
      generalize x (-5) 4 = u_m5_4
      generalize x (-5) 5 = u_m5_5
      generalize x (-5) 6 = u_m5_6
      revert u_m5_1 u_m5_3 u_m5_4 u_m5_5 u_m5_6
      decide
    have s63 : x (-4) 5 = false := by
      have h := C_tight_m4
      rw [s30, s56, s61, s58, s59, s31] at h
      revert h
      generalize x (-4) 5 = u_m4_5
      generalize x (-4) 6 = u_m4_6
      revert u_m4_5 u_m4_6
      decide
    have s64 : x (-4) 6 = true := by
      have h := C_tight_m4
      rw [s30, s56, s61, s58, s59, s63, s31] at h
      revert h
      generalize x (-4) 6 = u_m4_6
      revert u_m4_6
      decide
    have s65 : x (-6) 1 = false := by
      have h := C_ex_1_m5
      rw [s28, s62, s27] at h
      revert h
      generalize x (-6) 1 = u_m6_1
      revert u_m6_1
      decide
    have s66 : x (-5) 1 = false := by
      have h := C_ex_1_m4
      rw [s30, s64, s29] at h
      revert h
      generalize x (-5) 1 = u_m5_1
      revert u_m5_1
      decide
    have s67 : x (-7) 3 = false := by
      have h := C_ex_2_m4
      rw [s30, s59, s66, s25] at h
      revert h
      generalize x (-5) 5 = u_m5_5
      generalize x (-6) 2 = u_m6_2
      generalize x (-6) 6 = u_m6_6
      generalize x (-7) 3 = u_m7_3
      revert u_m5_5 u_m6_2 u_m6_6 u_m7_3
      decide
    have s68 : x (-3) 4 = false := by
      have h := C_ex_2_m3
      rw [s32, s56, s63, s60, s62, s27] at h
      revert h
      generalize x (-3) 4 = u_m3_4
      generalize x (-6) 3 = u_m6_3
      revert u_m3_4 u_m6_3
      decide
    have s69 : x (-6) 3 = false := by
      have h := C_ex_2_m3
      rw [s32, s68, s56, s63, s60, s62, s27] at h
      revert h
      generalize x (-6) 3 = u_m6_3
      revert u_m6_3
      decide
    have s70 : x (-2) 4 = false := by
      have h := C_ex_2_m2
      rw [s34, c47, s48, s61, s64, s29] at h
      revert h
      generalize x (-2) 4 = u_m2_4
      generalize x (-5) 3 = u_m5_3
      revert u_m2_4 u_m5_3
      decide
    have s71 : x (-5) 3 = false := by
      have h := C_ex_2_m2
      rw [s34, s70, c47, s48, s61, s64, s29] at h
      revert h
      generalize x (-5) 3 = u_m5_3
      revert u_m5_3
      decide
    have s72 : x (1) 2 = true := by
      have h := C_cov_2_1
      rw [s39, h_0_1, h_0_3, s57, s55, s68, s54, s63, s31] at h
      revert h
      generalize x (1) 2 = u_1_2
      generalize x (-1) 2 = u_m1_2
      generalize x (-2) 3 = u_m2_3
      revert u_1_2 u_m1_2 u_m2_3
      decide
    have s73 : x (-6) 2 = true := by
      have h := C_cov_5_m4
      rw [s30, s63, s66, s62, s27] at h
      revert h
      generalize x (-6) 2 = u_m6_2
      revert u_m6_2
      decide
    have s74 : x (-6) 5 = false := by
      have h := C_tight_m6
      rw [s26, s65, s73, s69, s27] at h
      revert h
      generalize x (-6) 4 = u_m6_4
      generalize x (-6) 5 = u_m6_5
      generalize x (-6) 6 = u_m6_6
      revert u_m6_4 u_m6_5 u_m6_6
      decide
    have s75 : x (-6) 6 = true := by
      have h := C_tight_m6
      rw [s26, s65, s73, s69, s74, s27] at h
      revert h
      generalize x (-6) 4 = u_m6_4
      generalize x (-6) 6 = u_m6_6
      revert u_m6_4 u_m6_6
      decide
    have s76 : x (-5) 5 = false := by
      have h := C_tight_m5
      rw [s28, s66, s60, s71, s62, s29] at h
      revert h
      generalize x (-5) 4 = u_m5_4
      generalize x (-5) 5 = u_m5_5
      revert u_m5_4 u_m5_5
      decide
    have s77 : x (-7) 1 = false := by
      have h := C_ex_1_m6
      rw [s26, s75, s25] at h
      revert h
      generalize x (-7) 1 = u_m7_1
      revert u_m7_1
      decide
    have h := C_ex_2_m4
    rw [s30, s59, s66, s76, s73, s75, s67, s25] at h
    revert h
    decide
  · have s78 : x (-2) 6 = false := by
      have h := C_ex_1_m2
      rw [s34, c47, s33] at h
      revert h
      generalize x (-2) 6 = u_m2_6
      revert u_m2_6
      decide
    have s79 : x (-3) 2 = true := by
      have h := C_cov_5_m1
      rw [s36, s45, s78, s33] at h
      revert h
      generalize x (-2) 1 = u_m2_1
      generalize x (-3) 2 = u_m3_2
      revert u_m2_1 u_m3_2
      decide
    have s80 : x (-3) 6 = true := by
      have h := C_tight_m3
      rw [s32, c47, s79, s46, s33] at h
      revert h
      generalize x (-3) 4 = u_m3_4
      generalize x (-3) 5 = u_m3_5
      generalize x (-3) 6 = u_m3_6
      revert u_m3_4 u_m3_5 u_m3_6
      decide
    have s81 : x (-2) 2 = false := by
      have h := C_tight_m2
      rw [s34, s78, s35] at h
      revert h
      generalize x (-2) 1 = u_m2_1
      generalize x (-2) 2 = u_m2_2
      generalize x (-2) 3 = u_m2_3
      generalize x (-2) 4 = u_m2_4
      generalize x (-2) 5 = u_m2_5
      revert u_m2_1 u_m2_2 u_m2_3 u_m2_4 u_m2_5
      decide
    have s82 : x (-4) 1 = false := by
      have h := C_ex_1_m3
      rw [s32, s80, s31] at h
      revert h
      generalize x (-4) 1 = u_m4_1
      revert u_m4_1
      decide
    have s83 : x (-1) 4 = false := by
      have h := C_ex_2_m1
      rw [s36, s79, s80, s31] at h
      revert h
      generalize x (-1) 4 = u_m1_4
      generalize x (-2) 1 = u_m2_1
      generalize x (-2) 5 = u_m2_5
      generalize x (-4) 3 = u_m4_3
      revert u_m1_4 u_m2_1 u_m2_5 u_m4_3
      decide
    have s84 : x (-4) 3 = false := by
      have h := C_ex_2_m1
      rw [s36, s83, s79, s80, s31] at h
      revert h
      generalize x (-2) 1 = u_m2_1
      generalize x (-2) 5 = u_m2_5
      generalize x (-4) 3 = u_m4_3
      revert u_m2_1 u_m2_5 u_m4_3
      decide
    have s85 : x (-4) 4 = true := by
      have h := C_cov_3_0
      rw [s1, h_0_3, s43, s83, s81, s46, s80, s31] at h
      revert h
      generalize x (-2) 5 = u_m2_5
      generalize x (-4) 4 = u_m4_4
      revert u_m2_5 u_m4_4
      decide
    have s86 : x (-1) 6 = true := by
      have h := C_cov_5_0
      rw [s1, s3, s43, s81, s35] at h
      revert h
      generalize x (-1) 6 = u_m1_6
      revert u_m1_6
      decide
    have s87 : x (-4) 5 = false := by
      have h := C_tight_m4
      rw [s30, s82, s84, s85, s31] at h
      revert h
      generalize x (-4) 2 = u_m4_2
      generalize x (-4) 5 = u_m4_5
      generalize x (-4) 6 = u_m4_6
      revert u_m4_2 u_m4_5 u_m4_6
      decide
    have s88 : x (-2) 1 = false := by
      have h := C_ex_1_m1
      rw [s36, s86, s35] at h
      revert h
      generalize x (-2) 1 = u_m2_1
      revert u_m2_1
      decide
    have s89 : x (-7) 3 = false := by
      have h := C_ex_2_m4
      rw [s30, s85, s25] at h
      revert h
      generalize x (-5) 1 = u_m5_1
      generalize x (-5) 5 = u_m5_5
      generalize x (-6) 2 = u_m6_2
      generalize x (-6) 6 = u_m6_6
      generalize x (-7) 3 = u_m7_3
      revert u_m5_1 u_m5_5 u_m6_2 u_m6_6 u_m7_3
      decide
    have s90 : x (-2) 5 = false := by
      have h := C_tight_m2
      rw [s34, s88, s81, s78, s35] at h
      revert h
      generalize x (-2) 3 = u_m2_3
      generalize x (-2) 4 = u_m2_4
      generalize x (-2) 5 = u_m2_5
      revert u_m2_3 u_m2_4 u_m2_5
      decide
    cases c91 : x (-7) 1
    · have s92 : x (-7) 5 = false := by
        have h := C_tight_m7
        rw [s24, c91, s89, s25] at h
        revert h
        generalize x (-7) 2 = u_m7_2
        generalize x (-7) 4 = u_m7_4
        generalize x (-7) 5 = u_m7_5
        generalize x (-7) 6 = u_m7_6
        revert u_m7_2 u_m7_4 u_m7_5 u_m7_6
        decide
      have s93 : x (-6) 6 = true := by
        have h := C_ex_1_m6
        rw [s26, c91, s25] at h
        revert h
        generalize x (-6) 6 = u_m6_6
        revert u_m6_6
        decide
      have s94 : x (-6) 2 = false := by
        have h := C_ex_2_m4
        rw [s30, s85, s93, s89, s25] at h
        revert h
        generalize x (-5) 1 = u_m5_1
        generalize x (-5) 5 = u_m5_5
        generalize x (-6) 2 = u_m6_2
        revert u_m5_1 u_m5_5 u_m6_2
        decide
      have s95 : x (-5) 1 = true := by
        have h := C_cov_5_m4
        rw [s30, s87, s94, s27] at h
        revert h
        generalize x (-5) 1 = u_m5_1
        generalize x (-5) 6 = u_m5_6
        revert u_m5_1 u_m5_6
        decide
      have s96 : x (-5) 6 = true := by
        have h := C_cov_5_m4
        rw [s30, s87, s95, s94, s27] at h
        revert h
        generalize x (-5) 6 = u_m5_6
        revert u_m5_6
        decide
      have s97 : x (-6) 1 = false := by
        have h := C_ex_1_m5
        rw [s28, s96, s27] at h
        revert h
        generalize x (-6) 1 = u_m6_1
        revert u_m6_1
        decide
      have s98 : x (-4) 6 = false := by
        have h := C_ex_1_m4
        rw [s30, s95, s29] at h
        revert h
        generalize x (-4) 6 = u_m4_6
        revert u_m4_6
        decide
      have s99 : x (-5) 5 = false := by
        have h := C_ex_2_m4
        rw [s30, s85, s95, s94, s93, s89, s25] at h
        revert h
        generalize x (-5) 5 = u_m5_5
        revert u_m5_5
        decide
      have s100 : x (-1) 3 = true := by
        have h := C_cov_2_0
        rw [s1, s2, s43, s81, s46, s85, s98, s99, s29] at h
        revert h
        generalize x (-1) 3 = u_m1_3
        generalize x (-2) 4 = u_m2_4
        generalize x (-3) 5 = u_m3_5
        revert u_m1_3 u_m2_4 u_m3_5
        decide
      have s101 : x (-7) 2 = true := by
        have h := C_cov_5_m5
        rw [s28, s99, s97, s93, s25] at h
        revert h
        generalize x (-7) 2 = u_m7_2
        revert u_m7_2
        decide
      have s102 : x (-7) 6 = true := by
        have h := C_tight_m7
        rw [s24, c91, s101, s89, s92, s25] at h
        revert h
        generalize x (-7) 4 = u_m7_4
        generalize x (-7) 6 = u_m7_6
        revert u_m7_4 u_m7_6
        decide
      have s103 : x (-6) 5 = false := by
        have h := C_tight_m6
        rw [s26, s97, s94, s93, s27] at h
        revert h
        generalize x (-6) 3 = u_m6_3
        generalize x (-6) 4 = u_m6_4
        generalize x (-6) 5 = u_m6_5
        revert u_m6_3 u_m6_4 u_m6_5
        decide
      have s104 : x (-4) 2 = false := by
        have h := C_tight_m4
        rw [s30, s82, s84, s85, s87, s98, s31] at h
        revert h
        generalize x (-4) 2 = u_m4_2
        revert u_m4_2
        decide
      have s105 : x (-8) 1 = false := by
        have h := C_ex_1_m7
        rw [s24, s102, s23] at h
        revert h
        generalize x (-8) 1 = u_m8_1
        revert u_m8_1
        decide
      have s106 : x (-5) 4 = false := by
        have h := C_ex_2_m5
        rw [s28, s97, s103, s101, s102, s23] at h
        revert h
        generalize x (-5) 4 = u_m5_4
        generalize x (-8) 3 = u_m8_3
        revert u_m5_4 u_m8_3
        decide
      have s107 : x (-8) 3 = false := by
        have h := C_ex_2_m5
        rw [s28, s106, s97, s103, s101, s102, s23] at h
        revert h
        generalize x (-8) 3 = u_m8_3
        revert u_m8_3
        decide
      have s108 : x (2) 4 = false := by
        have h := C_ex_2_2
        rw [s41, s2, h_0_6, s100, s37] at h
        revert h
        generalize x (2) 4 = u_2_4
        generalize x (1) 1 = u_1_1
        generalize x (1) 5 = u_1_5
        revert u_2_4 u_1_1 u_1_5
        decide
      have s109 : x (-6) 4 = true := by
        have h := C_cov_2_m2
        rw [s34, s81, c47, s46, s104, s85, s99, s93, s92, s25] at h
        revert h
        generalize x (-5) 3 = u_m5_3
        generalize x (-6) 4 = u_m6_4
        revert u_m5_3 u_m6_4
        decide
      have s110 : x (-8) 4 = true := by
        have h := C_cov_3_m4
        rw [s30, s84, s95, s106, s94, s103, s89, s102, s23] at h
        revert h
        generalize x (-8) 4 = u_m8_4
        revert u_m8_4
        decide
      have s111 : x (-9) 2 = true := by
        have h := C_cov_5_m7
        rw [s24, s92, s105, s21] at h
        revert h
        generalize x (-8) 6 = u_m8_6
        generalize x (-9) 2 = u_m9_2
        revert u_m8_6 u_m9_2
        decide
      have s112 : x (-8) 2 = true := by
        have h := C_cov_5_m6
        rw [s26, s103, c91, s102, s23] at h
        revert h
        generalize x (-8) 2 = u_m8_2
        revert u_m8_2
        decide
      have s113 : x (-9) 6 = true := by
        have h := C_tight_m9
        rw [s20, s111, s21] at h
        revert h
        generalize x (-9) 1 = u_m9_1
        generalize x (-9) 3 = u_m9_3
        generalize x (-9) 4 = u_m9_4
        generalize x (-9) 5 = u_m9_5
        generalize x (-9) 6 = u_m9_6
        revert u_m9_1 u_m9_3 u_m9_4 u_m9_5 u_m9_6
        decide
      have s114 : x (-8) 5 = false := by
        have h := C_tight_m8
        rw [s22, s105, s112, s107, s110, s23] at h
        revert h
        generalize x (-8) 5 = u_m8_5
        generalize x (-8) 6 = u_m8_6
        revert u_m8_5 u_m8_6
        decide
      have s115 : x (-8) 6 = true := by
        have h := C_tight_m8
        rw [s22, s105, s112, s107, s110, s114, s23] at h
        revert h
        generalize x (-8) 6 = u_m8_6
        revert u_m8_6
        decide
      have s116 : x (-10) 1 = false := by
        have h := C_ex_1_m9
        rw [s20, s113, s19] at h
        revert h
        generalize x (-10) 1 = u_m10_1
        revert u_m10_1
        decide
      have s117 : x (-9) 1 = false := by
        have h := C_ex_1_m8
        rw [s22, s115, s21] at h
        revert h
        generalize x (-9) 1 = u_m9_1
        revert u_m9_1
        decide
      have s118 : x (-11) 3 = false := by
        have h := C_ex_2_m8
        rw [s22, s110, s117, s17] at h
        revert h
        generalize x (-9) 5 = u_m9_5
        generalize x (-10) 2 = u_m10_2
        generalize x (-10) 6 = u_m10_6
        generalize x (-11) 3 = u_m11_3
        revert u_m9_5 u_m10_2 u_m10_6 u_m11_3
        decide
      have s119 : x (-7) 4 = false := by
        have h := C_ex_2_m7
        rw [s24, s105, s114, s111, s113, s19] at h
        revert h
        generalize x (-7) 4 = u_m7_4
        generalize x (-10) 3 = u_m10_3
        revert u_m7_4 u_m10_3
        decide
      have s120 : x (-10) 3 = false := by
        have h := C_ex_2_m7
        rw [s24, s119, s105, s114, s111, s113, s19] at h
        revert h
        generalize x (-10) 3 = u_m10_3
        revert u_m10_3
        decide
      have h := C_ex_2_m6
      rw [s26, s109, c91, s92, s112, s115, s21] at h
      revert h
      generalize x (-9) 3 = u_m9_3
      revert u_m9_3
      decide
    · have s121 : x (-6) 6 = false := by
        have h := C_ex_1_m6
        rw [s26, c91, s25] at h
        revert h
        generalize x (-6) 6 = u_m6_6
        revert u_m6_6
        decide
      have s122 : x (-6) 2 = false := by
        have h := C_tight_m6
        rw [s26, s121, s27] at h
        revert h
        generalize x (-6) 1 = u_m6_1
        generalize x (-6) 2 = u_m6_2
        generalize x (-6) 3 = u_m6_3
        generalize x (-6) 4 = u_m6_4
        generalize x (-6) 5 = u_m6_5
        revert u_m6_1 u_m6_2 u_m6_3 u_m6_4 u_m6_5
        decide
      have s123 : x (-5) 1 = true := by
        have h := C_cov_5_m4
        rw [s30, s87, s122, s27] at h
        revert h
        generalize x (-5) 1 = u_m5_1
        generalize x (-5) 6 = u_m5_6
        revert u_m5_1 u_m5_6
        decide
      have s124 : x (-5) 6 = true := by
        have h := C_cov_5_m4
        rw [s30, s87, s123, s122, s27] at h
        revert h
        generalize x (-5) 6 = u_m5_6
        revert u_m5_6
        decide
      have s125 : x (-6) 1 = false := by
        have h := C_ex_1_m5
        rw [s28, s124, s27] at h
        revert h
        generalize x (-6) 1 = u_m6_1
        revert u_m6_1
        decide
      have s126 : x (-4) 6 = false := by
        have h := C_ex_1_m4
        rw [s30, s123, s29] at h
        revert h
        generalize x (-4) 6 = u_m4_6
        revert u_m4_6
        decide
      have s127 : x (-5) 5 = false := by
        have h := C_ex_2_m4
        rw [s30, s85, s123, s122, s121, s89, s25] at h
        revert h
        generalize x (-5) 5 = u_m5_5
        revert u_m5_5
        decide
      have s128 : x (-1) 2 = true := by
        have h := C_cov_1_0
        rw [s1, h_0_1, s43, s81, s46, s85, s87, s127, s124, s121, s27] at h
        revert h
        generalize x (-1) 2 = u_m1_2
        generalize x (-2) 3 = u_m2_3
        generalize x (-3) 4 = u_m3_4
        revert u_m1_2 u_m2_3 u_m3_4
        decide
      have s129 : x (-1) 3 = true := by
        have h := C_cov_2_0
        rw [s1, s2, s43, s81, s46, s85, s126, s127, s29] at h
        revert h
        generalize x (-1) 3 = u_m1_3
        generalize x (-2) 4 = u_m2_4
        generalize x (-3) 5 = u_m3_5
        revert u_m1_3 u_m2_4 u_m3_5
        decide
      have s130 : x (-7) 4 = true := by
        have h := C_cov_3_m3
        rw [s32, s46, s82, s85, s127, s121, s25] at h
        revert h
        generalize x (-5) 2 = u_m5_2
        generalize x (-6) 3 = u_m6_3
        generalize x (-7) 4 = u_m7_4
        revert u_m5_2 u_m6_3 u_m7_4
        decide
      have s131 : x (-7) 2 = true := by
        have h := C_cov_5_m5
        rw [s28, s127, s125, s121, s25] at h
        revert h
        generalize x (-7) 2 = u_m7_2
        revert u_m7_2
        decide
      have s132 : x (-7) 6 = true := by
        have h := C_tight_m7
        rw [s24, c91, s131, s89, s130, s25] at h
        revert h
        generalize x (-7) 5 = u_m7_5
        generalize x (-7) 6 = u_m7_6
        revert u_m7_5 u_m7_6
        decide
      have s133 : x (-6) 5 = false := by
        have h := C_tight_m6
        rw [s26, s125, s122, s121, s27] at h
        revert h
        generalize x (-6) 3 = u_m6_3
        generalize x (-6) 4 = u_m6_4
        generalize x (-6) 5 = u_m6_5
        revert u_m6_3 u_m6_4 u_m6_5
        decide
      have s134 : x (-4) 2 = false := by
        have h := C_tight_m4
        rw [s30, s82, s84, s85, s87, s126, s31] at h
        revert h
        generalize x (-4) 2 = u_m4_2
        revert u_m4_2
        decide
      have s135 : x (-8) 1 = false := by
        have h := C_ex_1_m7
        rw [s24, s132, s23] at h
        revert h
        generalize x (-8) 1 = u_m8_1
        revert u_m8_1
        decide
      have s136 : x (-10) 3 = false := by
        have h := C_ex_2_m7
        rw [s24, s130, s135, s19] at h
        revert h
        generalize x (-8) 5 = u_m8_5
        generalize x (-9) 2 = u_m9_2
        generalize x (-9) 6 = u_m9_6
        generalize x (-10) 3 = u_m10_3
        revert u_m8_5 u_m9_2 u_m9_6 u_m10_3
        decide
      have s137 : x (-5) 4 = false := by
        have h := C_ex_2_m5
        rw [s28, s125, s133, s131, s132, s23] at h
        revert h
        generalize x (-5) 4 = u_m5_4
        generalize x (-8) 3 = u_m8_3
        revert u_m5_4 u_m8_3
        decide
      have s138 : x (-8) 3 = false := by
        have h := C_ex_2_m5
        rw [s28, s137, s125, s133, s131, s132, s23] at h
        revert h
        generalize x (-8) 3 = u_m8_3
        revert u_m8_3
        decide
      have s139 : x (1) 4 = false := by
        have h := C_ex_2_1
        rw [s39, h_0_1, s3, s128, s86, s35] at h
        revert h
        generalize x (1) 4 = u_1_4
        generalize x (-2) 3 = u_m2_3
        revert u_1_4 u_m2_3
        decide
      have s140 : x (-2) 3 = false := by
        have h := C_ex_2_1
        rw [s39, s139, h_0_1, s3, s128, s86, s35] at h
        revert h
        generalize x (-2) 3 = u_m2_3
        revert u_m2_3
        decide
      have s141 : x (2) 4 = false := by
        have h := C_ex_2_2
        rw [s41, s2, h_0_6, s129, s37] at h
        revert h
        generalize x (2) 4 = u_2_4
        generalize x (1) 1 = u_1_1
        generalize x (1) 5 = u_1_5
        revert u_2_4 u_1_1 u_1_5
        decide
      have s142 : x (-7) 5 = true := by
        have h := C_cov_2_m2
        rw [s34, s81, c47, s46, s134, s85, s127, s121, s25] at h
        revert h
        generalize x (-5) 3 = u_m5_3
        generalize x (-6) 4 = u_m6_4
        generalize x (-7) 5 = u_m7_5
        revert u_m5_3 u_m6_4 u_m7_5
        decide
      have s143 : x (-8) 4 = true := by
        have h := C_cov_3_m4
        rw [s30, s84, s123, s137, s122, s133, s89, s132, s23] at h
        revert h
        generalize x (-8) 4 = u_m8_4
        revert u_m8_4
        decide
      have s144 : x (-8) 5 = false := by
        have h := C_tight_m8
        rw [s22, s135, s138, s143, s23] at h
        revert h
        generalize x (-8) 2 = u_m8_2
        generalize x (-8) 5 = u_m8_5
        generalize x (-8) 6 = u_m8_6
        revert u_m8_2 u_m8_5 u_m8_6
        decide
      have s145 : x (-11) 3 = false := by
        have h := C_ex_2_m8
        rw [s22, s143, s17] at h
        revert h
        generalize x (-9) 1 = u_m9_1
        generalize x (-9) 5 = u_m9_5
        generalize x (-10) 2 = u_m10_2
        generalize x (-10) 6 = u_m10_6
        generalize x (-11) 3 = u_m11_3
        revert u_m9_1 u_m9_5 u_m10_2 u_m10_6 u_m11_3
        decide
      have s146 : x (-6) 4 = false := by
        have h := C_ex_2_m6
        rw [s26, c91, s142, s21] at h
        revert h
        generalize x (-6) 4 = u_m6_4
        generalize x (-8) 2 = u_m8_2
        generalize x (-8) 6 = u_m8_6
        generalize x (-9) 3 = u_m9_3
        revert u_m6_4 u_m8_2 u_m8_6 u_m9_3
        decide
      have s147 : x (-9) 3 = false := by
        have h := C_ex_2_m6
        rw [s26, s146, c91, s142, s21] at h
        revert h
        generalize x (-8) 2 = u_m8_2
        generalize x (-8) 6 = u_m8_6
        generalize x (-9) 3 = u_m9_3
        revert u_m8_2 u_m8_6 u_m9_3
        decide
      cases c148 : x (-11) 1
      · have s149 : x (-11) 5 = false := by
          have h := C_tight_m11
          rw [s16, c148, s145, s17] at h
          revert h
          generalize x (-11) 2 = u_m11_2
          generalize x (-11) 4 = u_m11_4
          generalize x (-11) 5 = u_m11_5
          generalize x (-11) 6 = u_m11_6
          revert u_m11_2 u_m11_4 u_m11_5 u_m11_6
          decide
        have s150 : x (-10) 6 = true := by
          have h := C_ex_1_m10
          rw [s18, c148, s17] at h
          revert h
          generalize x (-10) 6 = u_m10_6
          revert u_m10_6
          decide
        have s151 : x (-10) 2 = false := by
          have h := C_ex_2_m8
          rw [s22, s143, s150, s145, s17] at h
          revert h
          generalize x (-9) 1 = u_m9_1
          generalize x (-9) 5 = u_m9_5
          generalize x (-10) 2 = u_m10_2
          revert u_m9_1 u_m9_5 u_m10_2
          decide
        have s152 : x (-9) 1 = true := by
          have h := C_cov_5_m8
          rw [s22, s144, s151, s19] at h
          revert h
          generalize x (-9) 1 = u_m9_1
          generalize x (-9) 6 = u_m9_6
          revert u_m9_1 u_m9_6
          decide
        have s153 : x (-9) 6 = true := by
          have h := C_cov_5_m8
          rw [s22, s144, s152, s151, s19] at h
          revert h
          generalize x (-9) 6 = u_m9_6
          revert u_m9_6
          decide
        have s154 : x (-10) 1 = false := by
          have h := C_ex_1_m9
          rw [s20, s153, s19] at h
          revert h
          generalize x (-10) 1 = u_m10_1
          revert u_m10_1
          decide
        have s155 : x (-8) 6 = false := by
          have h := C_ex_1_m8
          rw [s22, s152, s21] at h
          revert h
          generalize x (-8) 6 = u_m8_6
          revert u_m8_6
          decide
        have s156 : x (-9) 5 = false := by
          have h := C_ex_2_m8
          rw [s22, s143, s152, s151, s150, s145, s17] at h
          revert h
          generalize x (-9) 5 = u_m9_5
          revert u_m9_5
          decide
        have s157 : x (-9) 2 = false := by
          have h := C_ex_2_m7
          rw [s24, s130, s135, s144, s153, s136, s19] at h
          revert h
          generalize x (-9) 2 = u_m9_2
          revert u_m9_2
          decide
        have s158 : x (-5) 3 = true := by
          have h := C_cov_2_m4
          rw [s30, s134, s123, s122, s146, s89, s142, s143, s155, s156, s21] at h
          revert h
          generalize x (-5) 3 = u_m5_3
          revert u_m5_3
          decide
        have s159 : x (-11) 4 = true := by
          have h := C_cov_3_m7
          rw [s24, s89, s135, s143, s157, s156, s136, s150, s17] at h
          revert h
          generalize x (-11) 4 = u_m11_4
          revert u_m11_4
          decide
        have s160 : x (-11) 2 = true := by
          have h := C_cov_5_m9
          rw [s20, s156, s154, s150, s17] at h
          revert h
          generalize x (-11) 2 = u_m11_2
          revert u_m11_2
          decide
        have s161 : x (-11) 6 = true := by
          have h := C_tight_m11
          rw [s16, c148, s160, s145, s159, s149, s17] at h
          revert h
          generalize x (-11) 6 = u_m11_6
          revert u_m11_6
          decide
        have s162 : x (-10) 5 = false := by
          have h := C_tight_m10
          rw [s18, s154, s151, s136, s150, s19] at h
          revert h
          generalize x (-10) 4 = u_m10_4
          generalize x (-10) 5 = u_m10_5
          revert u_m10_4 u_m10_5
          decide
        have s163 : x (-8) 2 = false := by
          have h := C_tight_m8
          rw [s22, s135, s138, s143, s144, s155, s23] at h
          revert h
          generalize x (-8) 2 = u_m8_2
          revert u_m8_2
          decide
        have s164 : x (-12) 1 = false := by
          have h := C_ex_1_m11
          rw [s16, s161, s15] at h
          revert h
          generalize x (-12) 1 = u_m12_1
          revert u_m12_1
          decide
        have s165 : x (-14) 3 = false := by
          have h := C_ex_2_m11
          rw [s16, s159, s164, s11] at h
          revert h
          generalize x (-12) 5 = u_m12_5
          generalize x (-13) 2 = u_m13_2
          generalize x (-13) 6 = u_m13_6
          generalize x (-14) 3 = u_m14_3
          revert u_m12_5 u_m13_2 u_m13_6 u_m14_3
          decide
        have s166 : x (-9) 4 = false := by
          have h := C_ex_2_m9
          rw [s20, s154, s162, s160, s161, s15] at h
          revert h
          generalize x (-9) 4 = u_m9_4
          generalize x (-12) 3 = u_m12_3
          revert u_m9_4 u_m12_3
          decide
        have s167 : x (-12) 3 = false := by
          have h := C_ex_2_m9
          rw [s20, s166, s154, s162, s160, s161, s15] at h
          revert h
          generalize x (-12) 3 = u_m12_3
          revert u_m12_3
          decide
        have s168 : x (-2) 4 = false := by
          have h := C_ex_2_m2
          rw [s34, c47, s134, s126, s158, s29] at h
          revert h
          generalize x (-2) 4 = u_m2_4
          generalize x (-3) 5 = u_m3_5
          revert u_m2_4 u_m3_5
          decide
        have s169 : x (-3) 5 = false := by
          have h := C_ex_2_m2
          rw [s34, s168, c47, s134, s126, s158, s29] at h
          revert h
          generalize x (-3) 5 = u_m3_5
          revert u_m3_5
          decide
        have s170 : x (-10) 4 = true := by
          have h := C_cov_2_m6
          rw [s26, s122, c91, s89, s163, s143, s147, s156, s150, s149, s17] at h
          revert h
          generalize x (-10) 4 = u_m10_4
          revert u_m10_4
          decide
        have s171 : x (-13) 4 = true := by
          have h := C_cov_3_m9
          rw [s20, s147, s154, s170, s160, s149, s167, s13] at h
          revert h
          generalize x (-12) 6 = u_m12_6
          generalize x (-13) 4 = u_m13_4
          revert u_m12_6 u_m13_4
          decide
        have s172 : x (-12) 4 = true := by
          have h := C_cov_3_m8
          rw [s22, s138, s152, s166, s151, s162, s145, s161, s15] at h
          revert h
          generalize x (-12) 4 = u_m12_4
          revert u_m12_4
          decide
        have s173 : x (-13) 2 = true := by
          have h := C_cov_5_m11
          rw [s16, s149, s164, s13] at h
          revert h
          generalize x (-12) 6 = u_m12_6
          generalize x (-13) 2 = u_m13_2
          revert u_m12_6 u_m13_2
          decide
        have s174 : x (-12) 2 = true := by
          have h := C_cov_5_m10
          rw [s18, s162, c148, s161, s15] at h
          revert h
          generalize x (-12) 2 = u_m12_2
          revert u_m12_2
          decide
        have s175 : x (-5) 2 = true := by
          have h := C_cov_5_m3
          rw [s32, s169, s82, s126, s29] at h
          revert h
          generalize x (-5) 2 = u_m5_2
          revert u_m5_2
          decide
        have s176 : x (-13) 6 = true := by
          have h := C_tight_m13
          rw [s12, s173, s171, s13] at h
          revert h
          generalize x (-13) 1 = u_m13_1
          generalize x (-13) 3 = u_m13_3
          generalize x (-13) 5 = u_m13_5
          generalize x (-13) 6 = u_m13_6
          revert u_m13_1 u_m13_3 u_m13_5 u_m13_6
          decide
        have s177 : x (-12) 5 = false := by
          have h := C_tight_m12
          rw [s14, s164, s174, s167, s172, s15] at h
          revert h
          generalize x (-12) 5 = u_m12_5
          generalize x (-12) 6 = u_m12_6
          revert u_m12_5 u_m12_6
          decide
        have s178 : x (-12) 6 = true := by
          have h := C_tight_m12
          rw [s14, s164, s174, s167, s172, s177, s15] at h
          revert h
          generalize x (-12) 6 = u_m12_6
          revert u_m12_6
          decide
        have s179 : x (-14) 1 = false := by
          have h := C_ex_1_m13
          rw [s12, s176, s11] at h
          revert h
          generalize x (-14) 1 = u_m14_1
          revert u_m14_1
          decide
        have s180 : x (-13) 1 = false := by
          have h := C_ex_1_m12
          rw [s14, s178, s13] at h
          revert h
          generalize x (-13) 1 = u_m13_1
          revert u_m13_1
          decide
        have s181 : x (-16) 3 = false := by
          have h := C_ex_2_m13
          rw [s12, s171, s179, s7] at h
          revert h
          generalize x (-14) 5 = u_m14_5
          generalize x (-15) 2 = u_m15_2
          generalize x (-15) 6 = u_m15_6
          generalize x (-16) 3 = u_m16_3
          revert u_m14_5 u_m15_2 u_m15_6 u_m16_3
          decide
        have s182 : x (-15) 3 = false := by
          have h := C_ex_2_m12
          rw [s14, s172, s180, s9] at h
          revert h
          generalize x (-13) 5 = u_m13_5
          generalize x (-14) 2 = u_m14_2
          generalize x (-14) 6 = u_m14_6
          generalize x (-15) 3 = u_m15_3
          revert u_m13_5 u_m14_2 u_m14_6 u_m15_3
          decide
        have h := C_ex_2_m11
        rw [s16, s159, s164, s177, s173, s176, s165, s11] at h
        revert h
        decide
      · have s183 : x (-10) 6 = false := by
          have h := C_ex_1_m10
          rw [s18, c148, s17] at h
          revert h
          generalize x (-10) 6 = u_m10_6
          revert u_m10_6
          decide
        have s184 : x (-10) 2 = false := by
          have h := C_tight_m10
          rw [s18, s136, s183, s19] at h
          revert h
          generalize x (-10) 1 = u_m10_1
          generalize x (-10) 2 = u_m10_2
          generalize x (-10) 4 = u_m10_4
          generalize x (-10) 5 = u_m10_5
          revert u_m10_1 u_m10_2 u_m10_4 u_m10_5
          decide
        have s185 : x (-9) 1 = true := by
          have h := C_cov_5_m8
          rw [s22, s144, s184, s19] at h
          revert h
          generalize x (-9) 1 = u_m9_1
          generalize x (-9) 6 = u_m9_6
          revert u_m9_1 u_m9_6
          decide
        have s186 : x (-9) 6 = true := by
          have h := C_cov_5_m8
          rw [s22, s144, s185, s184, s19] at h
          revert h
          generalize x (-9) 6 = u_m9_6
          revert u_m9_6
          decide
        have s187 : x (-10) 1 = false := by
          have h := C_ex_1_m9
          rw [s20, s186, s19] at h
          revert h
          generalize x (-10) 1 = u_m10_1
          revert u_m10_1
          decide
        have s188 : x (-8) 6 = false := by
          have h := C_ex_1_m8
          rw [s22, s185, s21] at h
          revert h
          generalize x (-8) 6 = u_m8_6
          revert u_m8_6
          decide
        have s189 : x (-9) 5 = false := by
          have h := C_ex_2_m8
          rw [s22, s143, s185, s184, s183, s145, s17] at h
          revert h
          generalize x (-9) 5 = u_m9_5
          revert u_m9_5
          decide
        have s190 : x (-9) 2 = false := by
          have h := C_ex_2_m7
          rw [s24, s130, s135, s144, s186, s136, s19] at h
          revert h
          generalize x (-9) 2 = u_m9_2
          revert u_m9_2
          decide
        have s191 : x (-5) 2 = true := by
          have h := C_cov_1_m4
          rw [s30, s82, s123, s122, s89, s130, s143, s144, s189, s186, s183, s19] at h
          revert h
          generalize x (-5) 2 = u_m5_2
          generalize x (-6) 3 = u_m6_3
          revert u_m5_2 u_m6_3
          decide
        have s192 : x (-5) 3 = true := by
          have h := C_cov_2_m4
          rw [s30, s134, s123, s122, s146, s89, s142, s143, s188, s189, s21] at h
          revert h
          generalize x (-5) 3 = u_m5_3
          revert u_m5_3
          decide
        have s193 : x (-11) 4 = true := by
          have h := C_cov_3_m7
          rw [s24, s89, s135, s143, s190, s189, s136, s183, s17] at h
          revert h
          generalize x (-11) 4 = u_m11_4
          revert u_m11_4
          decide
        have s194 : x (-11) 2 = true := by
          have h := C_cov_5_m9
          rw [s20, s189, s187, s183, s17] at h
          revert h
          generalize x (-11) 2 = u_m11_2
          revert u_m11_2
          decide
        have s195 : x (-11) 6 = true := by
          have h := C_tight_m11
          rw [s16, c148, s194, s145, s193, s17] at h
          revert h
          generalize x (-11) 5 = u_m11_5
          generalize x (-11) 6 = u_m11_6
          revert u_m11_5 u_m11_6
          decide
        have s196 : x (-10) 5 = false := by
          have h := C_tight_m10
          rw [s18, s187, s184, s136, s183, s19] at h
          revert h
          generalize x (-10) 4 = u_m10_4
          generalize x (-10) 5 = u_m10_5
          revert u_m10_4 u_m10_5
          decide
        have s197 : x (-8) 2 = false := by
          have h := C_tight_m8
          rw [s22, s135, s138, s143, s144, s188, s23] at h
          revert h
          generalize x (-8) 2 = u_m8_2
          revert u_m8_2
          decide
        have s198 : x (-12) 1 = false := by
          have h := C_ex_1_m11
          rw [s16, s195, s15] at h
          revert h
          generalize x (-12) 1 = u_m12_1
          revert u_m12_1
          decide
        have s199 : x (-14) 3 = false := by
          have h := C_ex_2_m11
          rw [s16, s193, s198, s11] at h
          revert h
          generalize x (-12) 5 = u_m12_5
          generalize x (-13) 2 = u_m13_2
          generalize x (-13) 6 = u_m13_6
          generalize x (-14) 3 = u_m14_3
          revert u_m12_5 u_m13_2 u_m13_6 u_m14_3
          decide
        have s200 : x (-9) 4 = false := by
          have h := C_ex_2_m9
          rw [s20, s187, s196, s194, s195, s15] at h
          revert h
          generalize x (-9) 4 = u_m9_4
          generalize x (-12) 3 = u_m12_3
          revert u_m9_4 u_m12_3
          decide
        have s201 : x (-12) 3 = false := by
          have h := C_ex_2_m9
          rw [s20, s200, s187, s196, s194, s195, s15] at h
          revert h
          generalize x (-12) 3 = u_m12_3
          revert u_m12_3
          decide
        have s202 : x (-3) 4 = false := by
          have h := C_ex_2_m3
          rw [s32, s82, s87, s191, s124, s27] at h
          revert h
          generalize x (-3) 4 = u_m3_4
          generalize x (-6) 3 = u_m6_3
          revert u_m3_4 u_m6_3
          decide
        have s203 : x (-6) 3 = false := by
          have h := C_ex_2_m3
          rw [s32, s202, s82, s87, s191, s124, s27] at h
          revert h
          generalize x (-6) 3 = u_m6_3
          revert u_m6_3
          decide
        have s204 : x (-2) 4 = false := by
          have h := C_ex_2_m2
          rw [s34, c47, s134, s126, s192, s29] at h
          revert h
          generalize x (-2) 4 = u_m2_4
          generalize x (-3) 5 = u_m3_5
          revert u_m2_4 u_m3_5
          decide
        have s205 : x (-3) 5 = false := by
          have h := C_ex_2_m2
          rw [s34, s204, c47, s134, s126, s192, s29] at h
          revert h
          generalize x (-3) 5 = u_m3_5
          revert u_m3_5
          decide
        have s206 : x (-11) 5 = true := by
          have h := C_cov_2_m6
          rw [s26, s122, c91, s89, s197, s143, s147, s189, s183, s17] at h
          revert h
          generalize x (-10) 4 = u_m10_4
          generalize x (-11) 5 = u_m11_5
          revert u_m10_4 u_m11_5
          decide
        have s207 : x (1) 2 = true := by
          have h := C_cov_2_1
          rw [s39, h_0_1, h_0_3, s128, s83, s140, s90, s202, s80, s87, s31] at h
          revert h
          generalize x (1) 2 = u_1_2
          revert u_1_2
          decide
        have s208 : x (-12) 4 = true := by
          have h := C_cov_3_m8
          rw [s22, s138, s185, s200, s184, s196, s145, s195, s15] at h
          revert h
          generalize x (-12) 4 = u_m12_4
          revert u_m12_4
          decide
        have s209 : x (1) 3 = true := by
          have h := C_cov_3_1
          rw [s39, h_0_1, h_0_4, s128, s45, s140, s78, s202, s33] at h
          revert h
          generalize x (1) 3 = u_1_3
          revert u_1_3
          decide
        have s210 : x (-12) 5 = false := by
          have h := C_tight_m12
          rw [s14, s198, s201, s208, s15] at h
          revert h
          generalize x (-12) 2 = u_m12_2
          generalize x (-12) 5 = u_m12_5
          generalize x (-12) 6 = u_m12_6
          revert u_m12_2 u_m12_5 u_m12_6
          decide
        have s211 : x (-15) 3 = false := by
          have h := C_ex_2_m12
          rw [s14, s208, s9] at h
          revert h
          generalize x (-13) 1 = u_m13_1
          generalize x (-13) 5 = u_m13_5
          generalize x (-14) 2 = u_m14_2
          generalize x (-14) 6 = u_m14_6
          generalize x (-15) 3 = u_m15_3
          revert u_m13_1 u_m13_5 u_m14_2 u_m14_6 u_m15_3
          decide
        have s212 : x (-10) 4 = false := by
          have h := C_ex_2_m10
          rw [s18, c148, s206, s13] at h
          revert h
          generalize x (-10) 4 = u_m10_4
          generalize x (-12) 2 = u_m12_2
          generalize x (-12) 6 = u_m12_6
          generalize x (-13) 3 = u_m13_3
          revert u_m10_4 u_m12_2 u_m12_6 u_m13_3
          decide
        have s213 : x (-13) 3 = false := by
          have h := C_ex_2_m10
          rw [s18, s212, c148, s206, s13] at h
          revert h
          generalize x (-12) 2 = u_m12_2
          generalize x (-12) 6 = u_m12_6
          generalize x (-13) 3 = u_m13_3
          revert u_m12_2 u_m12_6 u_m13_3
          decide
        cases c214 : x (-15) 1
        · have s215 : x (-15) 5 = false := by
            have h := C_tight_m15
            rw [s8, c214, s211, s9] at h
            revert h
            generalize x (-15) 2 = u_m15_2
            generalize x (-15) 4 = u_m15_4
            generalize x (-15) 5 = u_m15_5
            generalize x (-15) 6 = u_m15_6
            revert u_m15_2 u_m15_4 u_m15_5 u_m15_6
            decide
          have s216 : x (-14) 6 = true := by
            have h := C_ex_1_m14
            rw [s10, c214, s9] at h
            revert h
            generalize x (-14) 6 = u_m14_6
            revert u_m14_6
            decide
          have s217 : x (-14) 2 = false := by
            have h := C_ex_2_m12
            rw [s14, s208, s216, s211, s9] at h
            revert h
            generalize x (-13) 1 = u_m13_1
            generalize x (-13) 5 = u_m13_5
            generalize x (-14) 2 = u_m14_2
            revert u_m13_1 u_m13_5 u_m14_2
            decide
          have s218 : x (-13) 1 = true := by
            have h := C_cov_5_m12
            rw [s14, s210, s217, s11] at h
            revert h
            generalize x (-13) 1 = u_m13_1
            generalize x (-13) 6 = u_m13_6
            revert u_m13_1 u_m13_6
            decide
          have s219 : x (-13) 6 = true := by
            have h := C_cov_5_m12
            rw [s14, s210, s218, s217, s11] at h
            revert h
            generalize x (-13) 6 = u_m13_6
            revert u_m13_6
            decide
          have s220 : x (-14) 1 = false := by
            have h := C_ex_1_m13
            rw [s12, s219, s11] at h
            revert h
            generalize x (-14) 1 = u_m14_1
            revert u_m14_1
            decide
          have s221 : x (-12) 6 = false := by
            have h := C_ex_1_m12
            rw [s14, s218, s13] at h
            revert h
            generalize x (-12) 6 = u_m12_6
            revert u_m12_6
            decide
          have s222 : x (-13) 5 = false := by
            have h := C_ex_2_m12
            rw [s14, s208, s218, s217, s216, s211, s9] at h
            revert h
            generalize x (-13) 5 = u_m13_5
            revert u_m13_5
            decide
          have s223 : x (-13) 2 = false := by
            have h := C_ex_2_m11
            rw [s16, s193, s198, s210, s219, s199, s11] at h
            revert h
            generalize x (-13) 2 = u_m13_2
            revert u_m13_2
            decide
          have h := C_cov_2_m8
          rw [s22, s197, s185, s147, s184, s212, s145, s206, s208, s221, s222, s13] at h
          revert h
          decide
        · have s224 : x (-14) 6 = false := by
            have h := C_ex_1_m14
            rw [s10, c214, s9] at h
            revert h
            generalize x (-14) 6 = u_m14_6
            revert u_m14_6
            decide
          have s225 : x (-13) 5 = true := by
            have h := C_cov_1_m8
            rw [s22, s135, s185, s190, s184, s136, s145, s193, s208, s210, s224, s11] at h
            revert h
            generalize x (-13) 5 = u_m13_5
            generalize x (-13) 6 = u_m13_6
            revert u_m13_5 u_m13_6
            decide
          have s226 : x (-13) 6 = true := by
            have h := C_cov_1_m8
            rw [s22, s135, s185, s190, s184, s136, s145, s193, s208, s210, s225, s224, s11] at h
            revert h
            generalize x (-13) 6 = u_m13_6
            revert u_m13_6
            decide
          have s227 : x (-14) 2 = false := by
            have h := C_tight_m14
            rw [s10, s199, s224, s11] at h
            revert h
            generalize x (-14) 1 = u_m14_1
            generalize x (-14) 2 = u_m14_2
            generalize x (-14) 4 = u_m14_4
            generalize x (-14) 5 = u_m14_5
            revert u_m14_1 u_m14_2 u_m14_4 u_m14_5
            decide
          have s228 : x (-13) 1 = true := by
            have h := C_tight_m13
            rw [s12, s213, s225, s226, s13] at h
            revert h
            generalize x (-13) 1 = u_m13_1
            generalize x (-13) 2 = u_m13_2
            generalize x (-13) 4 = u_m13_4
            revert u_m13_1 u_m13_2 u_m13_4
            decide
          have s229 : x (-14) 1 = false := by
            have h := C_ex_1_m13
            rw [s12, s226, s11] at h
            revert h
            generalize x (-14) 1 = u_m14_1
            revert u_m14_1
            decide
          have s230 : x (-12) 6 = false := by
            have h := C_ex_1_m12
            rw [s14, s228, s13] at h
            revert h
            generalize x (-12) 6 = u_m12_6
            revert u_m12_6
            decide
          have h := C_ex_2_m12
          rw [s14, s208, s228, s225, s227, s224, s211, s9] at h
          revert h
          decide
