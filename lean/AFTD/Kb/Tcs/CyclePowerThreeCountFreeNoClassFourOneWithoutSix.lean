import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight

/-!
# cycle_power_three_count_free_no_class_four_one_without_six

Topic: combinatorics   Node: c0a3be6884bc

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-11); no claim about the open problem itself.

Let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent 3, D = 8 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < 3 and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+8-2^i); covered: for 1 <= d < 8 and every v some a < 8-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Then the class rooted at 0 is not one that contains the offsets 4 and 1 and does not contain the offset 6; stated as: these hypotheses on x 0 give a contradiction (False).
-/

theorem cycle_power_three_count_free_no_class_four_one_without_six (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight 3 (x p) =
      (Finset.range (2^3)).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < 3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^3-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^3 → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^3-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (h_0_4 : x (0) 4 = true) (h_0_1 : x (0) 1 = true) (h_0_6 : x (0) 6 = false) : False := by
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
  have C_cov_2_m2 : ((x (-2) 0 && x (-2) 2) || (x (-3) 1 && x (-3) 3) || (x (-4) 2 && x (-4) 4) || (x (-5) 3 && x (-5) 5) || (x (-6) 4 && x (-6) 6) || (x (-7) 5 && x (-7) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 2 (by norm_num) (by norm_num) (-2)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_2_0 : ((x (0) 0 && x (0) 2) || (x (-1) 1 && x (-1) 3) || (x (-2) 2 && x (-2) 4) || (x (-3) 3 && x (-3) 5) || (x (-4) 4 && x (-4) 6) || (x (-5) 5 && x (-5) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 2 (by norm_num) (by norm_num) (0)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_2_1 : ((x (1) 0 && x (1) 2) || (x (0) 1 && x (0) 3) || (x (-1) 2 && x (-1) 4) || (x (-2) 3 && x (-2) 5) || (x (-3) 4 && x (-3) 6) || (x (-4) 5 && x (-4) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 2 (by norm_num) (by norm_num) (1)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_2_3 : ((x (3) 0 && x (3) 2) || (x (2) 1 && x (2) 3) || (x (1) 2 && x (1) 4) || (x (0) 3 && x (0) 5) || (x (-1) 4 && x (-1) 6) || (x (-2) 5 && x (-2) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 2 (by norm_num) (by norm_num) (3)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_2_4 : ((x (4) 0 && x (4) 2) || (x (3) 1 && x (3) 3) || (x (2) 2 && x (2) 4) || (x (1) 3 && x (1) 5) || (x (0) 4 && x (0) 6) || (x (-1) 5 && x (-1) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 2 (by norm_num) (by norm_num) (4)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_3_m3 : ((x (-3) 0 && x (-3) 3) || (x (-4) 1 && x (-4) 4) || (x (-5) 2 && x (-5) 5) || (x (-6) 3 && x (-6) 6) || (x (-7) 4 && x (-7) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 3 (by norm_num) (by norm_num) (-3)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_3_m4 : ((x (-4) 0 && x (-4) 3) || (x (-5) 1 && x (-5) 4) || (x (-6) 2 && x (-6) 5) || (x (-7) 3 && x (-7) 6) || (x (-8) 4 && x (-8) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 3 (by norm_num) (by norm_num) (-4)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_3_m5 : ((x (-5) 0 && x (-5) 3) || (x (-6) 1 && x (-6) 4) || (x (-7) 2 && x (-7) 5) || (x (-8) 3 && x (-8) 6) || (x (-9) 4 && x (-9) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 3 (by norm_num) (by norm_num) (-5)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_3_0 : ((x (0) 0 && x (0) 3) || (x (-1) 1 && x (-1) 4) || (x (-2) 2 && x (-2) 5) || (x (-3) 3 && x (-3) 6) || (x (-4) 4 && x (-4) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 3 (by norm_num) (by norm_num) (0)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_3_3 : ((x (3) 0 && x (3) 3) || (x (2) 1 && x (2) 4) || (x (1) 2 && x (1) 5) || (x (0) 3 && x (0) 6) || (x (-1) 4 && x (-1) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 3 (by norm_num) (by norm_num) (3)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_m1 : ((x (-1) 0 && x (-1) 5) || (x (-2) 1 && x (-2) 6) || (x (-3) 2 && x (-3) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (-1)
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
  have C_cov_5_1 : ((x (1) 0 && x (1) 5) || (x (0) 1 && x (0) 6) || (x (-1) 2 && x (-1) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (1)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_2 : ((x (2) 0 && x (2) 5) || (x (1) 1 && x (1) 6) || (x (0) 2 && x (0) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (2)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_3 : ((x (3) 0 && x (3) 5) || (x (2) 1 && x (2) 6) || (x (1) 2 && x (1) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (3)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_5 : ((x (5) 0 && x (5) 5) || (x (4) 1 && x (4) 6) || (x (3) 2 && x (3) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (5)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_ex_0_m1 : (x (-1) 0 && x (-1) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-1); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m10 : (x (-10) 0 && x (-10) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-10); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m2 : (x (-2) 0 && x (-2) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-2); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m3 : (x (-3) 0 && x (-3) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-3); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m4 : (x (-4) 0 && x (-4) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-4); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m5 : (x (-5) 0 && x (-5) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-5); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m6 : (x (-6) 0 && x (-6) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-6); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m7 : (x (-7) 0 && x (-7) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-7); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m8 : (x (-8) 0 && x (-8) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-8); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m9 : (x (-9) 0 && x (-9) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-9); simpa [Finset.sum_range_succ] using h
  have C_ex_0_1 : (x (1) 0 && x (1) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (1); simpa [Finset.sum_range_succ] using h
  have C_ex_0_2 : (x (2) 0 && x (2) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (2); simpa [Finset.sum_range_succ] using h
  have C_ex_0_3 : (x (3) 0 && x (3) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (3); simpa [Finset.sum_range_succ] using h
  have C_ex_0_4 : (x (4) 0 && x (4) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (4); simpa [Finset.sum_range_succ] using h
  have C_ex_0_5 : (x (5) 0 && x (5) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (5); simpa [Finset.sum_range_succ] using h
  have C_ex_0_6 : (x (6) 0 && x (6) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (6); simpa [Finset.sum_range_succ] using h
  have C_ex_0_7 : (x (7) 0 && x (7) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (7); simpa [Finset.sum_range_succ] using h
  have C_ex_0_8 : (x (8) 0 && x (8) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (8); simpa [Finset.sum_range_succ] using h
  have C_ex_1_m1 : (x (-1) 0 && x (-1) 6).toNat + (x (-2) 1 && x (-2) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (-1); simpa [Finset.sum_range_succ] using h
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
  have C_ex_1_2 : (x (2) 0 && x (2) 6).toNat + (x (1) 1 && x (1) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (2); simpa [Finset.sum_range_succ] using h
  have C_ex_1_3 : (x (3) 0 && x (3) 6).toNat + (x (2) 1 && x (2) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (3); simpa [Finset.sum_range_succ] using h
  have C_ex_1_4 : (x (4) 0 && x (4) 6).toNat + (x (3) 1 && x (3) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (4); simpa [Finset.sum_range_succ] using h
  have C_ex_1_6 : (x (6) 0 && x (6) 6).toNat + (x (5) 1 && x (5) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (6); simpa [Finset.sum_range_succ] using h
  have C_ex_2_m1 : (x (-1) 0 && x (-1) 4).toNat + (x (-2) 1 && x (-2) 5).toNat + (x (-3) 2 && x (-3) 6).toNat + (x (-4) 3 && x (-4) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (-1); simpa [Finset.sum_range_succ] using h
  have C_ex_2_m2 : (x (-2) 0 && x (-2) 4).toNat + (x (-3) 1 && x (-3) 5).toNat + (x (-4) 2 && x (-4) 6).toNat + (x (-5) 3 && x (-5) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (-2); simpa [Finset.sum_range_succ] using h
  have C_ex_2_m3 : (x (-3) 0 && x (-3) 4).toNat + (x (-4) 1 && x (-4) 5).toNat + (x (-5) 2 && x (-5) 6).toNat + (x (-6) 3 && x (-6) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (-3); simpa [Finset.sum_range_succ] using h
  have C_ex_2_m4 : (x (-4) 0 && x (-4) 4).toNat + (x (-5) 1 && x (-5) 5).toNat + (x (-6) 2 && x (-6) 6).toNat + (x (-7) 3 && x (-7) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (-4); simpa [Finset.sum_range_succ] using h
  have C_ex_2_m5 : (x (-5) 0 && x (-5) 4).toNat + (x (-6) 1 && x (-6) 5).toNat + (x (-7) 2 && x (-7) 6).toNat + (x (-8) 3 && x (-8) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (-5); simpa [Finset.sum_range_succ] using h
  have C_ex_2_m6 : (x (-6) 0 && x (-6) 4).toNat + (x (-7) 1 && x (-7) 5).toNat + (x (-8) 2 && x (-8) 6).toNat + (x (-9) 3 && x (-9) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (-6); simpa [Finset.sum_range_succ] using h
  have C_ex_2_m7 : (x (-7) 0 && x (-7) 4).toNat + (x (-8) 1 && x (-8) 5).toNat + (x (-9) 2 && x (-9) 6).toNat + (x (-10) 3 && x (-10) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (-7); simpa [Finset.sum_range_succ] using h
  have C_ex_2_0 : (x (0) 0 && x (0) 4).toNat + (x (-1) 1 && x (-1) 5).toNat + (x (-2) 2 && x (-2) 6).toNat + (x (-3) 3 && x (-3) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (0); simpa [Finset.sum_range_succ] using h
  have C_ex_2_1 : (x (1) 0 && x (1) 4).toNat + (x (0) 1 && x (0) 5).toNat + (x (-1) 2 && x (-1) 6).toNat + (x (-2) 3 && x (-2) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (1); simpa [Finset.sum_range_succ] using h
  have C_ex_2_2 : (x (2) 0 && x (2) 4).toNat + (x (1) 1 && x (1) 5).toNat + (x (0) 2 && x (0) 6).toNat + (x (-1) 3 && x (-1) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (2); simpa [Finset.sum_range_succ] using h
  have C_ex_2_3 : (x (3) 0 && x (3) 4).toNat + (x (2) 1 && x (2) 5).toNat + (x (1) 2 && x (1) 6).toNat + (x (0) 3 && x (0) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (3); simpa [Finset.sum_range_succ] using h
  have C_ex_2_4 : (x (4) 0 && x (4) 4).toNat + (x (3) 1 && x (3) 5).toNat + (x (2) 2 && x (2) 6).toNat + (x (1) 3 && x (1) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (4); simpa [Finset.sum_range_succ] using h
  have C_ex_2_5 : (x (5) 0 && x (5) 4).toNat + (x (4) 1 && x (4) 5).toNat + (x (3) 2 && x (3) 6).toNat + (x (2) 3 && x (2) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (5); simpa [Finset.sum_range_succ] using h
  have C_ex_2_6 : (x (6) 0 && x (6) 4).toNat + (x (5) 1 && x (5) 5).toNat + (x (4) 2 && x (4) 6).toNat + (x (3) 3 && x (3) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (6); simpa [Finset.sum_range_succ] using h
  have C_tight_m1 : ((!x (-1) 1 || x (-1) 7) && (!x (-1) 3 || x (-1) 7) && (!x (-1) 6 || x (-1) 0) && (!x (-1) 4 || x (-1) 0) && (!x (-1) 2 || x (-1) 6) && (!x (-1) 5 || x (-1) 1)) = true := htree (-1)
  have C_tight_m2 : ((!x (-2) 1 || x (-2) 7) && (!x (-2) 3 || x (-2) 7) && (!x (-2) 6 || x (-2) 0) && (!x (-2) 4 || x (-2) 0) && (!x (-2) 2 || x (-2) 6) && (!x (-2) 5 || x (-2) 1)) = true := htree (-2)
  have C_tight_m3 : ((!x (-3) 1 || x (-3) 7) && (!x (-3) 3 || x (-3) 7) && (!x (-3) 6 || x (-3) 0) && (!x (-3) 4 || x (-3) 0) && (!x (-3) 2 || x (-3) 6) && (!x (-3) 5 || x (-3) 1)) = true := htree (-3)
  have C_tight_m4 : ((!x (-4) 1 || x (-4) 7) && (!x (-4) 3 || x (-4) 7) && (!x (-4) 6 || x (-4) 0) && (!x (-4) 4 || x (-4) 0) && (!x (-4) 2 || x (-4) 6) && (!x (-4) 5 || x (-4) 1)) = true := htree (-4)
  have C_tight_m6 : ((!x (-6) 1 || x (-6) 7) && (!x (-6) 3 || x (-6) 7) && (!x (-6) 6 || x (-6) 0) && (!x (-6) 4 || x (-6) 0) && (!x (-6) 2 || x (-6) 6) && (!x (-6) 5 || x (-6) 1)) = true := htree (-6)
  have C_tight_m7 : ((!x (-7) 1 || x (-7) 7) && (!x (-7) 3 || x (-7) 7) && (!x (-7) 6 || x (-7) 0) && (!x (-7) 4 || x (-7) 0) && (!x (-7) 2 || x (-7) 6) && (!x (-7) 5 || x (-7) 1)) = true := htree (-7)
  have C_tight_m8 : ((!x (-8) 1 || x (-8) 7) && (!x (-8) 3 || x (-8) 7) && (!x (-8) 6 || x (-8) 0) && (!x (-8) 4 || x (-8) 0) && (!x (-8) 2 || x (-8) 6) && (!x (-8) 5 || x (-8) 1)) = true := htree (-8)
  have C_tight_m9 : ((!x (-9) 1 || x (-9) 7) && (!x (-9) 3 || x (-9) 7) && (!x (-9) 6 || x (-9) 0) && (!x (-9) 4 || x (-9) 0) && (!x (-9) 2 || x (-9) 6) && (!x (-9) 5 || x (-9) 1)) = true := htree (-9)
  have C_tight_0 : ((!x (0) 1 || x (0) 7) && (!x (0) 3 || x (0) 7) && (!x (0) 6 || x (0) 0) && (!x (0) 4 || x (0) 0) && (!x (0) 2 || x (0) 6) && (!x (0) 5 || x (0) 1)) = true := htree (0)
  have C_tight_1 : ((!x (1) 1 || x (1) 7) && (!x (1) 3 || x (1) 7) && (!x (1) 6 || x (1) 0) && (!x (1) 4 || x (1) 0) && (!x (1) 2 || x (1) 6) && (!x (1) 5 || x (1) 1)) = true := htree (1)
  have C_tight_2 : ((!x (2) 1 || x (2) 7) && (!x (2) 3 || x (2) 7) && (!x (2) 6 || x (2) 0) && (!x (2) 4 || x (2) 0) && (!x (2) 2 || x (2) 6) && (!x (2) 5 || x (2) 1)) = true := htree (2)
  have C_tight_3 : ((!x (3) 1 || x (3) 7) && (!x (3) 3 || x (3) 7) && (!x (3) 6 || x (3) 0) && (!x (3) 4 || x (3) 0) && (!x (3) 2 || x (3) 6) && (!x (3) 5 || x (3) 1)) = true := htree (3)
  have C_tight_4 : ((!x (4) 1 || x (4) 7) && (!x (4) 3 || x (4) 7) && (!x (4) 6 || x (4) 0) && (!x (4) 4 || x (4) 0) && (!x (4) 2 || x (4) 6) && (!x (4) 5 || x (4) 1)) = true := htree (4)
  have C_tight_5 : ((!x (5) 1 || x (5) 7) && (!x (5) 3 || x (5) 7) && (!x (5) 6 || x (5) 0) && (!x (5) 4 || x (5) 0) && (!x (5) 2 || x (5) 6) && (!x (5) 5 || x (5) 1)) = true := htree (5)
  have C_tight_6 : ((!x (6) 1 || x (6) 7) && (!x (6) 3 || x (6) 7) && (!x (6) 6 || x (6) 0) && (!x (6) 4 || x (6) 0) && (!x (6) 2 || x (6) 6) && (!x (6) 5 || x (6) 1)) = true := htree (6)
  have s1 : x (0) 0 = true := by
    have h := C_tight_0
    rw [h_0_1, h_0_4, h_0_6] at h
    revert h
    generalize x (0) 0 = u_0_0
    generalize x (0) 2 = u_0_2
    generalize x (0) 3 = u_0_3
    generalize x (0) 5 = u_0_5
    generalize x (0) 7 = u_0_7
    revert u_0_0 u_0_2 u_0_3 u_0_5 u_0_7
    decide
  have s2 : x (0) 2 = false := by
    have h := C_tight_0
    rw [s1, h_0_1, h_0_4, h_0_6] at h
    revert h
    generalize x (0) 2 = u_0_2
    generalize x (0) 3 = u_0_3
    generalize x (0) 5 = u_0_5
    generalize x (0) 7 = u_0_7
    revert u_0_2 u_0_3 u_0_5 u_0_7
    decide
  have s3 : x (0) 7 = true := by
    have h := C_tight_0
    rw [s1, h_0_1, s2, h_0_4, h_0_6] at h
    revert h
    generalize x (0) 3 = u_0_3
    generalize x (0) 5 = u_0_5
    generalize x (0) 7 = u_0_7
    revert u_0_3 u_0_5 u_0_7
    decide
  have s4 : x (-10) 0 = true := by
    have h := C_ex_0_m10
    revert h
    generalize x (-10) 0 = u_m10_0
    generalize x (-10) 7 = u_m10_7
    revert u_m10_0 u_m10_7
    decide
  have s5 : x (-10) 7 = true := by
    have h := C_ex_0_m10
    rw [s4] at h
    revert h
    generalize x (-10) 7 = u_m10_7
    revert u_m10_7
    decide
  have s6 : x (-9) 0 = true := by
    have h := C_ex_0_m9
    revert h
    generalize x (-9) 0 = u_m9_0
    generalize x (-9) 7 = u_m9_7
    revert u_m9_0 u_m9_7
    decide
  have s7 : x (-9) 7 = true := by
    have h := C_ex_0_m9
    rw [s6] at h
    revert h
    generalize x (-9) 7 = u_m9_7
    revert u_m9_7
    decide
  have s8 : x (-8) 0 = true := by
    have h := C_ex_0_m8
    revert h
    generalize x (-8) 0 = u_m8_0
    generalize x (-8) 7 = u_m8_7
    revert u_m8_0 u_m8_7
    decide
  have s9 : x (-8) 7 = true := by
    have h := C_ex_0_m8
    rw [s8] at h
    revert h
    generalize x (-8) 7 = u_m8_7
    revert u_m8_7
    decide
  have s10 : x (-7) 0 = true := by
    have h := C_ex_0_m7
    revert h
    generalize x (-7) 0 = u_m7_0
    generalize x (-7) 7 = u_m7_7
    revert u_m7_0 u_m7_7
    decide
  have s11 : x (-7) 7 = true := by
    have h := C_ex_0_m7
    rw [s10] at h
    revert h
    generalize x (-7) 7 = u_m7_7
    revert u_m7_7
    decide
  have s12 : x (-6) 0 = true := by
    have h := C_ex_0_m6
    revert h
    generalize x (-6) 0 = u_m6_0
    generalize x (-6) 7 = u_m6_7
    revert u_m6_0 u_m6_7
    decide
  have s13 : x (-6) 7 = true := by
    have h := C_ex_0_m6
    rw [s12] at h
    revert h
    generalize x (-6) 7 = u_m6_7
    revert u_m6_7
    decide
  have s14 : x (-5) 0 = true := by
    have h := C_ex_0_m5
    revert h
    generalize x (-5) 0 = u_m5_0
    generalize x (-5) 7 = u_m5_7
    revert u_m5_0 u_m5_7
    decide
  have s15 : x (-5) 7 = true := by
    have h := C_ex_0_m5
    rw [s14] at h
    revert h
    generalize x (-5) 7 = u_m5_7
    revert u_m5_7
    decide
  have s16 : x (-4) 0 = true := by
    have h := C_ex_0_m4
    revert h
    generalize x (-4) 0 = u_m4_0
    generalize x (-4) 7 = u_m4_7
    revert u_m4_0 u_m4_7
    decide
  have s17 : x (-4) 7 = true := by
    have h := C_ex_0_m4
    rw [s16] at h
    revert h
    generalize x (-4) 7 = u_m4_7
    revert u_m4_7
    decide
  have s18 : x (-3) 0 = true := by
    have h := C_ex_0_m3
    revert h
    generalize x (-3) 0 = u_m3_0
    generalize x (-3) 7 = u_m3_7
    revert u_m3_0 u_m3_7
    decide
  have s19 : x (-3) 7 = true := by
    have h := C_ex_0_m3
    rw [s18] at h
    revert h
    generalize x (-3) 7 = u_m3_7
    revert u_m3_7
    decide
  have s20 : x (-2) 0 = true := by
    have h := C_ex_0_m2
    revert h
    generalize x (-2) 0 = u_m2_0
    generalize x (-2) 7 = u_m2_7
    revert u_m2_0 u_m2_7
    decide
  have s21 : x (-2) 7 = true := by
    have h := C_ex_0_m2
    rw [s20] at h
    revert h
    generalize x (-2) 7 = u_m2_7
    revert u_m2_7
    decide
  have s22 : x (-1) 0 = true := by
    have h := C_ex_0_m1
    revert h
    generalize x (-1) 0 = u_m1_0
    generalize x (-1) 7 = u_m1_7
    revert u_m1_0 u_m1_7
    decide
  have s23 : x (-1) 7 = true := by
    have h := C_ex_0_m1
    rw [s22] at h
    revert h
    generalize x (-1) 7 = u_m1_7
    revert u_m1_7
    decide
  have s24 : x (1) 0 = true := by
    have h := C_ex_0_1
    revert h
    generalize x (1) 0 = u_1_0
    generalize x (1) 7 = u_1_7
    revert u_1_0 u_1_7
    decide
  have s25 : x (1) 7 = true := by
    have h := C_ex_0_1
    rw [s24] at h
    revert h
    generalize x (1) 7 = u_1_7
    revert u_1_7
    decide
  have s26 : x (2) 0 = true := by
    have h := C_ex_0_2
    revert h
    generalize x (2) 0 = u_2_0
    generalize x (2) 7 = u_2_7
    revert u_2_0 u_2_7
    decide
  have s27 : x (2) 7 = true := by
    have h := C_ex_0_2
    rw [s26] at h
    revert h
    generalize x (2) 7 = u_2_7
    revert u_2_7
    decide
  have s28 : x (3) 0 = true := by
    have h := C_ex_0_3
    revert h
    generalize x (3) 0 = u_3_0
    generalize x (3) 7 = u_3_7
    revert u_3_0 u_3_7
    decide
  have s29 : x (3) 7 = true := by
    have h := C_ex_0_3
    rw [s28] at h
    revert h
    generalize x (3) 7 = u_3_7
    revert u_3_7
    decide
  have s30 : x (4) 0 = true := by
    have h := C_ex_0_4
    revert h
    generalize x (4) 0 = u_4_0
    generalize x (4) 7 = u_4_7
    revert u_4_0 u_4_7
    decide
  have s31 : x (4) 7 = true := by
    have h := C_ex_0_4
    rw [s30] at h
    revert h
    generalize x (4) 7 = u_4_7
    revert u_4_7
    decide
  have s32 : x (5) 0 = true := by
    have h := C_ex_0_5
    revert h
    generalize x (5) 0 = u_5_0
    generalize x (5) 7 = u_5_7
    revert u_5_0 u_5_7
    decide
  have s33 : x (5) 7 = true := by
    have h := C_ex_0_5
    rw [s32] at h
    revert h
    generalize x (5) 7 = u_5_7
    revert u_5_7
    decide
  have s34 : x (6) 0 = true := by
    have h := C_ex_0_6
    revert h
    generalize x (6) 0 = u_6_0
    generalize x (6) 7 = u_6_7
    revert u_6_0 u_6_7
    decide
  have s35 : x (6) 7 = true := by
    have h := C_ex_0_6
    rw [s34] at h
    revert h
    generalize x (6) 7 = u_6_7
    revert u_6_7
    decide
  have s36 : x (7) 0 = true := by
    have h := C_ex_0_7
    revert h
    generalize x (7) 0 = u_7_0
    generalize x (7) 7 = u_7_7
    revert u_7_0 u_7_7
    decide
  have s37 : x (7) 7 = true := by
    have h := C_ex_0_7
    rw [s36] at h
    revert h
    generalize x (7) 7 = u_7_7
    revert u_7_7
    decide
  have s38 : x (8) 0 = true := by
    have h := C_ex_0_8
    revert h
    generalize x (8) 0 = u_8_0
    generalize x (8) 7 = u_8_7
    revert u_8_0 u_8_7
    decide
  have s39 : x (8) 7 = true := by
    have h := C_ex_0_8
    rw [s38] at h
    revert h
    generalize x (8) 7 = u_8_7
    revert u_8_7
    decide
  have s40 : x (-1) 1 = true := by
    have h := C_ex_1_0
    rw [s1, h_0_6, s23] at h
    revert h
    generalize x (-1) 1 = u_m1_1
    revert u_m1_1
    decide
  have s41 : x (1) 6 = false := by
    have h := C_ex_1_1
    rw [s24, h_0_1, s3] at h
    revert h
    generalize x (1) 6 = u_1_6
    revert u_1_6
    decide
  have s42 : x (-1) 5 = false := by
    have h := C_ex_2_0
    rw [s1, h_0_4, s40, s19] at h
    revert h
    generalize x (-1) 5 = u_m1_5
    generalize x (-2) 2 = u_m2_2
    generalize x (-2) 6 = u_m2_6
    generalize x (-3) 3 = u_m3_3
    revert u_m1_5 u_m2_2 u_m2_6 u_m3_3
    decide
  have s43 : x (-3) 3 = false := by
    have h := C_ex_2_0
    rw [s1, h_0_4, s40, s42, s19] at h
    revert h
    generalize x (-2) 2 = u_m2_2
    generalize x (-2) 6 = u_m2_6
    generalize x (-3) 3 = u_m3_3
    revert u_m2_2 u_m2_6 u_m3_3
    decide
  have s44 : x (2) 5 = true := by
    have h := C_cov_5_2
    rw [s26, s41, s2, s3] at h
    revert h
    generalize x (2) 5 = u_2_5
    generalize x (1) 1 = u_1_1
    revert u_2_5 u_1_1
    decide
  have s45 : x (1) 2 = false := by
    have h := C_tight_1
    rw [s24, s41, s25] at h
    revert h
    generalize x (1) 1 = u_1_1
    generalize x (1) 2 = u_1_2
    generalize x (1) 3 = u_1_3
    generalize x (1) 4 = u_1_4
    generalize x (1) 5 = u_1_5
    revert u_1_1 u_1_2 u_1_3 u_1_4 u_1_5
    decide
  have s46 : x (2) 1 = true := by
    have h := C_tight_2
    rw [s26, s44, s27] at h
    revert h
    generalize x (2) 1 = u_2_1
    generalize x (2) 2 = u_2_2
    generalize x (2) 3 = u_2_3
    generalize x (2) 4 = u_2_4
    generalize x (2) 6 = u_2_6
    revert u_2_1 u_2_2 u_2_3 u_2_4 u_2_6
    decide
  have s47 : x (3) 6 = false := by
    have h := C_ex_1_3
    rw [s28, s46, s27] at h
    revert h
    generalize x (3) 6 = u_3_6
    revert u_3_6
    decide
  have s48 : x (3) 4 = false := by
    have h := C_ex_2_3
    rw [s28, s46, s44, s45, s41, s3] at h
    revert h
    generalize x (3) 4 = u_3_4
    generalize x (0) 3 = u_0_3
    revert u_3_4 u_0_3
    decide
  have s49 : x (0) 3 = false := by
    have h := C_ex_2_3
    rw [s28, s48, s46, s44, s45, s41, s3] at h
    revert h
    generalize x (0) 3 = u_0_3
    revert u_0_3
    decide
  have s50 : x (3) 2 = false := by
    have h := C_tight_3
    rw [s28, s48, s47, s29] at h
    revert h
    generalize x (3) 1 = u_3_1
    generalize x (3) 2 = u_3_2
    generalize x (3) 3 = u_3_3
    generalize x (3) 5 = u_3_5
    revert u_3_1 u_3_2 u_3_3 u_3_5
    decide
  cases c51 : x (3) 5
  · have s52 : x (2) 6 = true := by
      have h := C_cov_5_3
      rw [s28, c51, s46, s45, s25] at h
      revert h
      generalize x (2) 6 = u_2_6
      revert u_2_6
      decide
    have s53 : x (1) 1 = false := by
      have h := C_ex_1_2
      rw [s26, s52, s25] at h
      revert h
      generalize x (1) 1 = u_1_1
      revert u_1_1
      decide
    have s54 : x (1) 5 = false := by
      have h := C_tight_1
      rw [s24, s53, s45, s41, s25] at h
      revert h
      generalize x (1) 3 = u_1_3
      generalize x (1) 4 = u_1_4
      generalize x (1) 5 = u_1_5
      revert u_1_3 u_1_4 u_1_5
      decide
    have s55 : x (-1) 2 = true := by
      have h := C_cov_5_1
      rw [s24, s54, h_0_1, h_0_6, s23] at h
      revert h
      generalize x (-1) 2 = u_m1_2
      revert u_m1_2
      decide
    have s56 : x (-1) 6 = true := by
      have h := C_tight_m1
      rw [s22, s40, s55, s42, s23] at h
      revert h
      generalize x (-1) 3 = u_m1_3
      generalize x (-1) 4 = u_m1_4
      generalize x (-1) 6 = u_m1_6
      revert u_m1_3 u_m1_4 u_m1_6
      decide
    have s57 : x (-2) 1 = false := by
      have h := C_ex_1_m1
      rw [s22, s56, s21] at h
      revert h
      generalize x (-2) 1 = u_m2_1
      revert u_m2_1
      decide
    have s58 : x (1) 4 = false := by
      have h := C_ex_2_1
      rw [s24, h_0_1, s55, s56, s21] at h
      revert h
      generalize x (1) 4 = u_1_4
      generalize x (0) 5 = u_0_5
      generalize x (-2) 3 = u_m2_3
      revert u_1_4 u_0_5 u_m2_3
      decide
    have s59 : x (0) 5 = false := by
      have h := C_ex_2_1
      rw [s24, s58, h_0_1, s55, s56, s21] at h
      revert h
      generalize x (0) 5 = u_0_5
      generalize x (-2) 3 = u_m2_3
      revert u_0_5 u_m2_3
      decide
    have s60 : x (-2) 3 = false := by
      have h := C_ex_2_1
      rw [s24, s58, h_0_1, s59, s55, s56, s21] at h
      revert h
      generalize x (-2) 3 = u_m2_3
      revert u_m2_3
      decide
    have s61 : x (-3) 2 = true := by
      have h := C_cov_5_m1
      rw [s22, s42, s57, s19] at h
      revert h
      generalize x (-2) 6 = u_m2_6
      generalize x (-3) 2 = u_m3_2
      revert u_m2_6 u_m3_2
      decide
    have s62 : x (-3) 6 = true := by
      have h := C_tight_m3
      rw [s18, s61, s43, s19] at h
      revert h
      generalize x (-3) 1 = u_m3_1
      generalize x (-3) 4 = u_m3_4
      generalize x (-3) 5 = u_m3_5
      generalize x (-3) 6 = u_m3_6
      revert u_m3_1 u_m3_4 u_m3_5 u_m3_6
      decide
    have s63 : x (-2) 5 = false := by
      have h := C_tight_m2
      rw [s20, s57, s60, s21] at h
      revert h
      generalize x (-2) 2 = u_m2_2
      generalize x (-2) 4 = u_m2_4
      generalize x (-2) 5 = u_m2_5
      generalize x (-2) 6 = u_m2_6
      revert u_m2_2 u_m2_4 u_m2_5 u_m2_6
      decide
    have s64 : x (-4) 1 = false := by
      have h := C_ex_1_m3
      rw [s18, s62, s17] at h
      revert h
      generalize x (-4) 1 = u_m4_1
      revert u_m4_1
      decide
    have s65 : x (-1) 4 = false := by
      have h := C_ex_2_m1
      rw [s22, s57, s63, s61, s62, s17] at h
      revert h
      generalize x (-1) 4 = u_m1_4
      generalize x (-4) 3 = u_m4_3
      revert u_m1_4 u_m4_3
      decide
    have s66 : x (-4) 3 = false := by
      have h := C_ex_2_m1
      rw [s22, s65, s57, s63, s61, s62, s17] at h
      revert h
      generalize x (-4) 3 = u_m4_3
      revert u_m4_3
      decide
    have s67 : x (2) 3 = true := by
      have h := C_cov_2_3
      rw [s28, s50, s46, s45, s58, s49, s59, s65, s56, s63, s21] at h
      revert h
      generalize x (2) 3 = u_2_3
      revert u_2_3
      decide
    have s68 : x (-4) 4 = true := by
      have h := C_cov_3_0
      rw [s1, s49, s40, s65, s63, s43, s62, s17] at h
      revert h
      generalize x (-2) 2 = u_m2_2
      generalize x (-4) 4 = u_m4_4
      revert u_m2_2 u_m4_4
      decide
    have s69 : x (-4) 5 = false := by
      have h := C_tight_m4
      rw [s16, s64, s66, s68, s17] at h
      revert h
      generalize x (-4) 2 = u_m4_2
      generalize x (-4) 5 = u_m4_5
      generalize x (-4) 6 = u_m4_6
      revert u_m4_2 u_m4_5 u_m4_6
      decide
    have s70 : x (-7) 3 = false := by
      have h := C_ex_2_m4
      rw [s16, s68, s11] at h
      revert h
      generalize x (-5) 1 = u_m5_1
      generalize x (-5) 5 = u_m5_5
      generalize x (-6) 2 = u_m6_2
      generalize x (-6) 6 = u_m6_6
      generalize x (-7) 3 = u_m7_3
      revert u_m5_1 u_m5_5 u_m6_2 u_m6_6 u_m7_3
      decide
    have s71 : x (5) 4 = false := by
      have h := C_ex_2_5
      rw [s32, s50, s47, s67, s27] at h
      revert h
      generalize x (5) 4 = u_5_4
      generalize x (4) 1 = u_4_1
      generalize x (4) 5 = u_4_5
      revert u_5_4 u_4_1 u_4_5
      decide
    have s72 : x (-3) 4 = true := by
      have h := C_cov_2_1
      rw [s24, s45, h_0_1, s49, s55, s65, s60, s63, s62, s69, s17] at h
      revert h
      generalize x (-3) 4 = u_m3_4
      revert u_m3_4
      decide
    have s73 : x (-6) 3 = false := by
      have h := C_ex_2_m3
      rw [s18, s72, s64, s69, s13] at h
      revert h
      generalize x (-5) 2 = u_m5_2
      generalize x (-5) 6 = u_m5_6
      generalize x (-6) 3 = u_m6_3
      revert u_m5_2 u_m5_6 u_m6_3
      decide
    cases c74 : x (-7) 1
    · have s75 : x (-7) 5 = false := by
        have h := C_tight_m7
        rw [s10, c74, s70, s11] at h
        revert h
        generalize x (-7) 2 = u_m7_2
        generalize x (-7) 4 = u_m7_4
        generalize x (-7) 5 = u_m7_5
        generalize x (-7) 6 = u_m7_6
        revert u_m7_2 u_m7_4 u_m7_5 u_m7_6
        decide
      have s76 : x (-6) 6 = true := by
        have h := C_ex_1_m6
        rw [s12, c74, s11] at h
        revert h
        generalize x (-6) 6 = u_m6_6
        revert u_m6_6
        decide
      have s77 : x (-6) 2 = false := by
        have h := C_ex_2_m4
        rw [s16, s68, s76, s70, s11] at h
        revert h
        generalize x (-5) 1 = u_m5_1
        generalize x (-5) 5 = u_m5_5
        generalize x (-6) 2 = u_m6_2
        revert u_m5_1 u_m5_5 u_m6_2
        decide
      have s78 : x (-5) 1 = true := by
        have h := C_cov_5_m4
        rw [s16, s69, s77, s13] at h
        revert h
        generalize x (-5) 1 = u_m5_1
        generalize x (-5) 6 = u_m5_6
        revert u_m5_1 u_m5_6
        decide
      have s79 : x (-5) 6 = true := by
        have h := C_cov_5_m4
        rw [s16, s69, s78, s77, s13] at h
        revert h
        generalize x (-5) 6 = u_m5_6
        revert u_m5_6
        decide
      have s80 : x (-6) 1 = false := by
        have h := C_ex_1_m5
        rw [s14, s79, s13] at h
        revert h
        generalize x (-6) 1 = u_m6_1
        revert u_m6_1
        decide
      have s81 : x (-4) 6 = false := by
        have h := C_ex_1_m4
        rw [s16, s78, s15] at h
        revert h
        generalize x (-4) 6 = u_m4_6
        revert u_m4_6
        decide
      have s82 : x (-5) 5 = false := by
        have h := C_ex_2_m4
        rw [s16, s68, s78, s77, s76, s70, s11] at h
        revert h
        generalize x (-5) 5 = u_m5_5
        revert u_m5_5
        decide
      have s83 : x (-5) 2 = false := by
        have h := C_ex_2_m3
        rw [s18, s72, s64, s69, s79, s73, s13] at h
        revert h
        generalize x (-5) 2 = u_m5_2
        revert u_m5_2
        decide
      have s84 : x (-7) 4 = true := by
        have h := C_cov_3_m3
        rw [s18, s43, s64, s68, s83, s82, s73, s76, s11] at h
        revert h
        generalize x (-7) 4 = u_m7_4
        revert u_m7_4
        decide
      have s85 : x (-7) 2 = true := by
        have h := C_cov_5_m5
        rw [s14, s82, s80, s76, s11] at h
        revert h
        generalize x (-7) 2 = u_m7_2
        revert u_m7_2
        decide
      have s86 : x (-3) 5 = true := by
        have h := C_cov_5_m3
        rw [s18, s64, s81, s83, s15] at h
        revert h
        generalize x (-3) 5 = u_m3_5
        revert u_m3_5
        decide
      have s87 : x (-7) 6 = true := by
        have h := C_tight_m7
        rw [s10, c74, s85, s70, s84, s75, s11] at h
        revert h
        generalize x (-7) 6 = u_m7_6
        revert u_m7_6
        decide
      have s88 : x (-6) 5 = false := by
        have h := C_tight_m6
        rw [s12, s80, s77, s73, s76, s13] at h
        revert h
        generalize x (-6) 4 = u_m6_4
        generalize x (-6) 5 = u_m6_5
        revert u_m6_4 u_m6_5
        decide
      have s89 : x (-4) 2 = false := by
        have h := C_tight_m4
        rw [s16, s64, s66, s68, s69, s81, s17] at h
        revert h
        generalize x (-4) 2 = u_m4_2
        revert u_m4_2
        decide
      have s90 : x (-3) 1 = true := by
        have h := C_tight_m3
        rw [s18, s61, s43, s72, s86, s62, s19] at h
        revert h
        generalize x (-3) 1 = u_m3_1
        revert u_m3_1
        decide
      have s91 : x (-8) 1 = false := by
        have h := C_ex_1_m7
        rw [s10, s87, s9] at h
        revert h
        generalize x (-8) 1 = u_m8_1
        revert u_m8_1
        decide
      have s92 : x (-2) 6 = false := by
        have h := C_ex_1_m2
        rw [s20, s90, s19] at h
        revert h
        generalize x (-2) 6 = u_m2_6
        revert u_m2_6
        decide
      have s93 : x (-10) 3 = false := by
        have h := C_ex_2_m7
        rw [s10, s84, s91, s5] at h
        revert h
        generalize x (-8) 5 = u_m8_5
        generalize x (-9) 2 = u_m9_2
        generalize x (-9) 6 = u_m9_6
        generalize x (-10) 3 = u_m10_3
        revert u_m8_5 u_m9_2 u_m9_6 u_m10_3
        decide
      have s94 : x (-5) 4 = false := by
        have h := C_ex_2_m5
        rw [s14, s80, s88, s85, s87, s9] at h
        revert h
        generalize x (-5) 4 = u_m5_4
        generalize x (-8) 3 = u_m8_3
        revert u_m5_4 u_m8_3
        decide
      have s95 : x (-8) 3 = false := by
        have h := C_ex_2_m5
        rw [s14, s94, s80, s88, s85, s87, s9] at h
        revert h
        generalize x (-8) 3 = u_m8_3
        revert u_m8_3
        decide
      have s96 : x (-2) 4 = false := by
        have h := C_ex_2_m2
        rw [s20, s90, s86, s89, s81, s15] at h
        revert h
        generalize x (-2) 4 = u_m2_4
        generalize x (-5) 3 = u_m5_3
        revert u_m2_4 u_m5_3
        decide
      have s97 : x (-5) 3 = false := by
        have h := C_ex_2_m2
        rw [s20, s96, s90, s86, s89, s81, s15] at h
        revert h
        generalize x (-5) 3 = u_m5_3
        revert u_m5_3
        decide
      have s98 : x (-1) 3 = true := by
        have h := C_cov_2_0
        rw [s1, s2, s40, s96, s43, s86, s68, s81, s82, s15] at h
        revert h
        generalize x (-1) 3 = u_m1_3
        generalize x (-2) 2 = u_m2_2
        revert u_m1_3 u_m2_2
        decide
      have s99 : x (-9) 4 = true := by
        have h := C_cov_3_m5
        rw [s14, s97, s80, s85, s75, s95, s7] at h
        revert h
        generalize x (-6) 4 = u_m6_4
        generalize x (-8) 6 = u_m8_6
        generalize x (-9) 4 = u_m9_4
        revert u_m6_4 u_m8_6 u_m9_4
        decide
      have s100 : x (-8) 4 = true := by
        have h := C_cov_3_m4
        rw [s16, s66, s78, s94, s77, s88, s70, s87, s9] at h
        revert h
        generalize x (-8) 4 = u_m8_4
        revert u_m8_4
        decide
      have s101 : x (-9) 2 = true := by
        have h := C_cov_5_m7
        rw [s10, s75, s91, s7] at h
        revert h
        generalize x (-8) 6 = u_m8_6
        generalize x (-9) 2 = u_m9_2
        revert u_m8_6 u_m9_2
        decide
      have s102 : x (-8) 2 = true := by
        have h := C_cov_5_m6
        rw [s12, s88, c74, s87, s9] at h
        revert h
        generalize x (-8) 2 = u_m8_2
        revert u_m8_2
        decide
      have s103 : x (-9) 6 = true := by
        have h := C_tight_m9
        rw [s6, s101, s99, s7] at h
        revert h
        generalize x (-9) 1 = u_m9_1
        generalize x (-9) 3 = u_m9_3
        generalize x (-9) 5 = u_m9_5
        generalize x (-9) 6 = u_m9_6
        revert u_m9_1 u_m9_3 u_m9_5 u_m9_6
        decide
      have s104 : x (-8) 5 = false := by
        have h := C_tight_m8
        rw [s8, s91, s102, s95, s100, s9] at h
        revert h
        generalize x (-8) 5 = u_m8_5
        generalize x (-8) 6 = u_m8_6
        revert u_m8_5 u_m8_6
        decide
      have s105 : x (-8) 6 = true := by
        have h := C_tight_m8
        rw [s8, s91, s102, s95, s100, s104, s9] at h
        revert h
        generalize x (-8) 6 = u_m8_6
        revert u_m8_6
        decide
      have s106 : x (-2) 2 = false := by
        have h := C_tight_m2
        rw [s20, s57, s60, s96, s63, s92, s21] at h
        revert h
        generalize x (-2) 2 = u_m2_2
        revert u_m2_2
        decide
      have s107 : x (-10) 1 = false := by
        have h := C_ex_1_m9
        rw [s6, s103, s5] at h
        revert h
        generalize x (-10) 1 = u_m10_1
        revert u_m10_1
        decide
      have s108 : x (-9) 1 = false := by
        have h := C_ex_1_m8
        rw [s8, s105, s7] at h
        revert h
        generalize x (-9) 1 = u_m9_1
        revert u_m9_1
        decide
      have h := C_ex_2_m7
      rw [s10, s84, s91, s104, s101, s103, s93, s5] at h
      revert h
      decide
    · have s109 : x (-6) 6 = false := by
        have h := C_ex_1_m6
        rw [s12, c74, s11] at h
        revert h
        generalize x (-6) 6 = u_m6_6
        revert u_m6_6
        decide
      have s110 : x (-6) 2 = false := by
        have h := C_tight_m6
        rw [s12, s73, s109, s13] at h
        revert h
        generalize x (-6) 1 = u_m6_1
        generalize x (-6) 2 = u_m6_2
        generalize x (-6) 4 = u_m6_4
        generalize x (-6) 5 = u_m6_5
        revert u_m6_1 u_m6_2 u_m6_4 u_m6_5
        decide
      have s111 : x (-5) 1 = true := by
        have h := C_cov_5_m4
        rw [s16, s69, s110, s13] at h
        revert h
        generalize x (-5) 1 = u_m5_1
        generalize x (-5) 6 = u_m5_6
        revert u_m5_1 u_m5_6
        decide
      have s112 : x (-5) 6 = true := by
        have h := C_cov_5_m4
        rw [s16, s69, s111, s110, s13] at h
        revert h
        generalize x (-5) 6 = u_m5_6
        revert u_m5_6
        decide
      have s113 : x (-6) 1 = false := by
        have h := C_ex_1_m5
        rw [s14, s112, s13] at h
        revert h
        generalize x (-6) 1 = u_m6_1
        revert u_m6_1
        decide
      have s114 : x (-4) 6 = false := by
        have h := C_ex_1_m4
        rw [s16, s111, s15] at h
        revert h
        generalize x (-4) 6 = u_m4_6
        revert u_m4_6
        decide
      have s115 : x (-5) 5 = false := by
        have h := C_ex_2_m4
        rw [s16, s68, s111, s110, s109, s70, s11] at h
        revert h
        generalize x (-5) 5 = u_m5_5
        revert u_m5_5
        decide
      have s116 : x (-5) 2 = false := by
        have h := C_ex_2_m3
        rw [s18, s72, s64, s69, s112, s73, s13] at h
        revert h
        generalize x (-5) 2 = u_m5_2
        revert u_m5_2
        decide
      have s117 : x (-7) 4 = true := by
        have h := C_cov_3_m3
        rw [s18, s43, s64, s68, s116, s115, s73, s109, s11] at h
        revert h
        generalize x (-7) 4 = u_m7_4
        revert u_m7_4
        decide
      have s118 : x (-7) 2 = true := by
        have h := C_cov_5_m5
        rw [s14, s115, s113, s109, s11] at h
        revert h
        generalize x (-7) 2 = u_m7_2
        revert u_m7_2
        decide
      have s119 : x (-3) 5 = true := by
        have h := C_cov_5_m3
        rw [s18, s64, s114, s116, s15] at h
        revert h
        generalize x (-3) 5 = u_m3_5
        revert u_m3_5
        decide
      have s120 : x (-7) 6 = true := by
        have h := C_tight_m7
        rw [s10, c74, s118, s70, s117, s11] at h
        revert h
        generalize x (-7) 5 = u_m7_5
        generalize x (-7) 6 = u_m7_6
        revert u_m7_5 u_m7_6
        decide
      have s121 : x (-6) 5 = false := by
        have h := C_tight_m6
        rw [s12, s113, s110, s73, s109, s13] at h
        revert h
        generalize x (-6) 4 = u_m6_4
        generalize x (-6) 5 = u_m6_5
        revert u_m6_4 u_m6_5
        decide
      have s122 : x (-4) 2 = false := by
        have h := C_tight_m4
        rw [s16, s64, s66, s68, s69, s114, s17] at h
        revert h
        generalize x (-4) 2 = u_m4_2
        revert u_m4_2
        decide
      have s123 : x (-3) 1 = true := by
        have h := C_tight_m3
        rw [s18, s61, s43, s72, s119, s62, s19] at h
        revert h
        generalize x (-3) 1 = u_m3_1
        revert u_m3_1
        decide
      have s124 : x (-8) 1 = false := by
        have h := C_ex_1_m7
        rw [s10, s120, s9] at h
        revert h
        generalize x (-8) 1 = u_m8_1
        revert u_m8_1
        decide
      have s125 : x (-2) 6 = false := by
        have h := C_ex_1_m2
        rw [s20, s123, s19] at h
        revert h
        generalize x (-2) 6 = u_m2_6
        revert u_m2_6
        decide
      have s126 : x (-10) 3 = false := by
        have h := C_ex_2_m7
        rw [s10, s117, s124, s5] at h
        revert h
        generalize x (-8) 5 = u_m8_5
        generalize x (-9) 2 = u_m9_2
        generalize x (-9) 6 = u_m9_6
        generalize x (-10) 3 = u_m10_3
        revert u_m8_5 u_m9_2 u_m9_6 u_m10_3
        decide
      have s127 : x (-5) 4 = false := by
        have h := C_ex_2_m5
        rw [s14, s113, s121, s118, s120, s9] at h
        revert h
        generalize x (-5) 4 = u_m5_4
        generalize x (-8) 3 = u_m8_3
        revert u_m5_4 u_m8_3
        decide
      have s128 : x (-8) 3 = false := by
        have h := C_ex_2_m5
        rw [s14, s127, s113, s121, s118, s120, s9] at h
        revert h
        generalize x (-8) 3 = u_m8_3
        revert u_m8_3
        decide
      have s129 : x (-2) 4 = false := by
        have h := C_ex_2_m2
        rw [s20, s123, s119, s122, s114, s15] at h
        revert h
        generalize x (-2) 4 = u_m2_4
        generalize x (-5) 3 = u_m5_3
        revert u_m2_4 u_m5_3
        decide
      have s130 : x (-5) 3 = false := by
        have h := C_ex_2_m2
        rw [s20, s129, s123, s119, s122, s114, s15] at h
        revert h
        generalize x (-5) 3 = u_m5_3
        revert u_m5_3
        decide
      have s131 : x (-1) 3 = true := by
        have h := C_cov_2_0
        rw [s1, s2, s40, s129, s43, s119, s68, s114, s115, s15] at h
        revert h
        generalize x (-1) 3 = u_m1_3
        generalize x (-2) 2 = u_m2_2
        revert u_m1_3 u_m2_2
        decide
      have s132 : x (-8) 4 = true := by
        have h := C_cov_3_m4
        rw [s16, s66, s111, s127, s110, s121, s70, s120, s9] at h
        revert h
        generalize x (-8) 4 = u_m8_4
        revert u_m8_4
        decide
      have s133 : x (-8) 5 = false := by
        have h := C_tight_m8
        rw [s8, s124, s128, s132, s9] at h
        revert h
        generalize x (-8) 2 = u_m8_2
        generalize x (-8) 5 = u_m8_5
        generalize x (-8) 6 = u_m8_6
        revert u_m8_2 u_m8_5 u_m8_6
        decide
      have s134 : x (-2) 2 = false := by
        have h := C_tight_m2
        rw [s20, s57, s60, s129, s63, s125, s21] at h
        revert h
        generalize x (-2) 2 = u_m2_2
        revert u_m2_2
        decide
      have s135 : x (2) 4 = false := by
        have h := C_ex_2_2
        rw [s26, s53, s54, s2, h_0_6, s131, s23] at h
        revert h
        generalize x (2) 4 = u_2_4
        revert u_2_4
        decide
      have s136 : x (-7) 5 = true := by
        have h := C_cov_2_m2
        rw [s20, s134, s123, s43, s122, s68, s130, s115, s109, s11] at h
        revert h
        generalize x (-6) 4 = u_m6_4
        generalize x (-7) 5 = u_m7_5
        revert u_m6_4 u_m7_5
        decide
      have s137 : x (3) 3 = true := by
        have h := C_cov_3_3
        rw [s28, s46, s135, s45, s54, s49, h_0_6, s65, s23] at h
        revert h
        generalize x (3) 3 = u_3_3
        revert u_3_3
        decide
      have s138 : x (-6) 4 = false := by
        have h := C_ex_2_m6
        rw [s12, c74, s136, s7] at h
        revert h
        generalize x (-6) 4 = u_m6_4
        generalize x (-8) 2 = u_m8_2
        generalize x (-8) 6 = u_m8_6
        generalize x (-9) 3 = u_m9_3
        revert u_m6_4 u_m8_2 u_m8_6 u_m9_3
        decide
      have s139 : x (-9) 3 = false := by
        have h := C_ex_2_m6
        rw [s12, s138, c74, s136, s7] at h
        revert h
        generalize x (-8) 2 = u_m8_2
        generalize x (-8) 6 = u_m8_6
        generalize x (-9) 3 = u_m9_3
        revert u_m8_2 u_m8_6 u_m9_3
        decide
      have s140 : x (6) 4 = false := by
        have h := C_ex_2_6
        rw [s34, s137, s29] at h
        revert h
        generalize x (6) 4 = u_6_4
        generalize x (5) 1 = u_5_1
        generalize x (5) 5 = u_5_5
        generalize x (4) 2 = u_4_2
        generalize x (4) 6 = u_4_6
        revert u_6_4 u_5_1 u_5_5 u_4_2 u_4_6
        decide
      cases c141 : x (3) 1
      · have s142 : x (4) 6 = true := by
          have h := C_ex_1_4
          rw [s30, c141, s29] at h
          revert h
          generalize x (4) 6 = u_4_6
          revert u_4_6
          decide
        have s143 : x (4) 2 = false := by
          have h := C_ex_2_6
          rw [s34, s140, s142, s137, s29] at h
          revert h
          generalize x (5) 1 = u_5_1
          generalize x (5) 5 = u_5_5
          generalize x (4) 2 = u_4_2
          revert u_5_1 u_5_5 u_4_2
          decide
        have h := C_cov_2_4
        rw [s30, s143, c141, s137, s135, s54, h_0_4, h_0_6, s42, s23] at h
        revert h
        generalize x (2) 2 = u_2_2
        generalize x (1) 3 = u_1_3
        revert u_2_2 u_1_3
        decide
      · have s144 : x (4) 6 = false := by
          have h := C_ex_1_4
          rw [s30, c141, s29] at h
          revert h
          generalize x (4) 6 = u_4_6
          revert u_4_6
          decide
        have s145 : x (5) 5 = true := by
          have h := C_cov_5_5
          rw [s32, s144, s50, s29] at h
          revert h
          generalize x (5) 5 = u_5_5
          generalize x (4) 1 = u_4_1
          revert u_5_5 u_4_1
          decide
        have s146 : x (4) 2 = false := by
          have h := C_tight_4
          rw [s30, s144, s31] at h
          revert h
          generalize x (4) 1 = u_4_1
          generalize x (4) 2 = u_4_2
          generalize x (4) 3 = u_4_3
          generalize x (4) 4 = u_4_4
          generalize x (4) 5 = u_4_5
          revert u_4_1 u_4_2 u_4_3 u_4_4 u_4_5
          decide
        have s147 : x (5) 1 = true := by
          have h := C_tight_5
          rw [s32, s71, s145, s33] at h
          revert h
          generalize x (5) 1 = u_5_1
          generalize x (5) 2 = u_5_2
          generalize x (5) 3 = u_5_3
          generalize x (5) 6 = u_5_6
          revert u_5_1 u_5_2 u_5_3 u_5_6
          decide
        have s148 : x (6) 6 = false := by
          have h := C_ex_1_6
          rw [s34, s147, s33] at h
          revert h
          generalize x (6) 6 = u_6_6
          revert u_6_6
          decide
        have h := C_ex_2_6
        rw [s34, s140, s147, s145, s146, s144, s137, s29] at h
        revert h
        decide
  · have s149 : x (3) 1 = true := by
      have h := C_tight_3
      rw [s28, s50, s48, c51, s47, s29] at h
      revert h
      generalize x (3) 1 = u_3_1
      generalize x (3) 3 = u_3_3
      revert u_3_1 u_3_3
      decide
    have s150 : x (4) 6 = false := by
      have h := C_ex_1_4
      rw [s30, s149, s29] at h
      revert h
      generalize x (4) 6 = u_4_6
      revert u_4_6
      decide
    have s151 : x (4) 4 = false := by
      have h := C_ex_2_4
      rw [s30, s149, c51, s25] at h
      revert h
      generalize x (4) 4 = u_4_4
      generalize x (2) 2 = u_2_2
      generalize x (2) 6 = u_2_6
      generalize x (1) 3 = u_1_3
      revert u_4_4 u_2_2 u_2_6 u_1_3
      decide
    have s152 : x (1) 3 = false := by
      have h := C_ex_2_4
      rw [s30, s151, s149, c51, s25] at h
      revert h
      generalize x (2) 2 = u_2_2
      generalize x (2) 6 = u_2_6
      generalize x (1) 3 = u_1_3
      revert u_2_2 u_2_6 u_1_3
      decide
    have s153 : x (5) 5 = true := by
      have h := C_cov_5_5
      rw [s32, s150, s50, s29] at h
      revert h
      generalize x (5) 5 = u_5_5
      generalize x (4) 1 = u_4_1
      revert u_5_5 u_4_1
      decide
    have s154 : x (4) 2 = false := by
      have h := C_tight_4
      rw [s30, s151, s150, s31] at h
      revert h
      generalize x (4) 1 = u_4_1
      generalize x (4) 2 = u_4_2
      generalize x (4) 3 = u_4_3
      generalize x (4) 5 = u_4_5
      revert u_4_1 u_4_2 u_4_3 u_4_5
      decide
    have s155 : x (5) 1 = true := by
      have h := C_tight_5
      rw [s32, s153, s33] at h
      revert h
      generalize x (5) 1 = u_5_1
      generalize x (5) 2 = u_5_2
      generalize x (5) 3 = u_5_3
      generalize x (5) 4 = u_5_4
      generalize x (5) 6 = u_5_6
      revert u_5_1 u_5_2 u_5_3 u_5_4 u_5_6
      decide
    have s156 : x (6) 6 = false := by
      have h := C_ex_1_6
      rw [s34, s155, s33] at h
      revert h
      generalize x (6) 6 = u_6_6
      revert u_6_6
      decide
    have s157 : x (6) 4 = false := by
      have h := C_ex_2_6
      rw [s34, s155, s153, s154, s150, s29] at h
      revert h
      generalize x (6) 4 = u_6_4
      generalize x (3) 3 = u_3_3
      revert u_6_4 u_3_3
      decide
    have s158 : x (3) 3 = false := by
      have h := C_ex_2_6
      rw [s34, s157, s155, s153, s154, s150, s29] at h
      revert h
      generalize x (3) 3 = u_3_3
      revert u_3_3
      decide
    have s159 : x (2) 2 = true := by
      have h := C_cov_2_4
      rw [s30, s154, s149, s158, s152, h_0_4, h_0_6, s42, s23] at h
      revert h
      generalize x (2) 2 = u_2_2
      generalize x (2) 4 = u_2_4
      generalize x (1) 5 = u_1_5
      revert u_2_2 u_2_4 u_1_5
      decide
    have s160 : x (2) 4 = true := by
      have h := C_cov_2_4
      rw [s30, s154, s149, s158, s159, s152, h_0_4, h_0_6, s42, s23] at h
      revert h
      generalize x (2) 4 = u_2_4
      generalize x (1) 5 = u_1_5
      revert u_2_4 u_1_5
      decide
    have s161 : x (2) 6 = true := by
      have h := C_tight_2
      rw [s26, s46, s159, s160, s44, s27] at h
      revert h
      generalize x (2) 3 = u_2_3
      generalize x (2) 6 = u_2_6
      revert u_2_3 u_2_6
      decide
    have s162 : x (6) 2 = false := by
      have h := C_tight_6
      rw [s34, s157, s156, s35] at h
      revert h
      generalize x (6) 1 = u_6_1
      generalize x (6) 2 = u_6_2
      generalize x (6) 3 = u_6_3
      generalize x (6) 5 = u_6_5
      revert u_6_1 u_6_2 u_6_3 u_6_5
      decide
    have s163 : x (1) 1 = false := by
      have h := C_ex_1_2
      rw [s26, s161, s25] at h
      revert h
      generalize x (1) 1 = u_1_1
      revert u_1_1
      decide
    have s164 : x (-1) 3 = false := by
      have h := C_ex_2_2
      rw [s26, s160, s163, s2, h_0_6, s23] at h
      revert h
      generalize x (1) 5 = u_1_5
      generalize x (-1) 3 = u_m1_3
      revert u_1_5 u_m1_3
      decide
    have h := C_ex_2_4
    rw [s30, s151, s149, c51, s159, s161, s152, s25] at h
    revert h
    decide
