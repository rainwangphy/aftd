import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight

/-!
# cycle_power_three_count_free_no_class_three_six_without_one

Topic: combinatorics   Node: 218f9f548183

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-11); no claim about the open problem itself.

Let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent 3, D = 8 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < 3 and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+8-2^i); covered: for 1 <= d < 8 and every v some a < 8-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Then the class rooted at 0 is not one that contains the offsets 3 and 6 and does not contain the offset 1; stated as: these hypotheses on x 0 give a contradiction (False).
-/

theorem cycle_power_three_count_free_no_class_three_six_without_one (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight 3 (x p) =
      (Finset.range (2^3)).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < 3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^3-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^3 → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^3-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (h_0_3 : x (0) 3 = true) (h_0_6 : x (0) 6 = true) (h_0_1 : x (0) 1 = false) : False := by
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
  have C_cov_1_0 : ((x (0) 0 && x (0) 1) || (x (-1) 1 && x (-1) 2) || (x (-2) 2 && x (-2) 3) || (x (-3) 3 && x (-3) 4) || (x (-4) 4 && x (-4) 5) || (x (-5) 5 && x (-5) 6) || (x (-6) 6 && x (-6) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 1 (by norm_num) (by norm_num) (0)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_2_m1 : ((x (-1) 0 && x (-1) 2) || (x (-2) 1 && x (-2) 3) || (x (-3) 2 && x (-3) 4) || (x (-4) 3 && x (-4) 5) || (x (-5) 4 && x (-5) 6) || (x (-6) 5 && x (-6) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 2 (by norm_num) (by norm_num) (-1)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_2_1 : ((x (1) 0 && x (1) 2) || (x (0) 1 && x (0) 3) || (x (-1) 2 && x (-1) 4) || (x (-2) 3 && x (-2) 5) || (x (-3) 4 && x (-3) 6) || (x (-4) 5 && x (-4) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 2 (by norm_num) (by norm_num) (1)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_2_2 : ((x (2) 0 && x (2) 2) || (x (1) 1 && x (1) 3) || (x (0) 2 && x (0) 4) || (x (-1) 3 && x (-1) 5) || (x (-2) 4 && x (-2) 6) || (x (-3) 5 && x (-3) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 2 (by norm_num) (by norm_num) (2)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_2_4 : ((x (4) 0 && x (4) 2) || (x (3) 1 && x (3) 3) || (x (2) 2 && x (2) 4) || (x (1) 3 && x (1) 5) || (x (0) 4 && x (0) 6) || (x (-1) 5 && x (-1) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 2 (by norm_num) (by norm_num) (4)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_2_5 : ((x (5) 0 && x (5) 2) || (x (4) 1 && x (4) 3) || (x (3) 2 && x (3) 4) || (x (2) 3 && x (2) 5) || (x (1) 4 && x (1) 6) || (x (0) 5 && x (0) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 2 (by norm_num) (by norm_num) (5)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_2_7 : ((x (7) 0 && x (7) 2) || (x (6) 1 && x (6) 3) || (x (5) 2 && x (5) 4) || (x (4) 3 && x (4) 5) || (x (3) 4 && x (3) 6) || (x (2) 5 && x (2) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 2 (by norm_num) (by norm_num) (7)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_3_1 : ((x (1) 0 && x (1) 3) || (x (0) 1 && x (0) 4) || (x (-1) 2 && x (-1) 5) || (x (-2) 3 && x (-2) 6) || (x (-3) 4 && x (-3) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 3 (by norm_num) (by norm_num) (1)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_3_4 : ((x (4) 0 && x (4) 3) || (x (3) 1 && x (3) 4) || (x (2) 2 && x (2) 5) || (x (1) 3 && x (1) 6) || (x (0) 4 && x (0) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 3 (by norm_num) (by norm_num) (4)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_3_7 : ((x (7) 0 && x (7) 3) || (x (6) 1 && x (6) 4) || (x (5) 2 && x (5) 5) || (x (4) 3 && x (4) 6) || (x (3) 4 && x (3) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 3 (by norm_num) (by norm_num) (7)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_3_8 : ((x (8) 0 && x (8) 3) || (x (7) 1 && x (7) 4) || (x (6) 2 && x (6) 5) || (x (5) 3 && x (5) 6) || (x (4) 4 && x (4) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 3 (by norm_num) (by norm_num) (8)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_3_9 : ((x (9) 0 && x (9) 3) || (x (8) 1 && x (8) 4) || (x (7) 2 && x (7) 5) || (x (6) 3 && x (6) 6) || (x (5) 4 && x (5) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 3 (by norm_num) (by norm_num) (9)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_m1 : ((x (-1) 0 && x (-1) 5) || (x (-2) 1 && x (-2) 6) || (x (-3) 2 && x (-3) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (-1)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_m3 : ((x (-3) 0 && x (-3) 5) || (x (-4) 1 && x (-4) 6) || (x (-5) 2 && x (-5) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (-3)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_0 : ((x (0) 0 && x (0) 5) || (x (-1) 1 && x (-1) 6) || (x (-2) 2 && x (-2) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (0)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_1 : ((x (1) 0 && x (1) 5) || (x (0) 1 && x (0) 6) || (x (-1) 2 && x (-1) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (1)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_3 : ((x (3) 0 && x (3) 5) || (x (2) 1 && x (2) 6) || (x (1) 2 && x (1) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (3)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_5 : ((x (5) 0 && x (5) 5) || (x (4) 1 && x (4) 6) || (x (3) 2 && x (3) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (5)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_6 : ((x (6) 0 && x (6) 5) || (x (5) 1 && x (5) 6) || (x (4) 2 && x (4) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (6)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_7 : ((x (7) 0 && x (7) 5) || (x (6) 1 && x (6) 6) || (x (5) 2 && x (5) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (7)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_8 : ((x (8) 0 && x (8) 5) || (x (7) 1 && x (7) 6) || (x (6) 2 && x (6) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (8)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_9 : ((x (9) 0 && x (9) 5) || (x (8) 1 && x (8) 6) || (x (7) 2 && x (7) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (9)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_ex_0_m1 : (x (-1) 0 && x (-1) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-1); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m2 : (x (-2) 0 && x (-2) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-2); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m3 : (x (-3) 0 && x (-3) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-3); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m4 : (x (-4) 0 && x (-4) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-4); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m5 : (x (-5) 0 && x (-5) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-5); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m6 : (x (-6) 0 && x (-6) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-6); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m7 : (x (-7) 0 && x (-7) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-7); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m8 : (x (-8) 0 && x (-8) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-8); simpa [Finset.sum_range_succ] using h
  have C_ex_0_1 : (x (1) 0 && x (1) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (1); simpa [Finset.sum_range_succ] using h
  have C_ex_0_10 : (x (10) 0 && x (10) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (10); simpa [Finset.sum_range_succ] using h
  have C_ex_0_2 : (x (2) 0 && x (2) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (2); simpa [Finset.sum_range_succ] using h
  have C_ex_0_3 : (x (3) 0 && x (3) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (3); simpa [Finset.sum_range_succ] using h
  have C_ex_0_4 : (x (4) 0 && x (4) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (4); simpa [Finset.sum_range_succ] using h
  have C_ex_0_5 : (x (5) 0 && x (5) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (5); simpa [Finset.sum_range_succ] using h
  have C_ex_0_6 : (x (6) 0 && x (6) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (6); simpa [Finset.sum_range_succ] using h
  have C_ex_0_7 : (x (7) 0 && x (7) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (7); simpa [Finset.sum_range_succ] using h
  have C_ex_0_8 : (x (8) 0 && x (8) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (8); simpa [Finset.sum_range_succ] using h
  have C_ex_0_9 : (x (9) 0 && x (9) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (9); simpa [Finset.sum_range_succ] using h
  have C_ex_1_m1 : (x (-1) 0 && x (-1) 6).toNat + (x (-2) 1 && x (-2) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (-1); simpa [Finset.sum_range_succ] using h
  have C_ex_1_m2 : (x (-2) 0 && x (-2) 6).toNat + (x (-3) 1 && x (-3) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (-2); simpa [Finset.sum_range_succ] using h
  have C_ex_1_m3 : (x (-3) 0 && x (-3) 6).toNat + (x (-4) 1 && x (-4) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (-3); simpa [Finset.sum_range_succ] using h
  have C_ex_1_m4 : (x (-4) 0 && x (-4) 6).toNat + (x (-5) 1 && x (-5) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (-4); simpa [Finset.sum_range_succ] using h
  have C_ex_1_m5 : (x (-5) 0 && x (-5) 6).toNat + (x (-6) 1 && x (-6) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (-5); simpa [Finset.sum_range_succ] using h
  have C_ex_1_0 : (x (0) 0 && x (0) 6).toNat + (x (-1) 1 && x (-1) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (0); simpa [Finset.sum_range_succ] using h
  have C_ex_1_1 : (x (1) 0 && x (1) 6).toNat + (x (0) 1 && x (0) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (1); simpa [Finset.sum_range_succ] using h
  have C_ex_1_10 : (x (10) 0 && x (10) 6).toNat + (x (9) 1 && x (9) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (10); simpa [Finset.sum_range_succ] using h
  have C_ex_1_2 : (x (2) 0 && x (2) 6).toNat + (x (1) 1 && x (1) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (2); simpa [Finset.sum_range_succ] using h
  have C_ex_1_3 : (x (3) 0 && x (3) 6).toNat + (x (2) 1 && x (2) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (3); simpa [Finset.sum_range_succ] using h
  have C_ex_1_4 : (x (4) 0 && x (4) 6).toNat + (x (3) 1 && x (3) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (4); simpa [Finset.sum_range_succ] using h
  have C_ex_1_5 : (x (5) 0 && x (5) 6).toNat + (x (4) 1 && x (4) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (5); simpa [Finset.sum_range_succ] using h
  have C_ex_1_6 : (x (6) 0 && x (6) 6).toNat + (x (5) 1 && x (5) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (6); simpa [Finset.sum_range_succ] using h
  have C_ex_1_7 : (x (7) 0 && x (7) 6).toNat + (x (6) 1 && x (6) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (7); simpa [Finset.sum_range_succ] using h
  have C_ex_1_8 : (x (8) 0 && x (8) 6).toNat + (x (7) 1 && x (7) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (8); simpa [Finset.sum_range_succ] using h
  have C_ex_1_9 : (x (9) 0 && x (9) 6).toNat + (x (8) 1 && x (8) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (9); simpa [Finset.sum_range_succ] using h
  have C_ex_2_m1 : (x (-1) 0 && x (-1) 4).toNat + (x (-2) 1 && x (-2) 5).toNat + (x (-3) 2 && x (-3) 6).toNat + (x (-4) 3 && x (-4) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (-1); simpa [Finset.sum_range_succ] using h
  have C_ex_2_m2 : (x (-2) 0 && x (-2) 4).toNat + (x (-3) 1 && x (-3) 5).toNat + (x (-4) 2 && x (-4) 6).toNat + (x (-5) 3 && x (-5) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (-2); simpa [Finset.sum_range_succ] using h
  have C_ex_2_m3 : (x (-3) 0 && x (-3) 4).toNat + (x (-4) 1 && x (-4) 5).toNat + (x (-5) 2 && x (-5) 6).toNat + (x (-6) 3 && x (-6) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (-3); simpa [Finset.sum_range_succ] using h
  have C_ex_2_0 : (x (0) 0 && x (0) 4).toNat + (x (-1) 1 && x (-1) 5).toNat + (x (-2) 2 && x (-2) 6).toNat + (x (-3) 3 && x (-3) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (0); simpa [Finset.sum_range_succ] using h
  have C_ex_2_1 : (x (1) 0 && x (1) 4).toNat + (x (0) 1 && x (0) 5).toNat + (x (-1) 2 && x (-1) 6).toNat + (x (-2) 3 && x (-2) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (1); simpa [Finset.sum_range_succ] using h
  have C_ex_2_10 : (x (10) 0 && x (10) 4).toNat + (x (9) 1 && x (9) 5).toNat + (x (8) 2 && x (8) 6).toNat + (x (7) 3 && x (7) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (10); simpa [Finset.sum_range_succ] using h
  have C_ex_2_2 : (x (2) 0 && x (2) 4).toNat + (x (1) 1 && x (1) 5).toNat + (x (0) 2 && x (0) 6).toNat + (x (-1) 3 && x (-1) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (2); simpa [Finset.sum_range_succ] using h
  have C_ex_2_3 : (x (3) 0 && x (3) 4).toNat + (x (2) 1 && x (2) 5).toNat + (x (1) 2 && x (1) 6).toNat + (x (0) 3 && x (0) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (3); simpa [Finset.sum_range_succ] using h
  have C_ex_2_4 : (x (4) 0 && x (4) 4).toNat + (x (3) 1 && x (3) 5).toNat + (x (2) 2 && x (2) 6).toNat + (x (1) 3 && x (1) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (4); simpa [Finset.sum_range_succ] using h
  have C_ex_2_5 : (x (5) 0 && x (5) 4).toNat + (x (4) 1 && x (4) 5).toNat + (x (3) 2 && x (3) 6).toNat + (x (2) 3 && x (2) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (5); simpa [Finset.sum_range_succ] using h
  have C_ex_2_6 : (x (6) 0 && x (6) 4).toNat + (x (5) 1 && x (5) 5).toNat + (x (4) 2 && x (4) 6).toNat + (x (3) 3 && x (3) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (6); simpa [Finset.sum_range_succ] using h
  have C_ex_2_7 : (x (7) 0 && x (7) 4).toNat + (x (6) 1 && x (6) 5).toNat + (x (5) 2 && x (5) 6).toNat + (x (4) 3 && x (4) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (7); simpa [Finset.sum_range_succ] using h
  have C_ex_2_8 : (x (8) 0 && x (8) 4).toNat + (x (7) 1 && x (7) 5).toNat + (x (6) 2 && x (6) 6).toNat + (x (5) 3 && x (5) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (8); simpa [Finset.sum_range_succ] using h
  have C_ex_2_9 : (x (9) 0 && x (9) 4).toNat + (x (8) 1 && x (8) 5).toNat + (x (7) 2 && x (7) 6).toNat + (x (6) 3 && x (6) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (9); simpa [Finset.sum_range_succ] using h
  have C_tight_m1 : ((!x (-1) 1 || x (-1) 7) && (!x (-1) 3 || x (-1) 7) && (!x (-1) 6 || x (-1) 0) && (!x (-1) 4 || x (-1) 0) && (!x (-1) 2 || x (-1) 6) && (!x (-1) 5 || x (-1) 1)) = true := htree (-1)
  have C_tight_m2 : ((!x (-2) 1 || x (-2) 7) && (!x (-2) 3 || x (-2) 7) && (!x (-2) 6 || x (-2) 0) && (!x (-2) 4 || x (-2) 0) && (!x (-2) 2 || x (-2) 6) && (!x (-2) 5 || x (-2) 1)) = true := htree (-2)
  have C_tight_m3 : ((!x (-3) 1 || x (-3) 7) && (!x (-3) 3 || x (-3) 7) && (!x (-3) 6 || x (-3) 0) && (!x (-3) 4 || x (-3) 0) && (!x (-3) 2 || x (-3) 6) && (!x (-3) 5 || x (-3) 1)) = true := htree (-3)
  have C_tight_m4 : ((!x (-4) 1 || x (-4) 7) && (!x (-4) 3 || x (-4) 7) && (!x (-4) 6 || x (-4) 0) && (!x (-4) 4 || x (-4) 0) && (!x (-4) 2 || x (-4) 6) && (!x (-4) 5 || x (-4) 1)) = true := htree (-4)
  have C_tight_m5 : ((!x (-5) 1 || x (-5) 7) && (!x (-5) 3 || x (-5) 7) && (!x (-5) 6 || x (-5) 0) && (!x (-5) 4 || x (-5) 0) && (!x (-5) 2 || x (-5) 6) && (!x (-5) 5 || x (-5) 1)) = true := htree (-5)
  have C_tight_m6 : ((!x (-6) 1 || x (-6) 7) && (!x (-6) 3 || x (-6) 7) && (!x (-6) 6 || x (-6) 0) && (!x (-6) 4 || x (-6) 0) && (!x (-6) 2 || x (-6) 6) && (!x (-6) 5 || x (-6) 1)) = true := htree (-6)
  have C_tight_0 : ((!x (0) 1 || x (0) 7) && (!x (0) 3 || x (0) 7) && (!x (0) 6 || x (0) 0) && (!x (0) 4 || x (0) 0) && (!x (0) 2 || x (0) 6) && (!x (0) 5 || x (0) 1)) = true := htree (0)
  have C_tight_1 : ((!x (1) 1 || x (1) 7) && (!x (1) 3 || x (1) 7) && (!x (1) 6 || x (1) 0) && (!x (1) 4 || x (1) 0) && (!x (1) 2 || x (1) 6) && (!x (1) 5 || x (1) 1)) = true := htree (1)
  have C_tight_2 : ((!x (2) 1 || x (2) 7) && (!x (2) 3 || x (2) 7) && (!x (2) 6 || x (2) 0) && (!x (2) 4 || x (2) 0) && (!x (2) 2 || x (2) 6) && (!x (2) 5 || x (2) 1)) = true := htree (2)
  have C_tight_3 : ((!x (3) 1 || x (3) 7) && (!x (3) 3 || x (3) 7) && (!x (3) 6 || x (3) 0) && (!x (3) 4 || x (3) 0) && (!x (3) 2 || x (3) 6) && (!x (3) 5 || x (3) 1)) = true := htree (3)
  have C_tight_4 : ((!x (4) 1 || x (4) 7) && (!x (4) 3 || x (4) 7) && (!x (4) 6 || x (4) 0) && (!x (4) 4 || x (4) 0) && (!x (4) 2 || x (4) 6) && (!x (4) 5 || x (4) 1)) = true := htree (4)
  have C_tight_6 : ((!x (6) 1 || x (6) 7) && (!x (6) 3 || x (6) 7) && (!x (6) 6 || x (6) 0) && (!x (6) 4 || x (6) 0) && (!x (6) 2 || x (6) 6) && (!x (6) 5 || x (6) 1)) = true := htree (6)
  have C_tight_7 : ((!x (7) 1 || x (7) 7) && (!x (7) 3 || x (7) 7) && (!x (7) 6 || x (7) 0) && (!x (7) 4 || x (7) 0) && (!x (7) 2 || x (7) 6) && (!x (7) 5 || x (7) 1)) = true := htree (7)
  have C_tight_8 : ((!x (8) 1 || x (8) 7) && (!x (8) 3 || x (8) 7) && (!x (8) 6 || x (8) 0) && (!x (8) 4 || x (8) 0) && (!x (8) 2 || x (8) 6) && (!x (8) 5 || x (8) 1)) = true := htree (8)
  have C_tight_9 : ((!x (9) 1 || x (9) 7) && (!x (9) 3 || x (9) 7) && (!x (9) 6 || x (9) 0) && (!x (9) 4 || x (9) 0) && (!x (9) 2 || x (9) 6) && (!x (9) 5 || x (9) 1)) = true := htree (9)
  have s1 : x (0) 0 = true := by
    have h := C_tight_0
    rw [h_0_1, h_0_3, h_0_6] at h
    revert h
    generalize x (0) 0 = u_0_0
    generalize x (0) 2 = u_0_2
    generalize x (0) 4 = u_0_4
    generalize x (0) 5 = u_0_5
    generalize x (0) 7 = u_0_7
    revert u_0_0 u_0_2 u_0_4 u_0_5 u_0_7
    decide
  have s2 : x (0) 5 = false := by
    have h := C_tight_0
    rw [s1, h_0_1, h_0_3, h_0_6] at h
    revert h
    generalize x (0) 2 = u_0_2
    generalize x (0) 4 = u_0_4
    generalize x (0) 5 = u_0_5
    generalize x (0) 7 = u_0_7
    revert u_0_2 u_0_4 u_0_5 u_0_7
    decide
  have s3 : x (0) 7 = true := by
    have h := C_tight_0
    rw [s1, h_0_1, h_0_3, s2, h_0_6] at h
    revert h
    generalize x (0) 2 = u_0_2
    generalize x (0) 4 = u_0_4
    generalize x (0) 7 = u_0_7
    revert u_0_2 u_0_4 u_0_7
    decide
  have s4 : x (-8) 0 = true := by
    have h := C_ex_0_m8
    revert h
    generalize x (-8) 0 = u_m8_0
    generalize x (-8) 7 = u_m8_7
    revert u_m8_0 u_m8_7
    decide
  have s5 : x (-8) 7 = true := by
    have h := C_ex_0_m8
    rw [s4] at h
    revert h
    generalize x (-8) 7 = u_m8_7
    revert u_m8_7
    decide
  have s6 : x (-7) 0 = true := by
    have h := C_ex_0_m7
    revert h
    generalize x (-7) 0 = u_m7_0
    generalize x (-7) 7 = u_m7_7
    revert u_m7_0 u_m7_7
    decide
  have s7 : x (-7) 7 = true := by
    have h := C_ex_0_m7
    rw [s6] at h
    revert h
    generalize x (-7) 7 = u_m7_7
    revert u_m7_7
    decide
  have s8 : x (-6) 0 = true := by
    have h := C_ex_0_m6
    revert h
    generalize x (-6) 0 = u_m6_0
    generalize x (-6) 7 = u_m6_7
    revert u_m6_0 u_m6_7
    decide
  have s9 : x (-6) 7 = true := by
    have h := C_ex_0_m6
    rw [s8] at h
    revert h
    generalize x (-6) 7 = u_m6_7
    revert u_m6_7
    decide
  have s10 : x (-5) 0 = true := by
    have h := C_ex_0_m5
    revert h
    generalize x (-5) 0 = u_m5_0
    generalize x (-5) 7 = u_m5_7
    revert u_m5_0 u_m5_7
    decide
  have s11 : x (-5) 7 = true := by
    have h := C_ex_0_m5
    rw [s10] at h
    revert h
    generalize x (-5) 7 = u_m5_7
    revert u_m5_7
    decide
  have s12 : x (-4) 0 = true := by
    have h := C_ex_0_m4
    revert h
    generalize x (-4) 0 = u_m4_0
    generalize x (-4) 7 = u_m4_7
    revert u_m4_0 u_m4_7
    decide
  have s13 : x (-4) 7 = true := by
    have h := C_ex_0_m4
    rw [s12] at h
    revert h
    generalize x (-4) 7 = u_m4_7
    revert u_m4_7
    decide
  have s14 : x (-3) 0 = true := by
    have h := C_ex_0_m3
    revert h
    generalize x (-3) 0 = u_m3_0
    generalize x (-3) 7 = u_m3_7
    revert u_m3_0 u_m3_7
    decide
  have s15 : x (-3) 7 = true := by
    have h := C_ex_0_m3
    rw [s14] at h
    revert h
    generalize x (-3) 7 = u_m3_7
    revert u_m3_7
    decide
  have s16 : x (-2) 0 = true := by
    have h := C_ex_0_m2
    revert h
    generalize x (-2) 0 = u_m2_0
    generalize x (-2) 7 = u_m2_7
    revert u_m2_0 u_m2_7
    decide
  have s17 : x (-2) 7 = true := by
    have h := C_ex_0_m2
    rw [s16] at h
    revert h
    generalize x (-2) 7 = u_m2_7
    revert u_m2_7
    decide
  have s18 : x (-1) 0 = true := by
    have h := C_ex_0_m1
    revert h
    generalize x (-1) 0 = u_m1_0
    generalize x (-1) 7 = u_m1_7
    revert u_m1_0 u_m1_7
    decide
  have s19 : x (-1) 7 = true := by
    have h := C_ex_0_m1
    rw [s18] at h
    revert h
    generalize x (-1) 7 = u_m1_7
    revert u_m1_7
    decide
  have s20 : x (1) 0 = true := by
    have h := C_ex_0_1
    revert h
    generalize x (1) 0 = u_1_0
    generalize x (1) 7 = u_1_7
    revert u_1_0 u_1_7
    decide
  have s21 : x (1) 7 = true := by
    have h := C_ex_0_1
    rw [s20] at h
    revert h
    generalize x (1) 7 = u_1_7
    revert u_1_7
    decide
  have s22 : x (2) 0 = true := by
    have h := C_ex_0_2
    revert h
    generalize x (2) 0 = u_2_0
    generalize x (2) 7 = u_2_7
    revert u_2_0 u_2_7
    decide
  have s23 : x (2) 7 = true := by
    have h := C_ex_0_2
    rw [s22] at h
    revert h
    generalize x (2) 7 = u_2_7
    revert u_2_7
    decide
  have s24 : x (3) 0 = true := by
    have h := C_ex_0_3
    revert h
    generalize x (3) 0 = u_3_0
    generalize x (3) 7 = u_3_7
    revert u_3_0 u_3_7
    decide
  have s25 : x (3) 7 = true := by
    have h := C_ex_0_3
    rw [s24] at h
    revert h
    generalize x (3) 7 = u_3_7
    revert u_3_7
    decide
  have s26 : x (4) 0 = true := by
    have h := C_ex_0_4
    revert h
    generalize x (4) 0 = u_4_0
    generalize x (4) 7 = u_4_7
    revert u_4_0 u_4_7
    decide
  have s27 : x (4) 7 = true := by
    have h := C_ex_0_4
    rw [s26] at h
    revert h
    generalize x (4) 7 = u_4_7
    revert u_4_7
    decide
  have s28 : x (5) 0 = true := by
    have h := C_ex_0_5
    revert h
    generalize x (5) 0 = u_5_0
    generalize x (5) 7 = u_5_7
    revert u_5_0 u_5_7
    decide
  have s29 : x (5) 7 = true := by
    have h := C_ex_0_5
    rw [s28] at h
    revert h
    generalize x (5) 7 = u_5_7
    revert u_5_7
    decide
  have s30 : x (6) 0 = true := by
    have h := C_ex_0_6
    revert h
    generalize x (6) 0 = u_6_0
    generalize x (6) 7 = u_6_7
    revert u_6_0 u_6_7
    decide
  have s31 : x (6) 7 = true := by
    have h := C_ex_0_6
    rw [s30] at h
    revert h
    generalize x (6) 7 = u_6_7
    revert u_6_7
    decide
  have s32 : x (7) 0 = true := by
    have h := C_ex_0_7
    revert h
    generalize x (7) 0 = u_7_0
    generalize x (7) 7 = u_7_7
    revert u_7_0 u_7_7
    decide
  have s33 : x (7) 7 = true := by
    have h := C_ex_0_7
    rw [s32] at h
    revert h
    generalize x (7) 7 = u_7_7
    revert u_7_7
    decide
  have s34 : x (8) 0 = true := by
    have h := C_ex_0_8
    revert h
    generalize x (8) 0 = u_8_0
    generalize x (8) 7 = u_8_7
    revert u_8_0 u_8_7
    decide
  have s35 : x (8) 7 = true := by
    have h := C_ex_0_8
    rw [s34] at h
    revert h
    generalize x (8) 7 = u_8_7
    revert u_8_7
    decide
  have s36 : x (9) 0 = true := by
    have h := C_ex_0_9
    revert h
    generalize x (9) 0 = u_9_0
    generalize x (9) 7 = u_9_7
    revert u_9_0 u_9_7
    decide
  have s37 : x (9) 7 = true := by
    have h := C_ex_0_9
    rw [s36] at h
    revert h
    generalize x (9) 7 = u_9_7
    revert u_9_7
    decide
  have s38 : x (10) 0 = true := by
    have h := C_ex_0_10
    revert h
    generalize x (10) 0 = u_10_0
    generalize x (10) 7 = u_10_7
    revert u_10_0 u_10_7
    decide
  have s39 : x (10) 7 = true := by
    have h := C_ex_0_10
    rw [s38] at h
    revert h
    generalize x (10) 7 = u_10_7
    revert u_10_7
    decide
  have s40 : x (-1) 1 = false := by
    have h := C_ex_1_0
    rw [s1, h_0_6, s19] at h
    revert h
    generalize x (-1) 1 = u_m1_1
    revert u_m1_1
    decide
  have s41 : x (1) 6 = true := by
    have h := C_ex_1_1
    rw [s20, h_0_1, s3] at h
    revert h
    generalize x (1) 6 = u_1_6
    revert u_1_6
    decide
  have s42 : x (3) 4 = false := by
    have h := C_ex_2_3
    rw [s24, s41, h_0_3, s3] at h
    revert h
    generalize x (3) 4 = u_3_4
    generalize x (2) 1 = u_2_1
    generalize x (2) 5 = u_2_5
    generalize x (1) 2 = u_1_2
    revert u_3_4 u_2_1 u_2_5 u_1_2
    decide
  have s43 : x (1) 2 = false := by
    have h := C_ex_2_3
    rw [s24, s42, s41, h_0_3, s3] at h
    revert h
    generalize x (2) 1 = u_2_1
    generalize x (2) 5 = u_2_5
    generalize x (1) 2 = u_1_2
    revert u_2_1 u_2_5 u_1_2
    decide
  have s44 : x (-2) 2 = true := by
    have h := C_cov_5_0
    rw [s1, s2, s40, s17] at h
    revert h
    generalize x (-1) 6 = u_m1_6
    generalize x (-2) 2 = u_m2_2
    revert u_m1_6 u_m2_2
    decide
  have s45 : x (-2) 6 = true := by
    have h := C_tight_m2
    rw [s16, s44, s17] at h
    revert h
    generalize x (-2) 1 = u_m2_1
    generalize x (-2) 3 = u_m2_3
    generalize x (-2) 4 = u_m2_4
    generalize x (-2) 5 = u_m2_5
    generalize x (-2) 6 = u_m2_6
    revert u_m2_1 u_m2_3 u_m2_4 u_m2_5 u_m2_6
    decide
  have s46 : x (-1) 5 = false := by
    have h := C_tight_m1
    rw [s18, s40, s19] at h
    revert h
    generalize x (-1) 2 = u_m1_2
    generalize x (-1) 3 = u_m1_3
    generalize x (-1) 4 = u_m1_4
    generalize x (-1) 5 = u_m1_5
    generalize x (-1) 6 = u_m1_6
    revert u_m1_2 u_m1_3 u_m1_4 u_m1_5 u_m1_6
    decide
  have s47 : x (-3) 1 = false := by
    have h := C_ex_1_m2
    rw [s16, s45, s15] at h
    revert h
    generalize x (-3) 1 = u_m3_1
    revert u_m3_1
    decide
  have s48 : x (0) 4 = false := by
    have h := C_ex_2_0
    rw [s1, s40, s46, s44, s45, s15] at h
    revert h
    generalize x (0) 4 = u_0_4
    generalize x (-3) 3 = u_m3_3
    revert u_0_4 u_m3_3
    decide
  have s49 : x (-3) 3 = false := by
    have h := C_ex_2_0
    rw [s1, s48, s40, s46, s44, s45, s15] at h
    revert h
    generalize x (-3) 3 = u_m3_3
    revert u_m3_3
    decide
  have s50 : x (-3) 5 = false := by
    have h := C_tight_m3
    rw [s14, s47, s49, s15] at h
    revert h
    generalize x (-3) 2 = u_m3_2
    generalize x (-3) 4 = u_m3_4
    generalize x (-3) 5 = u_m3_5
    generalize x (-3) 6 = u_m3_6
    revert u_m3_2 u_m3_4 u_m3_5 u_m3_6
    decide
  cases c51 : x (-3) 2
  · have s52 : x (-2) 1 = true := by
      have h := C_cov_5_m1
      rw [s18, s46, s45, c51, s15] at h
      revert h
      generalize x (-2) 1 = u_m2_1
      revert u_m2_1
      decide
    have s53 : x (-1) 6 = false := by
      have h := C_ex_1_m1
      rw [s18, s52, s17] at h
      revert h
      generalize x (-1) 6 = u_m1_6
      revert u_m1_6
      decide
    have s54 : x (-1) 2 = false := by
      have h := C_tight_m1
      rw [s18, s40, s46, s53, s19] at h
      revert h
      generalize x (-1) 2 = u_m1_2
      generalize x (-1) 3 = u_m1_3
      generalize x (-1) 4 = u_m1_4
      revert u_m1_2 u_m1_3 u_m1_4
      decide
    have s55 : x (1) 5 = true := by
      have h := C_cov_5_1
      rw [s20, h_0_1, h_0_6, s54, s19] at h
      revert h
      generalize x (1) 5 = u_1_5
      revert u_1_5
      decide
    have s56 : x (1) 1 = true := by
      have h := C_tight_1
      rw [s20, s43, s55, s41, s21] at h
      revert h
      generalize x (1) 1 = u_1_1
      generalize x (1) 3 = u_1_3
      generalize x (1) 4 = u_1_4
      revert u_1_1 u_1_3 u_1_4
      decide
    have s57 : x (2) 6 = false := by
      have h := C_ex_1_2
      rw [s22, s56, s21] at h
      revert h
      generalize x (2) 6 = u_2_6
      revert u_2_6
      decide
    have s58 : x (2) 4 = false := by
      have h := C_ex_2_2
      rw [s22, s56, s55, h_0_6, s19] at h
      revert h
      generalize x (2) 4 = u_2_4
      generalize x (0) 2 = u_0_2
      generalize x (-1) 3 = u_m1_3
      revert u_2_4 u_0_2 u_m1_3
      decide
    have s59 : x (0) 2 = false := by
      have h := C_ex_2_2
      rw [s22, s58, s56, s55, h_0_6, s19] at h
      revert h
      generalize x (0) 2 = u_0_2
      generalize x (-1) 3 = u_m1_3
      revert u_0_2 u_m1_3
      decide
    have s60 : x (-1) 3 = false := by
      have h := C_ex_2_2
      rw [s22, s58, s56, s55, s59, h_0_6, s19] at h
      revert h
      generalize x (-1) 3 = u_m1_3
      revert u_m1_3
      decide
    have s61 : x (3) 5 = true := by
      have h := C_cov_5_3
      rw [s24, s57, s43, s21] at h
      revert h
      generalize x (3) 5 = u_3_5
      generalize x (2) 1 = u_2_1
      revert u_3_5 u_2_1
      decide
    have s62 : x (2) 2 = false := by
      have h := C_tight_2
      rw [s22, s58, s57, s23] at h
      revert h
      generalize x (2) 1 = u_2_1
      generalize x (2) 2 = u_2_2
      generalize x (2) 3 = u_2_3
      generalize x (2) 5 = u_2_5
      revert u_2_1 u_2_2 u_2_3 u_2_5
      decide
    have s63 : x (3) 1 = true := by
      have h := C_tight_3
      rw [s24, s42, s61, s25] at h
      revert h
      generalize x (3) 1 = u_3_1
      generalize x (3) 2 = u_3_2
      generalize x (3) 3 = u_3_3
      generalize x (3) 6 = u_3_6
      revert u_3_1 u_3_2 u_3_3 u_3_6
      decide
    have s64 : x (4) 6 = false := by
      have h := C_ex_1_4
      rw [s26, s63, s25] at h
      revert h
      generalize x (4) 6 = u_4_6
      revert u_4_6
      decide
    have s65 : x (4) 4 = false := by
      have h := C_ex_2_4
      rw [s26, s63, s61, s62, s57, s21] at h
      revert h
      generalize x (4) 4 = u_4_4
      generalize x (1) 3 = u_1_3
      revert u_4_4 u_1_3
      decide
    have s66 : x (1) 3 = false := by
      have h := C_ex_2_4
      rw [s26, s65, s63, s61, s62, s57, s21] at h
      revert h
      generalize x (1) 3 = u_1_3
      revert u_1_3
      decide
    have s67 : x (-2) 4 = true := by
      have h := C_cov_2_2
      rw [s22, s62, s56, s66, s59, s48, s60, s46, s45, s50, s15] at h
      revert h
      generalize x (-2) 4 = u_m2_4
      revert u_m2_4
      decide
    have s68 : x (4) 3 = true := by
      have h := C_cov_3_4
      rw [s26, s63, s42, s62, s66, s41, s48, s3] at h
      revert h
      generalize x (4) 3 = u_4_3
      generalize x (2) 5 = u_2_5
      revert u_4_3 u_2_5
      decide
    have s69 : x (4) 2 = false := by
      have h := C_tight_4
      rw [s26, s68, s65, s64, s27] at h
      revert h
      generalize x (4) 1 = u_4_1
      generalize x (4) 2 = u_4_2
      generalize x (4) 5 = u_4_5
      revert u_4_1 u_4_2 u_4_5
      decide
    have s70 : x (-5) 3 = false := by
      have h := C_ex_2_m2
      rw [s16, s67, s47, s50, s11] at h
      revert h
      generalize x (-4) 2 = u_m4_2
      generalize x (-4) 6 = u_m4_6
      generalize x (-5) 3 = u_m5_3
      revert u_m4_2 u_m4_6 u_m5_3
      decide
    have s71 : x (7) 4 = false := by
      have h := C_ex_2_7
      rw [s32, s68, s27] at h
      revert h
      generalize x (7) 4 = u_7_4
      generalize x (6) 1 = u_6_1
      generalize x (6) 5 = u_6_5
      generalize x (5) 2 = u_5_2
      generalize x (5) 6 = u_5_6
      revert u_7_4 u_6_1 u_6_5 u_5_2 u_5_6
      decide
    have s72 : x (3) 3 = true := by
      have h := C_cov_2_4
      rw [s26, s69, s63, s62, s58, s66, s55, s48, h_0_6, s46, s19] at h
      revert h
      generalize x (3) 3 = u_3_3
      revert u_3_3
      decide
    have s73 : x (6) 4 = false := by
      have h := C_ex_2_6
      rw [s30, s69, s64, s72, s25] at h
      revert h
      generalize x (6) 4 = u_6_4
      generalize x (5) 1 = u_5_1
      generalize x (5) 5 = u_5_5
      revert u_6_4 u_5_1 u_5_5
      decide
    cases c74 : x (6) 1
    · have s75 : x (6) 5 = false := by
        have h := C_tight_6
        rw [s30, c74, s73, s31] at h
        revert h
        generalize x (6) 2 = u_6_2
        generalize x (6) 3 = u_6_3
        generalize x (6) 5 = u_6_5
        generalize x (6) 6 = u_6_6
        revert u_6_2 u_6_3 u_6_5 u_6_6
        decide
      have s76 : x (7) 6 = true := by
        have h := C_ex_1_7
        rw [s32, c74, s31] at h
        revert h
        generalize x (7) 6 = u_7_6
        revert u_7_6
        decide
      have s77 : x (5) 1 = true := by
        have h := C_cov_5_6
        rw [s30, s75, s69, s27] at h
        revert h
        generalize x (5) 1 = u_5_1
        generalize x (5) 6 = u_5_6
        revert u_5_1 u_5_6
        decide
      have s78 : x (5) 6 = true := by
        have h := C_cov_5_6
        rw [s30, s75, s77, s69, s27] at h
        revert h
        generalize x (5) 6 = u_5_6
        revert u_5_6
        decide
      have s79 : x (4) 1 = false := by
        have h := C_ex_1_5
        rw [s28, s78, s27] at h
        revert h
        generalize x (4) 1 = u_4_1
        revert u_4_1
        decide
      have s80 : x (6) 6 = false := by
        have h := C_ex_1_6
        rw [s30, s77, s29] at h
        revert h
        generalize x (6) 6 = u_6_6
        revert u_6_6
        decide
      have s81 : x (5) 5 = false := by
        have h := C_ex_2_6
        rw [s30, s73, s77, s69, s64, s72, s25] at h
        revert h
        generalize x (5) 5 = u_5_5
        revert u_5_5
        decide
      have s82 : x (5) 2 = false := by
        have h := C_ex_2_7
        rw [s32, s71, c74, s75, s78, s68, s27] at h
        revert h
        generalize x (5) 2 = u_5_2
        revert u_5_2
        decide
      have s83 : x (7) 3 = true := by
        have h := C_cov_3_7
        rw [s32, c74, s73, s82, s81, s68, s64, s42, s25] at h
        revert h
        generalize x (7) 3 = u_7_3
        revert u_7_3
        decide
      have s84 : x (3) 2 = true := by
        have h := C_cov_5_5
        rw [s28, s81, s79, s64, s25] at h
        revert h
        generalize x (3) 2 = u_3_2
        revert u_3_2
        decide
      have s85 : x (7) 5 = true := by
        have h := C_cov_5_7
        rw [s32, c74, s80, s82, s29] at h
        revert h
        generalize x (7) 5 = u_7_5
        revert u_7_5
        decide
      have s86 : x (3) 6 = true := by
        have h := C_tight_3
        rw [s24, s63, s84, s72, s42, s61, s25] at h
        revert h
        generalize x (3) 6 = u_3_6
        revert u_3_6
        decide
      have s87 : x (4) 5 = false := by
        have h := C_tight_4
        rw [s26, s79, s69, s68, s65, s64, s27] at h
        revert h
        generalize x (4) 5 = u_4_5
        revert u_4_5
        decide
      have s88 : x (6) 2 = false := by
        have h := C_tight_6
        rw [s30, c74, s73, s75, s80, s31] at h
        revert h
        generalize x (6) 2 = u_6_2
        generalize x (6) 3 = u_6_3
        revert u_6_2 u_6_3
        decide
      have s89 : x (7) 1 = true := by
        have h := C_tight_7
        rw [s32, s83, s71, s85, s76, s33] at h
        revert h
        generalize x (7) 1 = u_7_1
        generalize x (7) 2 = u_7_2
        revert u_7_1 u_7_2
        decide
      have s90 : x (2) 1 = false := by
        have h := C_ex_1_3
        rw [s24, s86, s23] at h
        revert h
        generalize x (2) 1 = u_2_1
        revert u_2_1
        decide
      have s91 : x (8) 6 = false := by
        have h := C_ex_1_8
        rw [s34, s89, s33] at h
        revert h
        generalize x (8) 6 = u_8_6
        revert u_8_6
        decide
      have s92 : x (5) 4 = false := by
        have h := C_ex_2_5
        rw [s28, s79, s87, s84, s86, s23] at h
        revert h
        generalize x (5) 4 = u_5_4
        generalize x (2) 3 = u_2_3
        revert u_5_4 u_2_3
        decide
      have s93 : x (2) 3 = false := by
        have h := C_ex_2_5
        rw [s28, s92, s79, s87, s84, s86, s23] at h
        revert h
        generalize x (2) 3 = u_2_3
        revert u_2_3
        decide
      have s94 : x (8) 4 = false := by
        have h := C_ex_2_8
        rw [s34, s89, s85, s88, s80, s29] at h
        revert h
        generalize x (8) 4 = u_8_4
        generalize x (5) 3 = u_5_3
        revert u_8_4 u_5_3
        decide
      have s95 : x (5) 3 = false := by
        have h := C_ex_2_8
        rw [s34, s94, s89, s85, s88, s80, s29] at h
        revert h
        generalize x (5) 3 = u_5_3
        revert u_5_3
        decide
      have s96 : x (10) 4 = false := by
        have h := C_ex_2_10
        rw [s38, s91, s83, s33] at h
        revert h
        generalize x (10) 4 = u_10_4
        generalize x (9) 1 = u_9_1
        generalize x (9) 5 = u_9_5
        generalize x (8) 2 = u_8_2
        revert u_10_4 u_9_1 u_9_5 u_8_2
        decide
      have s97 : x (1) 4 = true := by
        have h := C_cov_2_5
        rw [s28, s82, s79, s68, s84, s42, s93, s41, s2, s3] at h
        revert h
        generalize x (2) 5 = u_2_5
        generalize x (1) 4 = u_1_4
        revert u_2_5 u_1_4
        decide
      have s98 : x (8) 3 = true := by
        have h := C_cov_3_8
        rw [s34, s89, s71, s88, s75, s95, s78, s65, s27] at h
        revert h
        generalize x (8) 3 = u_8_3
        revert u_8_3
        decide
      have s99 : x (2) 5 = false := by
        have h := C_tight_2
        rw [s22, s90, s62, s93, s58, s57, s23] at h
        revert h
        generalize x (2) 5 = u_2_5
        revert u_2_5
        decide
      have s100 : x (8) 2 = false := by
        have h := C_tight_8
        rw [s34, s98, s94, s91, s35] at h
        revert h
        generalize x (8) 1 = u_8_1
        generalize x (8) 2 = u_8_2
        generalize x (8) 5 = u_8_5
        revert u_8_1 u_8_2 u_8_5
        decide
      have s101 : x (-2) 3 = false := by
        have h := C_ex_2_1
        rw [s20, s97, h_0_1, s2, s54, s53, s17] at h
        revert h
        generalize x (-2) 3 = u_m2_3
        revert u_m2_3
        decide
      have s102 : x (7) 2 = true := by
        have h := C_cov_2_7
        rw [s32, c74, s82, s92, s68, s87, s42, s86, s99, s23] at h
        revert h
        generalize x (7) 2 = u_7_2
        generalize x (6) 3 = u_6_3
        revert u_7_2 u_6_3
        decide
      have s103 : x (-3) 4 = true := by
        have h := C_cov_3_1
        rw [s20, s66, h_0_1, s48, s54, s46, s101, s45, s15] at h
        revert h
        generalize x (-3) 4 = u_m3_4
        revert u_m3_4
        decide
      have s104 : x (-6) 3 = false := by
        have h := C_ex_2_m3
        rw [s14, s103, s9] at h
        revert h
        generalize x (-4) 1 = u_m4_1
        generalize x (-4) 5 = u_m4_5
        generalize x (-5) 2 = u_m5_2
        generalize x (-5) 6 = u_m5_6
        generalize x (-6) 3 = u_m6_3
        revert u_m4_1 u_m4_5 u_m5_2 u_m5_6 u_m6_3
        decide
      have s105 : x (9) 4 = false := by
        have h := C_ex_2_9
        rw [s36, s102, s76, s31] at h
        revert h
        generalize x (9) 4 = u_9_4
        generalize x (8) 1 = u_8_1
        generalize x (8) 5 = u_8_5
        generalize x (6) 3 = u_6_3
        revert u_9_4 u_8_1 u_8_5 u_6_3
        decide
      have s106 : x (6) 3 = false := by
        have h := C_ex_2_9
        rw [s36, s105, s102, s76, s31] at h
        revert h
        generalize x (8) 1 = u_8_1
        generalize x (8) 5 = u_8_5
        generalize x (6) 3 = u_6_3
        revert u_8_1 u_8_5 u_6_3
        decide
      cases c107 : x (-6) 1
      · have s108 : x (-6) 5 = false := by
          have h := C_tight_m6
          rw [s8, c107, s104, s9] at h
          revert h
          generalize x (-6) 2 = u_m6_2
          generalize x (-6) 4 = u_m6_4
          generalize x (-6) 5 = u_m6_5
          generalize x (-6) 6 = u_m6_6
          revert u_m6_2 u_m6_4 u_m6_5 u_m6_6
          decide
        have s109 : x (-5) 6 = true := by
          have h := C_ex_1_m5
          rw [s10, c107, s9] at h
          revert h
          generalize x (-5) 6 = u_m5_6
          revert u_m5_6
          decide
        have s110 : x (-5) 2 = false := by
          have h := C_ex_2_m3
          rw [s14, s103, s109, s104, s9] at h
          revert h
          generalize x (-4) 1 = u_m4_1
          generalize x (-4) 5 = u_m4_5
          generalize x (-5) 2 = u_m5_2
          revert u_m4_1 u_m4_5 u_m5_2
          decide
        have s111 : x (-4) 1 = true := by
          have h := C_cov_5_m3
          rw [s14, s50, s110, s11] at h
          revert h
          generalize x (-4) 1 = u_m4_1
          generalize x (-4) 6 = u_m4_6
          revert u_m4_1 u_m4_6
          decide
        have s112 : x (-4) 6 = true := by
          have h := C_cov_5_m3
          rw [s14, s50, s111, s110, s11] at h
          revert h
          generalize x (-4) 6 = u_m4_6
          revert u_m4_6
          decide
        have s113 : x (-5) 1 = false := by
          have h := C_ex_1_m4
          rw [s12, s112, s11] at h
          revert h
          generalize x (-5) 1 = u_m5_1
          revert u_m5_1
          decide
        have s114 : x (-3) 6 = false := by
          have h := C_ex_1_m3
          rw [s14, s111, s13] at h
          revert h
          generalize x (-3) 6 = u_m3_6
          revert u_m3_6
          decide
        have s115 : x (-4) 5 = false := by
          have h := C_ex_2_m3
          rw [s14, s103, s111, s110, s109, s104, s9] at h
          revert h
          generalize x (-4) 5 = u_m4_5
          revert u_m4_5
          decide
        have s116 : x (-4) 2 = false := by
          have h := C_ex_2_m2
          rw [s16, s67, s47, s50, s112, s70, s11] at h
          revert h
          generalize x (-4) 2 = u_m4_2
          revert u_m4_2
          decide
        have s117 : x (-5) 4 = true := by
          have h := C_cov_2_m1
          rw [s18, s54, s52, s101, c51, s103, s115, s109, s108, s9] at h
          revert h
          generalize x (-4) 3 = u_m4_3
          generalize x (-5) 4 = u_m5_4
          revert u_m4_3 u_m5_4
          decide
        have h := C_cov_2_1
        rw [s20, s43, h_0_1, h_0_3, s54, s101, s103, s114, s115, s13] at h
        revert h
        generalize x (-1) 4 = u_m1_4
        generalize x (-2) 5 = u_m2_5
        revert u_m1_4 u_m2_5
        decide
      · have s118 : x (-5) 6 = false := by
          have h := C_ex_1_m5
          rw [s10, c107, s9] at h
          revert h
          generalize x (-5) 6 = u_m5_6
          revert u_m5_6
          decide
        have s119 : x (-5) 2 = false := by
          have h := C_tight_m5
          rw [s10, s70, s118, s11] at h
          revert h
          generalize x (-5) 1 = u_m5_1
          generalize x (-5) 2 = u_m5_2
          generalize x (-5) 4 = u_m5_4
          generalize x (-5) 5 = u_m5_5
          revert u_m5_1 u_m5_2 u_m5_4 u_m5_5
          decide
        have s120 : x (-4) 1 = true := by
          have h := C_cov_5_m3
          rw [s14, s50, s119, s11] at h
          revert h
          generalize x (-4) 1 = u_m4_1
          generalize x (-4) 6 = u_m4_6
          revert u_m4_1 u_m4_6
          decide
        have s121 : x (-4) 6 = true := by
          have h := C_cov_5_m3
          rw [s14, s50, s120, s119, s11] at h
          revert h
          generalize x (-4) 6 = u_m4_6
          revert u_m4_6
          decide
        have s122 : x (-5) 1 = false := by
          have h := C_ex_1_m4
          rw [s12, s121, s11] at h
          revert h
          generalize x (-5) 1 = u_m5_1
          revert u_m5_1
          decide
        have s123 : x (-3) 6 = false := by
          have h := C_ex_1_m3
          rw [s14, s120, s13] at h
          revert h
          generalize x (-3) 6 = u_m3_6
          revert u_m3_6
          decide
        have s124 : x (-4) 5 = false := by
          have h := C_ex_2_m3
          rw [s14, s103, s120, s119, s118, s104, s9] at h
          revert h
          generalize x (-4) 5 = u_m4_5
          revert u_m4_5
          decide
        have s125 : x (-4) 2 = false := by
          have h := C_ex_2_m2
          rw [s16, s67, s47, s50, s121, s70, s11] at h
          revert h
          generalize x (-4) 2 = u_m4_2
          revert u_m4_2
          decide
        have s126 : x (-6) 6 = true := by
          have h := C_cov_1_0
          rw [s1, h_0_1, s40, s54, s44, s101, s49, s103, s124, s118, s9] at h
          revert h
          generalize x (-4) 4 = u_m4_4
          generalize x (-5) 5 = u_m5_5
          generalize x (-6) 6 = u_m6_6
          revert u_m4_4 u_m5_5 u_m6_6
          decide
        have s127 : x (-6) 5 = true := by
          have h := C_cov_2_m1
          rw [s18, s54, s52, s101, c51, s103, s124, s118, s9] at h
          revert h
          generalize x (-4) 3 = u_m4_3
          generalize x (-5) 4 = u_m5_4
          generalize x (-6) 5 = u_m6_5
          revert u_m4_3 u_m5_4 u_m6_5
          decide
        have h := C_cov_2_1
        rw [s20, s43, h_0_1, h_0_3, s54, s101, s103, s123, s124, s13] at h
        revert h
        generalize x (-1) 4 = u_m1_4
        generalize x (-2) 5 = u_m2_5
        revert u_m1_4 u_m2_5
        decide
    · have s128 : x (7) 6 = false := by
        have h := C_ex_1_7
        rw [s32, c74, s31] at h
        revert h
        generalize x (7) 6 = u_7_6
        revert u_7_6
        decide
      have s129 : x (6) 5 = false := by
        have h := C_ex_2_7
        rw [s32, s71, c74, s68, s27] at h
        revert h
        generalize x (6) 5 = u_6_5
        generalize x (5) 2 = u_5_2
        generalize x (5) 6 = u_5_6
        revert u_6_5 u_5_2 u_5_6
        decide
      have s130 : x (5) 1 = true := by
        have h := C_cov_5_6
        rw [s30, s129, s69, s27] at h
        revert h
        generalize x (5) 1 = u_5_1
        generalize x (5) 6 = u_5_6
        revert u_5_1 u_5_6
        decide
      have s131 : x (5) 6 = true := by
        have h := C_cov_5_6
        rw [s30, s129, s130, s69, s27] at h
        revert h
        generalize x (5) 6 = u_5_6
        revert u_5_6
        decide
      have s132 : x (7) 2 = false := by
        have h := C_tight_7
        rw [s32, s71, s128, s33] at h
        revert h
        generalize x (7) 1 = u_7_1
        generalize x (7) 2 = u_7_2
        generalize x (7) 3 = u_7_3
        generalize x (7) 5 = u_7_5
        revert u_7_1 u_7_2 u_7_3 u_7_5
        decide
      have s133 : x (4) 1 = false := by
        have h := C_ex_1_5
        rw [s28, s131, s27] at h
        revert h
        generalize x (4) 1 = u_4_1
        revert u_4_1
        decide
      have s134 : x (6) 6 = false := by
        have h := C_ex_1_6
        rw [s30, s130, s29] at h
        revert h
        generalize x (6) 6 = u_6_6
        revert u_6_6
        decide
      have s135 : x (5) 5 = false := by
        have h := C_ex_2_6
        rw [s30, s73, s130, s69, s64, s72, s25] at h
        revert h
        generalize x (5) 5 = u_5_5
        revert u_5_5
        decide
      have s136 : x (5) 2 = false := by
        have h := C_ex_2_7
        rw [s32, s71, c74, s129, s131, s68, s27] at h
        revert h
        generalize x (5) 2 = u_5_2
        revert u_5_2
        decide
      have s137 : x (7) 3 = true := by
        have h := C_cov_3_7
        rw [s32, c74, s73, s136, s135, s68, s64, s42, s25] at h
        revert h
        generalize x (7) 3 = u_7_3
        revert u_7_3
        decide
      have s138 : x (3) 2 = true := by
        have h := C_cov_5_5
        rw [s28, s135, s133, s64, s25] at h
        revert h
        generalize x (3) 2 = u_3_2
        revert u_3_2
        decide
      have s139 : x (7) 5 = true := by
        have h := C_cov_5_7
        rw [s32, c74, s134, s136, s29] at h
        revert h
        generalize x (7) 5 = u_7_5
        revert u_7_5
        decide
      have s140 : x (3) 6 = true := by
        have h := C_tight_3
        rw [s24, s63, s138, s72, s42, s61, s25] at h
        revert h
        generalize x (3) 6 = u_3_6
        revert u_3_6
        decide
      have s141 : x (4) 5 = false := by
        have h := C_tight_4
        rw [s26, s133, s69, s68, s65, s64, s27] at h
        revert h
        generalize x (4) 5 = u_4_5
        revert u_4_5
        decide
      have s142 : x (6) 2 = false := by
        have h := C_tight_6
        rw [s30, c74, s73, s129, s134, s31] at h
        revert h
        generalize x (6) 2 = u_6_2
        generalize x (6) 3 = u_6_3
        revert u_6_2 u_6_3
        decide
      have s143 : x (7) 1 = true := by
        have h := C_tight_7
        rw [s32, s132, s137, s71, s139, s128, s33] at h
        revert h
        generalize x (7) 1 = u_7_1
        revert u_7_1
        decide
      have s144 : x (2) 1 = false := by
        have h := C_ex_1_3
        rw [s24, s140, s23] at h
        revert h
        generalize x (2) 1 = u_2_1
        revert u_2_1
        decide
      have s145 : x (8) 6 = false := by
        have h := C_ex_1_8
        rw [s34, s143, s33] at h
        revert h
        generalize x (8) 6 = u_8_6
        revert u_8_6
        decide
      have s146 : x (5) 4 = false := by
        have h := C_ex_2_5
        rw [s28, s133, s141, s138, s140, s23] at h
        revert h
        generalize x (5) 4 = u_5_4
        generalize x (2) 3 = u_2_3
        revert u_5_4 u_2_3
        decide
      have s147 : x (2) 3 = false := by
        have h := C_ex_2_5
        rw [s28, s146, s133, s141, s138, s140, s23] at h
        revert h
        generalize x (2) 3 = u_2_3
        revert u_2_3
        decide
      have s148 : x (8) 4 = false := by
        have h := C_ex_2_8
        rw [s34, s143, s139, s142, s134, s29] at h
        revert h
        generalize x (8) 4 = u_8_4
        generalize x (5) 3 = u_5_3
        revert u_8_4 u_5_3
        decide
      have s149 : x (5) 3 = false := by
        have h := C_ex_2_8
        rw [s34, s148, s143, s139, s142, s134, s29] at h
        revert h
        generalize x (5) 3 = u_5_3
        revert u_5_3
        decide
      have s150 : x (10) 4 = false := by
        have h := C_ex_2_10
        rw [s38, s145, s137, s33] at h
        revert h
        generalize x (10) 4 = u_10_4
        generalize x (9) 1 = u_9_1
        generalize x (9) 5 = u_9_5
        generalize x (8) 2 = u_8_2
        revert u_10_4 u_9_1 u_9_5 u_8_2
        decide
      have s151 : x (1) 4 = true := by
        have h := C_cov_2_5
        rw [s28, s136, s133, s68, s138, s42, s147, s41, s2, s3] at h
        revert h
        generalize x (2) 5 = u_2_5
        generalize x (1) 4 = u_1_4
        revert u_2_5 u_1_4
        decide
      have s152 : x (8) 3 = true := by
        have h := C_cov_3_8
        rw [s34, s143, s71, s142, s129, s149, s131, s65, s27] at h
        revert h
        generalize x (8) 3 = u_8_3
        revert u_8_3
        decide
      have s153 : x (9) 3 = true := by
        have h := C_cov_3_9
        rw [s36, s148, s132, s139, s134, s146, s29] at h
        revert h
        generalize x (9) 3 = u_9_3
        generalize x (8) 1 = u_8_1
        generalize x (6) 3 = u_6_3
        revert u_9_3 u_8_1 u_6_3
        decide
      have s154 : x (8) 5 = true := by
        have h := C_cov_5_8
        rw [s34, s143, s128, s142, s31] at h
        revert h
        generalize x (8) 5 = u_8_5
        revert u_8_5
        decide
      have s155 : x (9) 5 = true := by
        have h := C_cov_5_9
        rw [s36, s145, s132, s33] at h
        revert h
        generalize x (9) 5 = u_9_5
        generalize x (8) 1 = u_8_1
        revert u_9_5 u_8_1
        decide
      have s156 : x (2) 5 = false := by
        have h := C_tight_2
        rw [s22, s144, s62, s147, s58, s57, s23] at h
        revert h
        generalize x (2) 5 = u_2_5
        revert u_2_5
        decide
      have s157 : x (8) 1 = true := by
        have h := C_tight_8
        rw [s34, s152, s148, s154, s145, s35] at h
        revert h
        generalize x (8) 1 = u_8_1
        generalize x (8) 2 = u_8_2
        revert u_8_1 u_8_2
        decide
      have s158 : x (8) 2 = false := by
        have h := C_tight_8
        rw [s34, s157, s152, s148, s154, s145, s35] at h
        revert h
        generalize x (8) 2 = u_8_2
        revert u_8_2
        decide
      have s159 : x (9) 1 = true := by
        have h := C_tight_9
        rw [s36, s153, s155, s37] at h
        revert h
        generalize x (9) 1 = u_9_1
        generalize x (9) 2 = u_9_2
        generalize x (9) 4 = u_9_4
        generalize x (9) 6 = u_9_6
        revert u_9_1 u_9_2 u_9_4 u_9_6
        decide
      have s160 : x (9) 6 = false := by
        have h := C_ex_1_9
        rw [s36, s157, s35] at h
        revert h
        generalize x (9) 6 = u_9_6
        revert u_9_6
        decide
      have s161 : x (10) 6 = false := by
        have h := C_ex_1_10
        rw [s38, s159, s37] at h
        revert h
        generalize x (10) 6 = u_10_6
        revert u_10_6
        decide
      have s162 : x (-2) 3 = false := by
        have h := C_ex_2_1
        rw [s20, s151, h_0_1, s2, s54, s53, s17] at h
        revert h
        generalize x (-2) 3 = u_m2_3
        revert u_m2_3
        decide
      have s163 : x (9) 4 = false := by
        have h := C_ex_2_9
        rw [s36, s157, s154, s132, s128, s31] at h
        revert h
        generalize x (9) 4 = u_9_4
        generalize x (6) 3 = u_6_3
        revert u_9_4 u_6_3
        decide
      have s164 : x (6) 3 = false := by
        have h := C_ex_2_9
        rw [s36, s163, s157, s154, s132, s128, s31] at h
        revert h
        generalize x (6) 3 = u_6_3
        revert u_6_3
        decide
      have h := C_ex_2_10
      rw [s38, s150, s159, s155, s158, s145, s137, s33] at h
      revert h
      decide
  · have s165 : x (-3) 6 = true := by
      have h := C_tight_m3
      rw [s14, s47, c51, s49, s50, s15] at h
      revert h
      generalize x (-3) 4 = u_m3_4
      generalize x (-3) 6 = u_m3_6
      revert u_m3_4 u_m3_6
      decide
    have s166 : x (-4) 1 = false := by
      have h := C_ex_1_m3
      rw [s14, s165, s13] at h
      revert h
      generalize x (-4) 1 = u_m4_1
      revert u_m4_1
      decide
    have s167 : x (-1) 4 = false := by
      have h := C_ex_2_m1
      rw [s18, c51, s165, s13] at h
      revert h
      generalize x (-1) 4 = u_m1_4
      generalize x (-2) 1 = u_m2_1
      generalize x (-2) 5 = u_m2_5
      generalize x (-4) 3 = u_m4_3
      revert u_m1_4 u_m2_1 u_m2_5 u_m4_3
      decide
    have s168 : x (-4) 3 = false := by
      have h := C_ex_2_m1
      rw [s18, s167, c51, s165, s13] at h
      revert h
      generalize x (-2) 1 = u_m2_1
      generalize x (-2) 5 = u_m2_5
      generalize x (-4) 3 = u_m4_3
      revert u_m2_1 u_m2_5 u_m4_3
      decide
    have s169 : x (-5) 2 = true := by
      have h := C_cov_5_m3
      rw [s14, s50, s166, s11] at h
      revert h
      generalize x (-4) 6 = u_m4_6
      generalize x (-5) 2 = u_m5_2
      revert u_m4_6 u_m5_2
      decide
    have s170 : x (-5) 6 = true := by
      have h := C_tight_m5
      rw [s10, s169, s11] at h
      revert h
      generalize x (-5) 1 = u_m5_1
      generalize x (-5) 3 = u_m5_3
      generalize x (-5) 4 = u_m5_4
      generalize x (-5) 5 = u_m5_5
      generalize x (-5) 6 = u_m5_6
      revert u_m5_1 u_m5_3 u_m5_4 u_m5_5 u_m5_6
      decide
    have s171 : x (-4) 5 = false := by
      have h := C_tight_m4
      rw [s12, s166, s168, s13] at h
      revert h
      generalize x (-4) 2 = u_m4_2
      generalize x (-4) 4 = u_m4_4
      generalize x (-4) 5 = u_m4_5
      generalize x (-4) 6 = u_m4_6
      revert u_m4_2 u_m4_4 u_m4_5 u_m4_6
      decide
    have s172 : x (-6) 1 = false := by
      have h := C_ex_1_m5
      rw [s10, s170, s9] at h
      revert h
      generalize x (-6) 1 = u_m6_1
      revert u_m6_1
      decide
    have s173 : x (-3) 4 = false := by
      have h := C_ex_2_m3
      rw [s14, s166, s171, s169, s170, s9] at h
      revert h
      generalize x (-3) 4 = u_m3_4
      generalize x (-6) 3 = u_m6_3
      revert u_m3_4 u_m6_3
      decide
    have s174 : x (-6) 3 = false := by
      have h := C_ex_2_m3
      rw [s14, s173, s166, s171, s169, s170, s9] at h
      revert h
      generalize x (-6) 3 = u_m6_3
      revert u_m6_3
      decide
    have s175 : x (-2) 3 = true := by
      have h := C_cov_2_1
      rw [s20, s43, h_0_1, h_0_3, s167, s173, s165, s171, s13] at h
      revert h
      generalize x (-1) 2 = u_m1_2
      generalize x (-2) 3 = u_m2_3
      generalize x (-2) 5 = u_m2_5
      revert u_m1_2 u_m2_3 u_m2_5
      decide
    have s176 : x (-2) 5 = true := by
      have h := C_cov_2_1
      rw [s20, s43, h_0_1, h_0_3, s167, s175, s173, s165, s171, s13] at h
      revert h
      generalize x (-1) 2 = u_m1_2
      generalize x (-2) 5 = u_m2_5
      revert u_m1_2 u_m2_5
      decide
    have s177 : x (-6) 5 = false := by
      have h := C_tight_m6
      rw [s8, s172, s174, s9] at h
      revert h
      generalize x (-6) 2 = u_m6_2
      generalize x (-6) 4 = u_m6_4
      generalize x (-6) 5 = u_m6_5
      generalize x (-6) 6 = u_m6_6
      revert u_m6_2 u_m6_4 u_m6_5 u_m6_6
      decide
    have s178 : x (-2) 1 = true := by
      have h := C_tight_m2
      rw [s16, s44, s175, s176, s45, s17] at h
      revert h
      generalize x (-2) 1 = u_m2_1
      generalize x (-2) 4 = u_m2_4
      revert u_m2_1 u_m2_4
      decide
    have s179 : x (-1) 6 = false := by
      have h := C_ex_1_m1
      rw [s18, s178, s17] at h
      revert h
      generalize x (-1) 6 = u_m1_6
      revert u_m1_6
      decide
    have h := C_ex_2_m1
    rw [s18, s167, s178, s176, c51, s165, s168, s13] at h
    revert h
    decide
