import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight

/-!
# cycle_power_three_count_free_no_class_four_six_without_one

Topic: combinatorics   Node: 28bddbc3de32

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-11); no claim about the open problem itself.

Let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent 3, D = 8 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < 3 and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+8-2^i); covered: for 1 <= d < 8 and every v some a < 8-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Then the class rooted at 0 is not one that contains the offsets 4 and 6 and does not contain the offset 1; stated as: these hypotheses on x 0 give a contradiction (False).
-/

theorem cycle_power_three_count_free_no_class_four_six_without_one (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight 3 (x p) =
      (Finset.range (2^3)).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < 3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^3-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^3 → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^3-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (h_0_4 : x (0) 4 = true) (h_0_6 : x (0) 6 = true) (h_0_1 : x (0) 1 = false) : False := by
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
  have C_cov_5_0 : ((x (0) 0 && x (0) 5) || (x (-1) 1 && x (-1) 6) || (x (-2) 2 && x (-2) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (0)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_ex_0_m1 : (x (-1) 0 && x (-1) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-1); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m2 : (x (-2) 0 && x (-2) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-2); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m3 : (x (-3) 0 && x (-3) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-3); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m4 : (x (-4) 0 && x (-4) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-4); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m5 : (x (-5) 0 && x (-5) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-5); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m6 : (x (-6) 0 && x (-6) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-6); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m7 : (x (-7) 0 && x (-7) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-7); simpa [Finset.sum_range_succ] using h
  have C_ex_0_m8 : (x (-8) 0 && x (-8) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-8); simpa [Finset.sum_range_succ] using h
  have C_ex_0_0 : (x (0) 0 && x (0) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (0); simpa [Finset.sum_range_succ] using h
  have C_ex_0_1 : (x (1) 0 && x (1) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (1); simpa [Finset.sum_range_succ] using h
  have C_ex_0_2 : (x (2) 0 && x (2) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (2); simpa [Finset.sum_range_succ] using h
  have C_ex_0_3 : (x (3) 0 && x (3) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (3); simpa [Finset.sum_range_succ] using h
  have C_ex_0_4 : (x (4) 0 && x (4) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (4); simpa [Finset.sum_range_succ] using h
  have C_ex_0_5 : (x (5) 0 && x (5) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (5); simpa [Finset.sum_range_succ] using h
  have C_ex_0_6 : (x (6) 0 && x (6) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (6); simpa [Finset.sum_range_succ] using h
  have C_ex_0_7 : (x (7) 0 && x (7) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (7); simpa [Finset.sum_range_succ] using h
  have C_ex_0_8 : (x (8) 0 && x (8) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (8); simpa [Finset.sum_range_succ] using h
  have C_ex_1_m2 : (x (-2) 0 && x (-2) 6).toNat + (x (-3) 1 && x (-3) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (-2); simpa [Finset.sum_range_succ] using h
  have C_ex_1_0 : (x (0) 0 && x (0) 6).toNat + (x (-1) 1 && x (-1) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (0); simpa [Finset.sum_range_succ] using h
  have C_ex_1_1 : (x (1) 0 && x (1) 6).toNat + (x (0) 1 && x (0) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (1); simpa [Finset.sum_range_succ] using h
  have C_ex_2_0 : (x (0) 0 && x (0) 4).toNat + (x (-1) 1 && x (-1) 5).toNat + (x (-2) 2 && x (-2) 6).toNat + (x (-3) 3 && x (-3) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (0); simpa [Finset.sum_range_succ] using h
  have C_tight_m1 : ((!x (-1) 1 || x (-1) 7) && (!x (-1) 3 || x (-1) 7) && (!x (-1) 6 || x (-1) 0) && (!x (-1) 4 || x (-1) 0) && (!x (-1) 2 || x (-1) 6) && (!x (-1) 5 || x (-1) 1)) = true := htree (-1)
  have C_tight_m2 : ((!x (-2) 1 || x (-2) 7) && (!x (-2) 3 || x (-2) 7) && (!x (-2) 6 || x (-2) 0) && (!x (-2) 4 || x (-2) 0) && (!x (-2) 2 || x (-2) 6) && (!x (-2) 5 || x (-2) 1)) = true := htree (-2)
  have C_tight_0 : ((!x (0) 1 || x (0) 7) && (!x (0) 3 || x (0) 7) && (!x (0) 6 || x (0) 0) && (!x (0) 4 || x (0) 0) && (!x (0) 2 || x (0) 6) && (!x (0) 5 || x (0) 1)) = true := htree (0)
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
  have s2 : x (0) 5 = false := by
    have h := C_tight_0
    rw [s1, h_0_1, h_0_4, h_0_6] at h
    revert h
    generalize x (0) 2 = u_0_2
    generalize x (0) 3 = u_0_3
    generalize x (0) 5 = u_0_5
    generalize x (0) 7 = u_0_7
    revert u_0_2 u_0_3 u_0_5 u_0_7
    decide
  have s3 : x (-8) 0 = true := by
    have h := C_ex_0_m8
    revert h
    generalize x (-8) 0 = u_m8_0
    generalize x (-8) 7 = u_m8_7
    revert u_m8_0 u_m8_7
    decide
  have s4 : x (-8) 7 = true := by
    have h := C_ex_0_m8
    rw [s3] at h
    revert h
    generalize x (-8) 7 = u_m8_7
    revert u_m8_7
    decide
  have s5 : x (-7) 0 = true := by
    have h := C_ex_0_m7
    revert h
    generalize x (-7) 0 = u_m7_0
    generalize x (-7) 7 = u_m7_7
    revert u_m7_0 u_m7_7
    decide
  have s6 : x (-7) 7 = true := by
    have h := C_ex_0_m7
    rw [s5] at h
    revert h
    generalize x (-7) 7 = u_m7_7
    revert u_m7_7
    decide
  have s7 : x (-6) 0 = true := by
    have h := C_ex_0_m6
    revert h
    generalize x (-6) 0 = u_m6_0
    generalize x (-6) 7 = u_m6_7
    revert u_m6_0 u_m6_7
    decide
  have s8 : x (-6) 7 = true := by
    have h := C_ex_0_m6
    rw [s7] at h
    revert h
    generalize x (-6) 7 = u_m6_7
    revert u_m6_7
    decide
  have s9 : x (-5) 0 = true := by
    have h := C_ex_0_m5
    revert h
    generalize x (-5) 0 = u_m5_0
    generalize x (-5) 7 = u_m5_7
    revert u_m5_0 u_m5_7
    decide
  have s10 : x (-5) 7 = true := by
    have h := C_ex_0_m5
    rw [s9] at h
    revert h
    generalize x (-5) 7 = u_m5_7
    revert u_m5_7
    decide
  have s11 : x (-4) 0 = true := by
    have h := C_ex_0_m4
    revert h
    generalize x (-4) 0 = u_m4_0
    generalize x (-4) 7 = u_m4_7
    revert u_m4_0 u_m4_7
    decide
  have s12 : x (-4) 7 = true := by
    have h := C_ex_0_m4
    rw [s11] at h
    revert h
    generalize x (-4) 7 = u_m4_7
    revert u_m4_7
    decide
  have s13 : x (-3) 0 = true := by
    have h := C_ex_0_m3
    revert h
    generalize x (-3) 0 = u_m3_0
    generalize x (-3) 7 = u_m3_7
    revert u_m3_0 u_m3_7
    decide
  have s14 : x (-3) 7 = true := by
    have h := C_ex_0_m3
    rw [s13] at h
    revert h
    generalize x (-3) 7 = u_m3_7
    revert u_m3_7
    decide
  have s15 : x (-2) 0 = true := by
    have h := C_ex_0_m2
    revert h
    generalize x (-2) 0 = u_m2_0
    generalize x (-2) 7 = u_m2_7
    revert u_m2_0 u_m2_7
    decide
  have s16 : x (-2) 7 = true := by
    have h := C_ex_0_m2
    rw [s15] at h
    revert h
    generalize x (-2) 7 = u_m2_7
    revert u_m2_7
    decide
  have s17 : x (-1) 0 = true := by
    have h := C_ex_0_m1
    revert h
    generalize x (-1) 0 = u_m1_0
    generalize x (-1) 7 = u_m1_7
    revert u_m1_0 u_m1_7
    decide
  have s18 : x (-1) 7 = true := by
    have h := C_ex_0_m1
    rw [s17] at h
    revert h
    generalize x (-1) 7 = u_m1_7
    revert u_m1_7
    decide
  have s19 : x (0) 7 = true := by
    have h := C_ex_0_0
    rw [s1] at h
    revert h
    generalize x (0) 7 = u_0_7
    revert u_0_7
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
  have s36 : x (-1) 1 = false := by
    have h := C_ex_1_0
    rw [s1, h_0_6, s18] at h
    revert h
    generalize x (-1) 1 = u_m1_1
    revert u_m1_1
    decide
  have s37 : x (1) 6 = true := by
    have h := C_ex_1_1
    rw [s20, h_0_1, s19] at h
    revert h
    generalize x (1) 6 = u_1_6
    revert u_1_6
    decide
  have s38 : x (-3) 3 = false := by
    have h := C_ex_2_0
    rw [s1, h_0_4, s36, s14] at h
    revert h
    generalize x (-1) 5 = u_m1_5
    generalize x (-2) 2 = u_m2_2
    generalize x (-2) 6 = u_m2_6
    generalize x (-3) 3 = u_m3_3
    revert u_m1_5 u_m2_2 u_m2_6 u_m3_3
    decide
  have s39 : x (-2) 2 = true := by
    have h := C_cov_5_0
    rw [s1, s2, s36, s16] at h
    revert h
    generalize x (-1) 6 = u_m1_6
    generalize x (-2) 2 = u_m2_2
    revert u_m1_6 u_m2_2
    decide
  have s40 : x (-2) 6 = true := by
    have h := C_tight_m2
    rw [s15, s39, s16] at h
    revert h
    generalize x (-2) 1 = u_m2_1
    generalize x (-2) 3 = u_m2_3
    generalize x (-2) 4 = u_m2_4
    generalize x (-2) 5 = u_m2_5
    generalize x (-2) 6 = u_m2_6
    revert u_m2_1 u_m2_3 u_m2_4 u_m2_5 u_m2_6
    decide
  have s41 : x (-1) 5 = false := by
    have h := C_tight_m1
    rw [s17, s36, s18] at h
    revert h
    generalize x (-1) 2 = u_m1_2
    generalize x (-1) 3 = u_m1_3
    generalize x (-1) 4 = u_m1_4
    generalize x (-1) 5 = u_m1_5
    generalize x (-1) 6 = u_m1_6
    revert u_m1_2 u_m1_3 u_m1_4 u_m1_5 u_m1_6
    decide
  have s42 : x (-3) 1 = false := by
    have h := C_ex_1_m2
    rw [s15, s40, s14] at h
    revert h
    generalize x (-3) 1 = u_m3_1
    revert u_m3_1
    decide
  have h := C_ex_2_0
  rw [s1, h_0_4, s36, s41, s39, s40, s38, s14] at h
  revert h
  decide
