import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight

/-!
# cycle_power_three_count_free_no_class_three_alone

Topic: combinatorics   Node: 4e972800687e

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-11); no claim about the open problem itself.

Let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent 3, D = 8 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < 3 and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+8-2^i); covered: for 1 <= d < 8 and every v some a < 8-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Then the class rooted at 0 is not one that contains the offset 3 and contains none of the offsets 6, 1, 4; stated as: these hypotheses on x 0 give a contradiction (False).
-/

theorem cycle_power_three_count_free_no_class_three_alone (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight 3 (x p) =
      (Finset.range (2^3)).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < 3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^3-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^3 → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^3-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (h_0_3 : x (0) 3 = true) (h_0_6 : x (0) 6 = false) (h_0_1 : x (0) 1 = false) (h_0_4 : x (0) 4 = false) : False := by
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
  have C_cov_1_10 : ((x (10) 0 && x (10) 1) || (x (9) 1 && x (9) 2) || (x (8) 2 && x (8) 3) || (x (7) 3 && x (7) 4) || (x (6) 4 && x (6) 5) || (x (5) 5 && x (5) 6) || (x (4) 6 && x (4) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 1 (by norm_num) (by norm_num) (10)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_1_14 : ((x (14) 0 && x (14) 1) || (x (13) 1 && x (13) 2) || (x (12) 2 && x (12) 3) || (x (11) 3 && x (11) 4) || (x (10) 4 && x (10) 5) || (x (9) 5 && x (9) 6) || (x (8) 6 && x (8) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 1 (by norm_num) (by norm_num) (14)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_1_6 : ((x (6) 0 && x (6) 1) || (x (5) 1 && x (5) 2) || (x (4) 2 && x (4) 3) || (x (3) 3 && x (3) 4) || (x (2) 4 && x (2) 5) || (x (1) 5 && x (1) 6) || (x (0) 6 && x (0) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 1 (by norm_num) (by norm_num) (6)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_2_11 : ((x (11) 0 && x (11) 2) || (x (10) 1 && x (10) 3) || (x (9) 2 && x (9) 4) || (x (8) 3 && x (8) 5) || (x (7) 4 && x (7) 6) || (x (6) 5 && x (6) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 2 (by norm_num) (by norm_num) (11)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_2_13 : ((x (13) 0 && x (13) 2) || (x (12) 1 && x (12) 3) || (x (11) 2 && x (11) 4) || (x (10) 3 && x (10) 5) || (x (9) 4 && x (9) 6) || (x (8) 5 && x (8) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 2 (by norm_num) (by norm_num) (13)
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
  have C_cov_2_9 : ((x (9) 0 && x (9) 2) || (x (8) 1 && x (8) 3) || (x (7) 2 && x (7) 4) || (x (6) 3 && x (6) 5) || (x (5) 4 && x (5) 6) || (x (4) 5 && x (4) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 2 (by norm_num) (by norm_num) (9)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_3_11 : ((x (11) 0 && x (11) 3) || (x (10) 1 && x (10) 4) || (x (9) 2 && x (9) 5) || (x (8) 3 && x (8) 6) || (x (7) 4 && x (7) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 3 (by norm_num) (by norm_num) (11)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_3_12 : ((x (12) 0 && x (12) 3) || (x (11) 1 && x (11) 4) || (x (10) 2 && x (10) 5) || (x (9) 3 && x (9) 6) || (x (8) 4 && x (8) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 3 (by norm_num) (by norm_num) (12)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_3_13 : ((x (13) 0 && x (13) 3) || (x (12) 1 && x (12) 4) || (x (11) 2 && x (11) 5) || (x (10) 3 && x (10) 6) || (x (9) 4 && x (9) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 3 (by norm_num) (by norm_num) (13)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_3_3 : ((x (3) 0 && x (3) 3) || (x (2) 1 && x (2) 4) || (x (1) 2 && x (1) 5) || (x (0) 3 && x (0) 6) || (x (-1) 4 && x (-1) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 3 (by norm_num) (by norm_num) (3)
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
  have C_cov_5_10 : ((x (10) 0 && x (10) 5) || (x (9) 1 && x (9) 6) || (x (8) 2 && x (8) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (10)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_11 : ((x (11) 0 && x (11) 5) || (x (10) 1 && x (10) 6) || (x (9) 2 && x (9) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (11)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_12 : ((x (12) 0 && x (12) 5) || (x (11) 1 && x (11) 6) || (x (10) 2 && x (10) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (12)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_13 : ((x (13) 0 && x (13) 5) || (x (12) 1 && x (12) 6) || (x (11) 2 && x (11) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (13)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_14 : ((x (14) 0 && x (14) 5) || (x (13) 1 && x (13) 6) || (x (12) 2 && x (12) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (14)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_2 : ((x (2) 0 && x (2) 5) || (x (1) 1 && x (1) 6) || (x (0) 2 && x (0) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (2)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_3 : ((x (3) 0 && x (3) 5) || (x (2) 1 && x (2) 6) || (x (1) 2 && x (1) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (3)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_4 : ((x (4) 0 && x (4) 5) || (x (3) 1 && x (3) 6) || (x (2) 2 && x (2) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (4)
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
  have C_ex_0_0 : (x (0) 0 && x (0) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (0); simpa [Finset.sum_range_succ] using h
  have C_ex_0_1 : (x (1) 0 && x (1) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (1); simpa [Finset.sum_range_succ] using h
  have C_ex_0_10 : (x (10) 0 && x (10) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (10); simpa [Finset.sum_range_succ] using h
  have C_ex_0_11 : (x (11) 0 && x (11) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (11); simpa [Finset.sum_range_succ] using h
  have C_ex_0_12 : (x (12) 0 && x (12) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (12); simpa [Finset.sum_range_succ] using h
  have C_ex_0_13 : (x (13) 0 && x (13) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (13); simpa [Finset.sum_range_succ] using h
  have C_ex_0_14 : (x (14) 0 && x (14) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (14); simpa [Finset.sum_range_succ] using h
  have C_ex_0_15 : (x (15) 0 && x (15) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (15); simpa [Finset.sum_range_succ] using h
  have C_ex_0_16 : (x (16) 0 && x (16) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (16); simpa [Finset.sum_range_succ] using h
  have C_ex_0_17 : (x (17) 0 && x (17) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (17); simpa [Finset.sum_range_succ] using h
  have C_ex_0_2 : (x (2) 0 && x (2) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (2); simpa [Finset.sum_range_succ] using h
  have C_ex_0_3 : (x (3) 0 && x (3) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (3); simpa [Finset.sum_range_succ] using h
  have C_ex_0_4 : (x (4) 0 && x (4) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (4); simpa [Finset.sum_range_succ] using h
  have C_ex_0_5 : (x (5) 0 && x (5) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (5); simpa [Finset.sum_range_succ] using h
  have C_ex_0_6 : (x (6) 0 && x (6) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (6); simpa [Finset.sum_range_succ] using h
  have C_ex_0_7 : (x (7) 0 && x (7) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (7); simpa [Finset.sum_range_succ] using h
  have C_ex_0_8 : (x (8) 0 && x (8) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (8); simpa [Finset.sum_range_succ] using h
  have C_ex_0_9 : (x (9) 0 && x (9) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (9); simpa [Finset.sum_range_succ] using h
  have C_ex_1_0 : (x (0) 0 && x (0) 6).toNat + (x (-1) 1 && x (-1) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (0); simpa [Finset.sum_range_succ] using h
  have C_ex_1_1 : (x (1) 0 && x (1) 6).toNat + (x (0) 1 && x (0) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (1); simpa [Finset.sum_range_succ] using h
  have C_ex_1_10 : (x (10) 0 && x (10) 6).toNat + (x (9) 1 && x (9) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (10); simpa [Finset.sum_range_succ] using h
  have C_ex_1_11 : (x (11) 0 && x (11) 6).toNat + (x (10) 1 && x (10) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (11); simpa [Finset.sum_range_succ] using h
  have C_ex_1_12 : (x (12) 0 && x (12) 6).toNat + (x (11) 1 && x (11) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (12); simpa [Finset.sum_range_succ] using h
  have C_ex_1_13 : (x (13) 0 && x (13) 6).toNat + (x (12) 1 && x (12) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (13); simpa [Finset.sum_range_succ] using h
  have C_ex_1_14 : (x (14) 0 && x (14) 6).toNat + (x (13) 1 && x (13) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (14); simpa [Finset.sum_range_succ] using h
  have C_ex_1_15 : (x (15) 0 && x (15) 6).toNat + (x (14) 1 && x (14) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (15); simpa [Finset.sum_range_succ] using h
  have C_ex_1_2 : (x (2) 0 && x (2) 6).toNat + (x (1) 1 && x (1) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (2); simpa [Finset.sum_range_succ] using h
  have C_ex_1_3 : (x (3) 0 && x (3) 6).toNat + (x (2) 1 && x (2) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (3); simpa [Finset.sum_range_succ] using h
  have C_ex_1_4 : (x (4) 0 && x (4) 6).toNat + (x (3) 1 && x (3) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (4); simpa [Finset.sum_range_succ] using h
  have C_ex_1_5 : (x (5) 0 && x (5) 6).toNat + (x (4) 1 && x (4) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (5); simpa [Finset.sum_range_succ] using h
  have C_ex_1_6 : (x (6) 0 && x (6) 6).toNat + (x (5) 1 && x (5) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (6); simpa [Finset.sum_range_succ] using h
  have C_ex_1_7 : (x (7) 0 && x (7) 6).toNat + (x (6) 1 && x (6) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (7); simpa [Finset.sum_range_succ] using h
  have C_ex_1_8 : (x (8) 0 && x (8) 6).toNat + (x (7) 1 && x (7) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (8); simpa [Finset.sum_range_succ] using h
  have C_ex_1_9 : (x (9) 0 && x (9) 6).toNat + (x (8) 1 && x (8) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (9); simpa [Finset.sum_range_succ] using h
  have C_ex_2_1 : (x (1) 0 && x (1) 4).toNat + (x (0) 1 && x (0) 5).toNat + (x (-1) 2 && x (-1) 6).toNat + (x (-2) 3 && x (-2) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (1); simpa [Finset.sum_range_succ] using h
  have C_ex_2_10 : (x (10) 0 && x (10) 4).toNat + (x (9) 1 && x (9) 5).toNat + (x (8) 2 && x (8) 6).toNat + (x (7) 3 && x (7) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (10); simpa [Finset.sum_range_succ] using h
  have C_ex_2_11 : (x (11) 0 && x (11) 4).toNat + (x (10) 1 && x (10) 5).toNat + (x (9) 2 && x (9) 6).toNat + (x (8) 3 && x (8) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (11); simpa [Finset.sum_range_succ] using h
  have C_ex_2_12 : (x (12) 0 && x (12) 4).toNat + (x (11) 1 && x (11) 5).toNat + (x (10) 2 && x (10) 6).toNat + (x (9) 3 && x (9) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (12); simpa [Finset.sum_range_succ] using h
  have C_ex_2_13 : (x (13) 0 && x (13) 4).toNat + (x (12) 1 && x (12) 5).toNat + (x (11) 2 && x (11) 6).toNat + (x (10) 3 && x (10) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (13); simpa [Finset.sum_range_succ] using h
  have C_ex_2_14 : (x (14) 0 && x (14) 4).toNat + (x (13) 1 && x (13) 5).toNat + (x (12) 2 && x (12) 6).toNat + (x (11) 3 && x (11) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (14); simpa [Finset.sum_range_succ] using h
  have C_ex_2_15 : (x (15) 0 && x (15) 4).toNat + (x (14) 1 && x (14) 5).toNat + (x (13) 2 && x (13) 6).toNat + (x (12) 3 && x (12) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (15); simpa [Finset.sum_range_succ] using h
  have C_ex_2_2 : (x (2) 0 && x (2) 4).toNat + (x (1) 1 && x (1) 5).toNat + (x (0) 2 && x (0) 6).toNat + (x (-1) 3 && x (-1) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (2); simpa [Finset.sum_range_succ] using h
  have C_ex_2_3 : (x (3) 0 && x (3) 4).toNat + (x (2) 1 && x (2) 5).toNat + (x (1) 2 && x (1) 6).toNat + (x (0) 3 && x (0) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (3); simpa [Finset.sum_range_succ] using h
  have C_ex_2_4 : (x (4) 0 && x (4) 4).toNat + (x (3) 1 && x (3) 5).toNat + (x (2) 2 && x (2) 6).toNat + (x (1) 3 && x (1) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (4); simpa [Finset.sum_range_succ] using h
  have C_ex_2_5 : (x (5) 0 && x (5) 4).toNat + (x (4) 1 && x (4) 5).toNat + (x (3) 2 && x (3) 6).toNat + (x (2) 3 && x (2) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (5); simpa [Finset.sum_range_succ] using h
  have C_ex_2_6 : (x (6) 0 && x (6) 4).toNat + (x (5) 1 && x (5) 5).toNat + (x (4) 2 && x (4) 6).toNat + (x (3) 3 && x (3) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (6); simpa [Finset.sum_range_succ] using h
  have C_ex_2_7 : (x (7) 0 && x (7) 4).toNat + (x (6) 1 && x (6) 5).toNat + (x (5) 2 && x (5) 6).toNat + (x (4) 3 && x (4) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (7); simpa [Finset.sum_range_succ] using h
  have C_ex_2_8 : (x (8) 0 && x (8) 4).toNat + (x (7) 1 && x (7) 5).toNat + (x (6) 2 && x (6) 6).toNat + (x (5) 3 && x (5) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (8); simpa [Finset.sum_range_succ] using h
  have C_ex_2_9 : (x (9) 0 && x (9) 4).toNat + (x (8) 1 && x (8) 5).toNat + (x (7) 2 && x (7) 6).toNat + (x (6) 3 && x (6) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (9); simpa [Finset.sum_range_succ] using h
  have C_tight_0 : ((!x (0) 1 || x (0) 7) && (!x (0) 3 || x (0) 7) && (!x (0) 6 || x (0) 0) && (!x (0) 4 || x (0) 0) && (!x (0) 2 || x (0) 6) && (!x (0) 5 || x (0) 1)) = true := htree (0)
  have C_tight_10 : ((!x (10) 1 || x (10) 7) && (!x (10) 3 || x (10) 7) && (!x (10) 6 || x (10) 0) && (!x (10) 4 || x (10) 0) && (!x (10) 2 || x (10) 6) && (!x (10) 5 || x (10) 1)) = true := htree (10)
  have C_tight_11 : ((!x (11) 1 || x (11) 7) && (!x (11) 3 || x (11) 7) && (!x (11) 6 || x (11) 0) && (!x (11) 4 || x (11) 0) && (!x (11) 2 || x (11) 6) && (!x (11) 5 || x (11) 1)) = true := htree (11)
  have C_tight_12 : ((!x (12) 1 || x (12) 7) && (!x (12) 3 || x (12) 7) && (!x (12) 6 || x (12) 0) && (!x (12) 4 || x (12) 0) && (!x (12) 2 || x (12) 6) && (!x (12) 5 || x (12) 1)) = true := htree (12)
  have C_tight_13 : ((!x (13) 1 || x (13) 7) && (!x (13) 3 || x (13) 7) && (!x (13) 6 || x (13) 0) && (!x (13) 4 || x (13) 0) && (!x (13) 2 || x (13) 6) && (!x (13) 5 || x (13) 1)) = true := htree (13)
  have C_tight_14 : ((!x (14) 1 || x (14) 7) && (!x (14) 3 || x (14) 7) && (!x (14) 6 || x (14) 0) && (!x (14) 4 || x (14) 0) && (!x (14) 2 || x (14) 6) && (!x (14) 5 || x (14) 1)) = true := htree (14)
  have C_tight_2 : ((!x (2) 1 || x (2) 7) && (!x (2) 3 || x (2) 7) && (!x (2) 6 || x (2) 0) && (!x (2) 4 || x (2) 0) && (!x (2) 2 || x (2) 6) && (!x (2) 5 || x (2) 1)) = true := htree (2)
  have C_tight_3 : ((!x (3) 1 || x (3) 7) && (!x (3) 3 || x (3) 7) && (!x (3) 6 || x (3) 0) && (!x (3) 4 || x (3) 0) && (!x (3) 2 || x (3) 6) && (!x (3) 5 || x (3) 1)) = true := htree (3)
  have C_tight_4 : ((!x (4) 1 || x (4) 7) && (!x (4) 3 || x (4) 7) && (!x (4) 6 || x (4) 0) && (!x (4) 4 || x (4) 0) && (!x (4) 2 || x (4) 6) && (!x (4) 5 || x (4) 1)) = true := htree (4)
  have C_tight_5 : ((!x (5) 1 || x (5) 7) && (!x (5) 3 || x (5) 7) && (!x (5) 6 || x (5) 0) && (!x (5) 4 || x (5) 0) && (!x (5) 2 || x (5) 6) && (!x (5) 5 || x (5) 1)) = true := htree (5)
  have C_tight_6 : ((!x (6) 1 || x (6) 7) && (!x (6) 3 || x (6) 7) && (!x (6) 6 || x (6) 0) && (!x (6) 4 || x (6) 0) && (!x (6) 2 || x (6) 6) && (!x (6) 5 || x (6) 1)) = true := htree (6)
  have C_tight_7 : ((!x (7) 1 || x (7) 7) && (!x (7) 3 || x (7) 7) && (!x (7) 6 || x (7) 0) && (!x (7) 4 || x (7) 0) && (!x (7) 2 || x (7) 6) && (!x (7) 5 || x (7) 1)) = true := htree (7)
  have C_tight_8 : ((!x (8) 1 || x (8) 7) && (!x (8) 3 || x (8) 7) && (!x (8) 6 || x (8) 0) && (!x (8) 4 || x (8) 0) && (!x (8) 2 || x (8) 6) && (!x (8) 5 || x (8) 1)) = true := htree (8)
  have C_tight_9 : ((!x (9) 1 || x (9) 7) && (!x (9) 3 || x (9) 7) && (!x (9) 6 || x (9) 0) && (!x (9) 4 || x (9) 0) && (!x (9) 2 || x (9) 6) && (!x (9) 5 || x (9) 1)) = true := htree (9)
  have s1 : x (0) 2 = false := by
    have h := C_tight_0
    rw [h_0_1, h_0_3, h_0_4, h_0_6] at h
    revert h
    generalize x (0) 0 = u_0_0
    generalize x (0) 2 = u_0_2
    generalize x (0) 5 = u_0_5
    generalize x (0) 7 = u_0_7
    revert u_0_0 u_0_2 u_0_5 u_0_7
    decide
  have s2 : x (0) 5 = false := by
    have h := C_tight_0
    rw [h_0_1, s1, h_0_3, h_0_4, h_0_6] at h
    revert h
    generalize x (0) 0 = u_0_0
    generalize x (0) 5 = u_0_5
    generalize x (0) 7 = u_0_7
    revert u_0_0 u_0_5 u_0_7
    decide
  have s3 : x (0) 7 = true := by
    have h := C_tight_0
    rw [h_0_1, s1, h_0_3, h_0_4, s2, h_0_6] at h
    revert h
    generalize x (0) 0 = u_0_0
    generalize x (0) 7 = u_0_7
    revert u_0_0 u_0_7
    decide
  have s4 : x (-2) 0 = true := by
    have h := C_ex_0_m2
    revert h
    generalize x (-2) 0 = u_m2_0
    generalize x (-2) 7 = u_m2_7
    revert u_m2_0 u_m2_7
    decide
  have s5 : x (-2) 7 = true := by
    have h := C_ex_0_m2
    rw [s4] at h
    revert h
    generalize x (-2) 7 = u_m2_7
    revert u_m2_7
    decide
  have s6 : x (-1) 0 = true := by
    have h := C_ex_0_m1
    revert h
    generalize x (-1) 0 = u_m1_0
    generalize x (-1) 7 = u_m1_7
    revert u_m1_0 u_m1_7
    decide
  have s7 : x (-1) 7 = true := by
    have h := C_ex_0_m1
    rw [s6] at h
    revert h
    generalize x (-1) 7 = u_m1_7
    revert u_m1_7
    decide
  have s8 : x (0) 0 = true := by
    have h := C_ex_0_0
    rw [s3] at h
    revert h
    generalize x (0) 0 = u_0_0
    revert u_0_0
    decide
  have s9 : x (1) 0 = true := by
    have h := C_ex_0_1
    revert h
    generalize x (1) 0 = u_1_0
    generalize x (1) 7 = u_1_7
    revert u_1_0 u_1_7
    decide
  have s10 : x (1) 7 = true := by
    have h := C_ex_0_1
    rw [s9] at h
    revert h
    generalize x (1) 7 = u_1_7
    revert u_1_7
    decide
  have s11 : x (2) 0 = true := by
    have h := C_ex_0_2
    revert h
    generalize x (2) 0 = u_2_0
    generalize x (2) 7 = u_2_7
    revert u_2_0 u_2_7
    decide
  have s12 : x (2) 7 = true := by
    have h := C_ex_0_2
    rw [s11] at h
    revert h
    generalize x (2) 7 = u_2_7
    revert u_2_7
    decide
  have s13 : x (3) 0 = true := by
    have h := C_ex_0_3
    revert h
    generalize x (3) 0 = u_3_0
    generalize x (3) 7 = u_3_7
    revert u_3_0 u_3_7
    decide
  have s14 : x (3) 7 = true := by
    have h := C_ex_0_3
    rw [s13] at h
    revert h
    generalize x (3) 7 = u_3_7
    revert u_3_7
    decide
  have s15 : x (4) 0 = true := by
    have h := C_ex_0_4
    revert h
    generalize x (4) 0 = u_4_0
    generalize x (4) 7 = u_4_7
    revert u_4_0 u_4_7
    decide
  have s16 : x (4) 7 = true := by
    have h := C_ex_0_4
    rw [s15] at h
    revert h
    generalize x (4) 7 = u_4_7
    revert u_4_7
    decide
  have s17 : x (5) 0 = true := by
    have h := C_ex_0_5
    revert h
    generalize x (5) 0 = u_5_0
    generalize x (5) 7 = u_5_7
    revert u_5_0 u_5_7
    decide
  have s18 : x (5) 7 = true := by
    have h := C_ex_0_5
    rw [s17] at h
    revert h
    generalize x (5) 7 = u_5_7
    revert u_5_7
    decide
  have s19 : x (6) 0 = true := by
    have h := C_ex_0_6
    revert h
    generalize x (6) 0 = u_6_0
    generalize x (6) 7 = u_6_7
    revert u_6_0 u_6_7
    decide
  have s20 : x (6) 7 = true := by
    have h := C_ex_0_6
    rw [s19] at h
    revert h
    generalize x (6) 7 = u_6_7
    revert u_6_7
    decide
  have s21 : x (7) 0 = true := by
    have h := C_ex_0_7
    revert h
    generalize x (7) 0 = u_7_0
    generalize x (7) 7 = u_7_7
    revert u_7_0 u_7_7
    decide
  have s22 : x (7) 7 = true := by
    have h := C_ex_0_7
    rw [s21] at h
    revert h
    generalize x (7) 7 = u_7_7
    revert u_7_7
    decide
  have s23 : x (8) 0 = true := by
    have h := C_ex_0_8
    revert h
    generalize x (8) 0 = u_8_0
    generalize x (8) 7 = u_8_7
    revert u_8_0 u_8_7
    decide
  have s24 : x (8) 7 = true := by
    have h := C_ex_0_8
    rw [s23] at h
    revert h
    generalize x (8) 7 = u_8_7
    revert u_8_7
    decide
  have s25 : x (9) 0 = true := by
    have h := C_ex_0_9
    revert h
    generalize x (9) 0 = u_9_0
    generalize x (9) 7 = u_9_7
    revert u_9_0 u_9_7
    decide
  have s26 : x (9) 7 = true := by
    have h := C_ex_0_9
    rw [s25] at h
    revert h
    generalize x (9) 7 = u_9_7
    revert u_9_7
    decide
  have s27 : x (10) 0 = true := by
    have h := C_ex_0_10
    revert h
    generalize x (10) 0 = u_10_0
    generalize x (10) 7 = u_10_7
    revert u_10_0 u_10_7
    decide
  have s28 : x (10) 7 = true := by
    have h := C_ex_0_10
    rw [s27] at h
    revert h
    generalize x (10) 7 = u_10_7
    revert u_10_7
    decide
  have s29 : x (11) 0 = true := by
    have h := C_ex_0_11
    revert h
    generalize x (11) 0 = u_11_0
    generalize x (11) 7 = u_11_7
    revert u_11_0 u_11_7
    decide
  have s30 : x (11) 7 = true := by
    have h := C_ex_0_11
    rw [s29] at h
    revert h
    generalize x (11) 7 = u_11_7
    revert u_11_7
    decide
  have s31 : x (12) 0 = true := by
    have h := C_ex_0_12
    revert h
    generalize x (12) 0 = u_12_0
    generalize x (12) 7 = u_12_7
    revert u_12_0 u_12_7
    decide
  have s32 : x (12) 7 = true := by
    have h := C_ex_0_12
    rw [s31] at h
    revert h
    generalize x (12) 7 = u_12_7
    revert u_12_7
    decide
  have s33 : x (13) 0 = true := by
    have h := C_ex_0_13
    revert h
    generalize x (13) 0 = u_13_0
    generalize x (13) 7 = u_13_7
    revert u_13_0 u_13_7
    decide
  have s34 : x (13) 7 = true := by
    have h := C_ex_0_13
    rw [s33] at h
    revert h
    generalize x (13) 7 = u_13_7
    revert u_13_7
    decide
  have s35 : x (14) 0 = true := by
    have h := C_ex_0_14
    revert h
    generalize x (14) 0 = u_14_0
    generalize x (14) 7 = u_14_7
    revert u_14_0 u_14_7
    decide
  have s36 : x (14) 7 = true := by
    have h := C_ex_0_14
    rw [s35] at h
    revert h
    generalize x (14) 7 = u_14_7
    revert u_14_7
    decide
  have s37 : x (15) 0 = true := by
    have h := C_ex_0_15
    revert h
    generalize x (15) 0 = u_15_0
    generalize x (15) 7 = u_15_7
    revert u_15_0 u_15_7
    decide
  have s38 : x (15) 7 = true := by
    have h := C_ex_0_15
    rw [s37] at h
    revert h
    generalize x (15) 7 = u_15_7
    revert u_15_7
    decide
  have s39 : x (16) 0 = true := by
    have h := C_ex_0_16
    revert h
    generalize x (16) 0 = u_16_0
    generalize x (16) 7 = u_16_7
    revert u_16_0 u_16_7
    decide
  have s40 : x (16) 7 = true := by
    have h := C_ex_0_16
    rw [s39] at h
    revert h
    generalize x (16) 7 = u_16_7
    revert u_16_7
    decide
  have s41 : x (17) 0 = true := by
    have h := C_ex_0_17
    revert h
    generalize x (17) 0 = u_17_0
    generalize x (17) 7 = u_17_7
    revert u_17_0 u_17_7
    decide
  have s42 : x (17) 7 = true := by
    have h := C_ex_0_17
    rw [s41] at h
    revert h
    generalize x (17) 7 = u_17_7
    revert u_17_7
    decide
  have s43 : x (-1) 1 = true := by
    have h := C_ex_1_0
    rw [s8, h_0_6, s7] at h
    revert h
    generalize x (-1) 1 = u_m1_1
    revert u_m1_1
    decide
  have s44 : x (1) 6 = true := by
    have h := C_ex_1_1
    rw [s9, h_0_1, s3] at h
    revert h
    generalize x (1) 6 = u_1_6
    revert u_1_6
    decide
  have s45 : x (3) 4 = false := by
    have h := C_ex_2_3
    rw [s13, s44, h_0_3, s3] at h
    revert h
    generalize x (3) 4 = u_3_4
    generalize x (2) 1 = u_2_1
    generalize x (2) 5 = u_2_5
    generalize x (1) 2 = u_1_2
    revert u_3_4 u_2_1 u_2_5 u_1_2
    decide
  have s46 : x (1) 2 = false := by
    have h := C_ex_2_3
    rw [s13, s45, s44, h_0_3, s3] at h
    revert h
    generalize x (2) 1 = u_2_1
    generalize x (2) 5 = u_2_5
    generalize x (1) 2 = u_1_2
    revert u_2_1 u_2_5 u_1_2
    decide
  cases c47 : x (2) 1
  · have s48 : x (2) 5 = false := by
      have h := C_tight_2
      rw [s11, c47, s12] at h
      revert h
      generalize x (2) 2 = u_2_2
      generalize x (2) 3 = u_2_3
      generalize x (2) 4 = u_2_4
      generalize x (2) 5 = u_2_5
      generalize x (2) 6 = u_2_6
      revert u_2_2 u_2_3 u_2_4 u_2_5 u_2_6
      decide
    have s49 : x (3) 6 = true := by
      have h := C_ex_1_3
      rw [s13, c47, s12] at h
      revert h
      generalize x (3) 6 = u_3_6
      revert u_3_6
      decide
    have s50 : x (1) 1 = true := by
      have h := C_cov_5_2
      rw [s11, s48, s44, s1, s3] at h
      revert h
      generalize x (1) 1 = u_1_1
      revert u_1_1
      decide
    have s51 : x (3) 5 = true := by
      have h := C_cov_5_3
      rw [s13, c47, s46, s10] at h
      revert h
      generalize x (3) 5 = u_3_5
      generalize x (2) 6 = u_2_6
      revert u_3_5 u_2_6
      decide
    have s52 : x (3) 1 = true := by
      have h := C_tight_3
      rw [s13, s45, s51, s49, s14] at h
      revert h
      generalize x (3) 1 = u_3_1
      generalize x (3) 2 = u_3_2
      generalize x (3) 3 = u_3_3
      revert u_3_1 u_3_2 u_3_3
      decide
    have s53 : x (2) 6 = false := by
      have h := C_ex_1_2
      rw [s11, s50, s10] at h
      revert h
      generalize x (2) 6 = u_2_6
      revert u_2_6
      decide
    have s54 : x (4) 6 = false := by
      have h := C_ex_1_4
      rw [s15, s52, s14] at h
      revert h
      generalize x (4) 6 = u_4_6
      revert u_4_6
      decide
    have s55 : x (4) 4 = false := by
      have h := C_ex_2_4
      rw [s15, s52, s51, s53, s10] at h
      revert h
      generalize x (4) 4 = u_4_4
      generalize x (2) 2 = u_2_2
      generalize x (1) 3 = u_1_3
      revert u_4_4 u_2_2 u_1_3
      decide
    have s56 : x (1) 3 = false := by
      have h := C_ex_2_4
      rw [s15, s55, s52, s51, s53, s10] at h
      revert h
      generalize x (2) 2 = u_2_2
      generalize x (1) 3 = u_1_3
      revert u_2_2 u_1_3
      decide
    have s57 : x (4) 3 = true := by
      have h := C_cov_3_4
      rw [s15, s52, s45, s48, s56, s44, h_0_4, s3] at h
      revert h
      generalize x (4) 3 = u_4_3
      generalize x (2) 2 = u_2_2
      revert u_4_3 u_2_2
      decide
    have s58 : x (2) 2 = false := by
      have h := C_tight_2
      rw [s11, c47, s48, s53, s12] at h
      revert h
      generalize x (2) 2 = u_2_2
      generalize x (2) 3 = u_2_3
      generalize x (2) 4 = u_2_4
      revert u_2_2 u_2_3 u_2_4
      decide
    have s59 : x (4) 2 = false := by
      have h := C_tight_4
      rw [s15, s57, s55, s54, s16] at h
      revert h
      generalize x (4) 1 = u_4_1
      generalize x (4) 2 = u_4_2
      generalize x (4) 5 = u_4_5
      revert u_4_1 u_4_2 u_4_5
      decide
    have s60 : x (7) 4 = false := by
      have h := C_ex_2_7
      rw [s21, s57, s16] at h
      revert h
      generalize x (7) 4 = u_7_4
      generalize x (6) 1 = u_6_1
      generalize x (6) 5 = u_6_5
      generalize x (5) 2 = u_5_2
      generalize x (5) 6 = u_5_6
      revert u_7_4 u_6_1 u_6_5 u_5_2 u_5_6
      decide
    cases c61 : x (6) 1
    · have s62 : x (6) 5 = false := by
        have h := C_tight_6
        rw [s19, c61, s20] at h
        revert h
        generalize x (6) 2 = u_6_2
        generalize x (6) 3 = u_6_3
        generalize x (6) 4 = u_6_4
        generalize x (6) 5 = u_6_5
        generalize x (6) 6 = u_6_6
        revert u_6_2 u_6_3 u_6_4 u_6_5 u_6_6
        decide
      have s63 : x (7) 6 = true := by
        have h := C_ex_1_7
        rw [s21, c61, s20] at h
        revert h
        generalize x (7) 6 = u_7_6
        revert u_7_6
        decide
      have s64 : x (5) 1 = true := by
        have h := C_cov_5_6
        rw [s19, s62, s59, s16] at h
        revert h
        generalize x (5) 1 = u_5_1
        generalize x (5) 6 = u_5_6
        revert u_5_1 u_5_6
        decide
      have s65 : x (5) 6 = true := by
        have h := C_cov_5_6
        rw [s19, s62, s64, s59, s16] at h
        revert h
        generalize x (5) 6 = u_5_6
        revert u_5_6
        decide
      have s66 : x (4) 1 = false := by
        have h := C_ex_1_5
        rw [s17, s65, s16] at h
        revert h
        generalize x (4) 1 = u_4_1
        revert u_4_1
        decide
      have s67 : x (6) 6 = false := by
        have h := C_ex_1_6
        rw [s19, s64, s18] at h
        revert h
        generalize x (6) 6 = u_6_6
        revert u_6_6
        decide
      have s68 : x (5) 2 = false := by
        have h := C_ex_2_7
        rw [s21, s60, c61, s62, s65, s57, s16] at h
        revert h
        generalize x (5) 2 = u_5_2
        revert u_5_2
        decide
      have s69 : x (1) 5 = true := by
        have h := C_cov_1_6
        rw [s19, c61, s64, s68, s59, s57, s45, s48, s44, h_0_6, s3] at h
        revert h
        generalize x (3) 3 = u_3_3
        generalize x (2) 4 = u_2_4
        generalize x (1) 5 = u_1_5
        revert u_3_3 u_2_4 u_1_5
        decide
      have s70 : x (1) 4 = true := by
        have h := C_cov_2_5
        rw [s17, s68, s66, s57, s45, s48, s44, s2, s3] at h
        revert h
        generalize x (3) 2 = u_3_2
        generalize x (2) 3 = u_2_3
        generalize x (1) 4 = u_1_4
        revert u_3_2 u_2_3 u_1_4
        decide
      have s71 : x (7) 3 = true := by
        have h := C_cov_3_7
        rw [s21, c61, s68, s57, s54, s45, s14] at h
        revert h
        generalize x (7) 3 = u_7_3
        generalize x (6) 4 = u_6_4
        generalize x (5) 5 = u_5_5
        revert u_7_3 u_6_4 u_5_5
        decide
      have s72 : x (7) 5 = true := by
        have h := C_cov_5_7
        rw [s21, c61, s67, s68, s18] at h
        revert h
        generalize x (7) 5 = u_7_5
        revert u_7_5
        decide
      have s73 : x (4) 5 = false := by
        have h := C_tight_4
        rw [s15, s66, s59, s57, s55, s54, s16] at h
        revert h
        generalize x (4) 5 = u_4_5
        revert u_4_5
        decide
      have s74 : x (6) 2 = false := by
        have h := C_tight_6
        rw [s19, c61, s62, s67, s20] at h
        revert h
        generalize x (6) 2 = u_6_2
        generalize x (6) 3 = u_6_3
        generalize x (6) 4 = u_6_4
        revert u_6_2 u_6_3 u_6_4
        decide
      have s75 : x (7) 1 = true := by
        have h := C_tight_7
        rw [s21, s71, s60, s72, s63, s22] at h
        revert h
        generalize x (7) 1 = u_7_1
        generalize x (7) 2 = u_7_2
        revert u_7_1 u_7_2
        decide
      have s76 : x (8) 6 = false := by
        have h := C_ex_1_8
        rw [s23, s75, s22] at h
        revert h
        generalize x (8) 6 = u_8_6
        revert u_8_6
        decide
      have s77 : x (-2) 3 = false := by
        have h := C_ex_2_1
        rw [s9, s70, h_0_1, s2, s5] at h
        revert h
        generalize x (-1) 2 = u_m1_2
        generalize x (-1) 6 = u_m1_6
        generalize x (-2) 3 = u_m2_3
        revert u_m1_2 u_m1_6 u_m2_3
        decide
      have s78 : x (2) 4 = false := by
        have h := C_ex_2_2
        rw [s11, s50, s69, s1, h_0_6, s7] at h
        revert h
        generalize x (2) 4 = u_2_4
        generalize x (-1) 3 = u_m1_3
        revert u_2_4 u_m1_3
        decide
      have s79 : x (-1) 3 = false := by
        have h := C_ex_2_2
        rw [s11, s78, s50, s69, s1, h_0_6, s7] at h
        revert h
        generalize x (-1) 3 = u_m1_3
        revert u_m1_3
        decide
      have s80 : x (8) 4 = false := by
        have h := C_ex_2_8
        rw [s23, s75, s72, s74, s67, s18] at h
        revert h
        generalize x (8) 4 = u_8_4
        generalize x (5) 3 = u_5_3
        revert u_8_4 u_5_3
        decide
      have s81 : x (5) 3 = false := by
        have h := C_ex_2_8
        rw [s23, s80, s75, s72, s74, s67, s18] at h
        revert h
        generalize x (5) 3 = u_5_3
        revert u_5_3
        decide
      have s82 : x (10) 4 = false := by
        have h := C_ex_2_10
        rw [s27, s76, s71, s22] at h
        revert h
        generalize x (10) 4 = u_10_4
        generalize x (9) 1 = u_9_1
        generalize x (9) 5 = u_9_5
        generalize x (8) 2 = u_8_2
        revert u_10_4 u_9_1 u_9_5 u_8_2
        decide
      have s83 : x (7) 2 = true := by
        have h := C_cov_2_7
        rw [s21, c61, s68, s57, s73, s45, s49, s48, s12] at h
        revert h
        generalize x (7) 2 = u_7_2
        generalize x (6) 3 = u_6_3
        generalize x (5) 4 = u_5_4
        revert u_7_2 u_6_3 u_5_4
        decide
      have s84 : x (8) 3 = true := by
        have h := C_cov_3_8
        rw [s23, s75, s60, s74, s62, s81, s65, s55, s16] at h
        revert h
        generalize x (8) 3 = u_8_3
        revert u_8_3
        decide
      have s85 : x (8) 2 = false := by
        have h := C_tight_8
        rw [s23, s84, s80, s76, s24] at h
        revert h
        generalize x (8) 1 = u_8_1
        generalize x (8) 2 = u_8_2
        generalize x (8) 5 = u_8_5
        revert u_8_1 u_8_2 u_8_5
        decide
      have s86 : x (9) 4 = false := by
        have h := C_ex_2_9
        rw [s25, s83, s63, s20] at h
        revert h
        generalize x (9) 4 = u_9_4
        generalize x (8) 1 = u_8_1
        generalize x (8) 5 = u_8_5
        generalize x (6) 3 = u_6_3
        revert u_9_4 u_8_1 u_8_5 u_6_3
        decide
      have s87 : x (6) 3 = false := by
        have h := C_ex_2_9
        rw [s25, s86, s83, s63, s20] at h
        revert h
        generalize x (8) 1 = u_8_1
        generalize x (8) 5 = u_8_5
        generalize x (6) 3 = u_6_3
        revert u_8_1 u_8_5 u_6_3
        decide
      have s88 : x (11) 4 = false := by
        have h := C_ex_2_11
        rw [s29, s84, s24] at h
        revert h
        generalize x (11) 4 = u_11_4
        generalize x (10) 1 = u_10_1
        generalize x (10) 5 = u_10_5
        generalize x (9) 2 = u_9_2
        generalize x (9) 6 = u_9_6
        revert u_11_4 u_10_1 u_10_5 u_9_2 u_9_6
        decide
      cases c89 : x (10) 1
      · have s90 : x (10) 5 = false := by
          have h := C_tight_10
          rw [s27, c89, s82, s28] at h
          revert h
          generalize x (10) 2 = u_10_2
          generalize x (10) 3 = u_10_3
          generalize x (10) 5 = u_10_5
          generalize x (10) 6 = u_10_6
          revert u_10_2 u_10_3 u_10_5 u_10_6
          decide
        have s91 : x (11) 6 = true := by
          have h := C_ex_1_11
          rw [s29, c89, s28] at h
          revert h
          generalize x (11) 6 = u_11_6
          revert u_11_6
          decide
        have s92 : x (9) 1 = true := by
          have h := C_cov_5_10
          rw [s27, s90, s85, s24] at h
          revert h
          generalize x (9) 1 = u_9_1
          generalize x (9) 6 = u_9_6
          revert u_9_1 u_9_6
          decide
        have s93 : x (9) 6 = true := by
          have h := C_cov_5_10
          rw [s27, s90, s92, s85, s24] at h
          revert h
          generalize x (9) 6 = u_9_6
          revert u_9_6
          decide
        have s94 : x (8) 1 = false := by
          have h := C_ex_1_9
          rw [s25, s93, s24] at h
          revert h
          generalize x (8) 1 = u_8_1
          revert u_8_1
          decide
        have s95 : x (10) 6 = false := by
          have h := C_ex_1_10
          rw [s27, s92, s26] at h
          revert h
          generalize x (10) 6 = u_10_6
          revert u_10_6
          decide
        have s96 : x (9) 5 = false := by
          have h := C_ex_2_10
          rw [s27, s82, s92, s85, s76, s71, s22] at h
          revert h
          generalize x (9) 5 = u_9_5
          revert u_9_5
          decide
        have s97 : x (9) 2 = false := by
          have h := C_ex_2_11
          rw [s29, s88, c89, s90, s93, s84, s24] at h
          revert h
          generalize x (9) 2 = u_9_2
          revert u_9_2
          decide
        have s98 : x (5) 5 = true := by
          have h := C_cov_1_10
          rw [s27, c89, s92, s97, s85, s84, s71, s60, s62, s65, s54, s16] at h
          revert h
          generalize x (6) 4 = u_6_4
          generalize x (5) 5 = u_5_5
          revert u_6_4 u_5_5
          decide
        have s99 : x (5) 4 = true := by
          have h := C_cov_2_9
          rw [s25, s97, s94, s84, s83, s60, s87, s62, s65, s73, s16] at h
          revert h
          generalize x (5) 4 = u_5_4
          revert u_5_4
          decide
        have s100 : x (11) 3 = true := by
          have h := C_cov_3_11
          rw [s29, c89, s82, s97, s96, s84, s76, s60, s22] at h
          revert h
          generalize x (11) 3 = u_11_3
          revert u_11_3
          decide
        have s101 : x (11) 5 = true := by
          have h := C_cov_5_11
          rw [s29, c89, s95, s97, s26] at h
          revert h
          generalize x (11) 5 = u_11_5
          revert u_11_5
          decide
        have s102 : x (8) 5 = false := by
          have h := C_tight_8
          rw [s23, s94, s85, s84, s80, s76, s24] at h
          revert h
          generalize x (8) 5 = u_8_5
          revert u_8_5
          decide
        have s103 : x (10) 2 = false := by
          have h := C_tight_10
          rw [s27, c89, s82, s90, s95, s28] at h
          revert h
          generalize x (10) 2 = u_10_2
          generalize x (10) 3 = u_10_3
          revert u_10_2 u_10_3
          decide
        have s104 : x (11) 1 = true := by
          have h := C_tight_11
          rw [s29, s100, s88, s101, s91, s30] at h
          revert h
          generalize x (11) 1 = u_11_1
          generalize x (11) 2 = u_11_2
          revert u_11_1 u_11_2
          decide
        have s105 : x (12) 6 = false := by
          have h := C_ex_1_12
          rw [s31, s104, s30] at h
          revert h
          generalize x (12) 6 = u_12_6
          revert u_12_6
          decide
        have s106 : x (3) 2 = false := by
          have h := C_ex_2_5
          rw [s17, s99, s66, s73, s49, s12] at h
          revert h
          generalize x (3) 2 = u_3_2
          generalize x (2) 3 = u_2_3
          revert u_3_2 u_2_3
          decide
        have s107 : x (2) 3 = false := by
          have h := C_ex_2_5
          rw [s17, s99, s66, s73, s106, s49, s12] at h
          revert h
          generalize x (2) 3 = u_2_3
          revert u_2_3
          decide
        have s108 : x (6) 4 = false := by
          have h := C_ex_2_6
          rw [s19, s64, s98, s59, s54, s14] at h
          revert h
          generalize x (6) 4 = u_6_4
          generalize x (3) 3 = u_3_3
          revert u_6_4 u_3_3
          decide
        have s109 : x (3) 3 = false := by
          have h := C_ex_2_6
          rw [s19, s108, s64, s98, s59, s54, s14] at h
          revert h
          generalize x (3) 3 = u_3_3
          revert u_3_3
          decide
        have s110 : x (12) 4 = false := by
          have h := C_ex_2_12
          rw [s31, s104, s101, s103, s95, s26] at h
          revert h
          generalize x (12) 4 = u_12_4
          generalize x (9) 3 = u_9_3
          revert u_12_4 u_9_3
          decide
        have s111 : x (9) 3 = false := by
          have h := C_ex_2_12
          rw [s31, s110, s104, s101, s103, s95, s26] at h
          revert h
          generalize x (9) 3 = u_9_3
          revert u_9_3
          decide
        have s112 : x (14) 4 = false := by
          have h := C_ex_2_14
          rw [s35, s105, s100, s30] at h
          revert h
          generalize x (14) 4 = u_14_4
          generalize x (13) 1 = u_13_1
          generalize x (13) 5 = u_13_5
          generalize x (12) 2 = u_12_2
          revert u_14_4 u_13_1 u_13_5 u_12_2
          decide
        have s113 : x (-1) 5 = true := by
          have h := C_cov_2_4
          rw [s15, s59, s52, s109, s58, s78, s56, s69, h_0_4, h_0_6, s7] at h
          revert h
          generalize x (-1) 5 = u_m1_5
          revert u_m1_5
          decide
        have s114 : x (11) 2 = true := by
          have h := C_cov_2_11
          rw [s29, c89, s97, s86, s84, s102, s60, s63, s62, s20] at h
          revert h
          generalize x (11) 2 = u_11_2
          generalize x (10) 3 = u_10_3
          revert u_11_2 u_10_3
          decide
        have s115 : x (-1) 4 = true := by
          have h := C_cov_3_3
          rw [s13, s109, c47, s78, s46, s69, h_0_3, h_0_6, s7] at h
          revert h
          generalize x (-1) 4 = u_m1_4
          revert u_m1_4
          decide
        have s116 : x (12) 3 = true := by
          have h := C_cov_3_12
          rw [s31, s104, s88, s103, s90, s111, s93, s80, s24] at h
          revert h
          generalize x (12) 3 = u_12_3
          revert u_12_3
          decide
        have s117 : x (12) 2 = false := by
          have h := C_tight_12
          rw [s31, s116, s110, s105, s32] at h
          revert h
          generalize x (12) 1 = u_12_1
          generalize x (12) 2 = u_12_2
          generalize x (12) 5 = u_12_5
          revert u_12_1 u_12_2 u_12_5
          decide
        have s118 : x (13) 4 = false := by
          have h := C_ex_2_13
          rw [s33, s114, s91, s28] at h
          revert h
          generalize x (13) 4 = u_13_4
          generalize x (12) 1 = u_12_1
          generalize x (12) 5 = u_12_5
          generalize x (10) 3 = u_10_3
          revert u_13_4 u_12_1 u_12_5 u_10_3
          decide
        have s119 : x (10) 3 = false := by
          have h := C_ex_2_13
          rw [s33, s118, s114, s91, s28] at h
          revert h
          generalize x (12) 1 = u_12_1
          generalize x (12) 5 = u_12_5
          generalize x (10) 3 = u_10_3
          revert u_12_1 u_12_5 u_10_3
          decide
        have s120 : x (15) 4 = false := by
          have h := C_ex_2_15
          rw [s37, s116, s32] at h
          revert h
          generalize x (15) 4 = u_15_4
          generalize x (14) 1 = u_14_1
          generalize x (14) 5 = u_14_5
          generalize x (13) 2 = u_13_2
          generalize x (13) 6 = u_13_6
          revert u_15_4 u_14_1 u_14_5 u_13_2 u_13_6
          decide
        cases c121 : x (12) 1
        · have s122 : x (12) 5 = false := by
            have h := C_tight_12
            rw [s31, c121, s117, s116, s110, s105, s32] at h
            revert h
            generalize x (12) 5 = u_12_5
            revert u_12_5
            decide
          have s123 : x (13) 6 = true := by
            have h := C_ex_1_13
            rw [s33, c121, s32] at h
            revert h
            generalize x (13) 6 = u_13_6
            revert u_13_6
            decide
          have s124 : x (13) 2 = false := by
            have h := C_ex_2_15
            rw [s37, s120, s123, s116, s32] at h
            revert h
            generalize x (14) 1 = u_14_1
            generalize x (14) 5 = u_14_5
            generalize x (13) 2 = u_13_2
            revert u_14_1 u_14_5 u_13_2
            decide
          have s125 : x (14) 1 = true := by
            have h := C_cov_1_14
            rw [s35, s124, s117, s116, s100, s88, s82, s90, s96, s93, s76, s24] at h
            revert h
            generalize x (14) 1 = u_14_1
            generalize x (13) 1 = u_13_1
            revert u_14_1 u_13_1
            decide
          have h := C_cov_2_13
          rw [s33, s124, c121, s116, s114, s88, s119, s90, s86, s93, s102, s24] at h
          revert h
          decide
        · have s126 : x (13) 6 = false := by
            have h := C_ex_1_13
            rw [s33, c121, s32] at h
            revert h
            generalize x (13) 6 = u_13_6
            revert u_13_6
            decide
          have s127 : x (12) 5 = false := by
            have h := C_ex_2_13
            rw [s33, s118, c121, s114, s91, s119, s28] at h
            revert h
            generalize x (12) 5 = u_12_5
            revert u_12_5
            decide
          have s128 : x (14) 5 = true := by
            have h := C_cov_5_14
            rw [s35, s126, s117, s32] at h
            revert h
            generalize x (14) 5 = u_14_5
            generalize x (13) 1 = u_13_1
            revert u_14_5 u_13_1
            decide
          have s129 : x (13) 2 = false := by
            have h := C_tight_13
            rw [s33, s118, s126, s34] at h
            revert h
            generalize x (13) 1 = u_13_1
            generalize x (13) 2 = u_13_2
            generalize x (13) 3 = u_13_3
            generalize x (13) 5 = u_13_5
            revert u_13_1 u_13_2 u_13_3 u_13_5
            decide
          have s130 : x (14) 1 = true := by
            have h := C_tight_14
            rw [s35, s112, s128, s36] at h
            revert h
            generalize x (14) 1 = u_14_1
            generalize x (14) 2 = u_14_2
            generalize x (14) 3 = u_14_3
            generalize x (14) 6 = u_14_6
            revert u_14_1 u_14_2 u_14_3 u_14_6
            decide
          have s131 : x (15) 6 = false := by
            have h := C_ex_1_15
            rw [s37, s130, s36] at h
            revert h
            generalize x (15) 6 = u_15_6
            revert u_15_6
            decide
          have h := C_ex_2_15
          rw [s37, s120, s130, s128, s129, s126, s116, s32] at h
          revert h
          decide
      · have s132 : x (11) 6 = false := by
          have h := C_ex_1_11
          rw [s29, c89, s28] at h
          revert h
          generalize x (11) 6 = u_11_6
          revert u_11_6
          decide
        have s133 : x (10) 5 = false := by
          have h := C_ex_2_11
          rw [s29, s88, c89, s84, s24] at h
          revert h
          generalize x (10) 5 = u_10_5
          generalize x (9) 2 = u_9_2
          generalize x (9) 6 = u_9_6
          revert u_10_5 u_9_2 u_9_6
          decide
        have s134 : x (9) 1 = true := by
          have h := C_cov_5_10
          rw [s27, s133, s85, s24] at h
          revert h
          generalize x (9) 1 = u_9_1
          generalize x (9) 6 = u_9_6
          revert u_9_1 u_9_6
          decide
        have s135 : x (9) 6 = true := by
          have h := C_cov_5_10
          rw [s27, s133, s134, s85, s24] at h
          revert h
          generalize x (9) 6 = u_9_6
          revert u_9_6
          decide
        have s136 : x (11) 2 = false := by
          have h := C_tight_11
          rw [s29, s88, s132, s30] at h
          revert h
          generalize x (11) 1 = u_11_1
          generalize x (11) 2 = u_11_2
          generalize x (11) 3 = u_11_3
          generalize x (11) 5 = u_11_5
          revert u_11_1 u_11_2 u_11_3 u_11_5
          decide
        have s137 : x (8) 1 = false := by
          have h := C_ex_1_9
          rw [s25, s135, s24] at h
          revert h
          generalize x (8) 1 = u_8_1
          revert u_8_1
          decide
        have s138 : x (10) 6 = false := by
          have h := C_ex_1_10
          rw [s27, s134, s26] at h
          revert h
          generalize x (10) 6 = u_10_6
          revert u_10_6
          decide
        have s139 : x (9) 5 = false := by
          have h := C_ex_2_10
          rw [s27, s82, s134, s85, s76, s71, s22] at h
          revert h
          generalize x (9) 5 = u_9_5
          revert u_9_5
          decide
        have s140 : x (9) 2 = false := by
          have h := C_ex_2_11
          rw [s29, s88, c89, s133, s135, s84, s24] at h
          revert h
          generalize x (9) 2 = u_9_2
          revert u_9_2
          decide
        have s141 : x (5) 4 = true := by
          have h := C_cov_2_9
          rw [s25, s140, s137, s84, s83, s60, s87, s62, s65, s73, s16] at h
          revert h
          generalize x (5) 4 = u_5_4
          revert u_5_4
          decide
        have s142 : x (11) 3 = true := by
          have h := C_cov_3_11
          rw [s29, c89, s82, s140, s139, s84, s76, s60, s22] at h
          revert h
          generalize x (11) 3 = u_11_3
          revert u_11_3
          decide
        have s143 : x (11) 5 = true := by
          have h := C_cov_5_11
          rw [s29, c89, s138, s140, s26] at h
          revert h
          generalize x (11) 5 = u_11_5
          revert u_11_5
          decide
        have s144 : x (8) 5 = false := by
          have h := C_tight_8
          rw [s23, s137, s85, s84, s80, s76, s24] at h
          revert h
          generalize x (8) 5 = u_8_5
          revert u_8_5
          decide
        have s145 : x (10) 2 = false := by
          have h := C_tight_10
          rw [s27, c89, s82, s133, s138, s28] at h
          revert h
          generalize x (10) 2 = u_10_2
          generalize x (10) 3 = u_10_3
          revert u_10_2 u_10_3
          decide
        have s146 : x (11) 1 = true := by
          have h := C_tight_11
          rw [s29, s136, s142, s88, s143, s132, s30] at h
          revert h
          generalize x (11) 1 = u_11_1
          revert u_11_1
          decide
        have s147 : x (12) 6 = false := by
          have h := C_ex_1_12
          rw [s31, s146, s30] at h
          revert h
          generalize x (12) 6 = u_12_6
          revert u_12_6
          decide
        have s148 : x (3) 2 = false := by
          have h := C_ex_2_5
          rw [s17, s141, s66, s73, s49, s12] at h
          revert h
          generalize x (3) 2 = u_3_2
          generalize x (2) 3 = u_2_3
          revert u_3_2 u_2_3
          decide
        have s149 : x (2) 3 = false := by
          have h := C_ex_2_5
          rw [s17, s141, s66, s73, s148, s49, s12] at h
          revert h
          generalize x (2) 3 = u_2_3
          revert u_2_3
          decide
        have s150 : x (12) 4 = false := by
          have h := C_ex_2_12
          rw [s31, s146, s143, s145, s138, s26] at h
          revert h
          generalize x (12) 4 = u_12_4
          generalize x (9) 3 = u_9_3
          revert u_12_4 u_9_3
          decide
        have s151 : x (9) 3 = false := by
          have h := C_ex_2_12
          rw [s31, s150, s146, s143, s145, s138, s26] at h
          revert h
          generalize x (9) 3 = u_9_3
          revert u_9_3
          decide
        have s152 : x (14) 4 = false := by
          have h := C_ex_2_14
          rw [s35, s147, s142, s30] at h
          revert h
          generalize x (14) 4 = u_14_4
          generalize x (13) 1 = u_13_1
          generalize x (13) 5 = u_13_5
          generalize x (12) 2 = u_12_2
          revert u_14_4 u_13_1 u_13_5 u_12_2
          decide
        have s153 : x (10) 3 = true := by
          have h := C_cov_2_11
          rw [s29, s136, c89, s140, s86, s84, s144, s60, s63, s62, s20] at h
          revert h
          generalize x (10) 3 = u_10_3
          revert u_10_3
          decide
        have s154 : x (12) 3 = true := by
          have h := C_cov_3_12
          rw [s31, s146, s88, s145, s133, s151, s135, s80, s24] at h
          revert h
          generalize x (12) 3 = u_12_3
          revert u_12_3
          decide
        have s155 : x (13) 3 = true := by
          have h := C_cov_3_13
          rw [s33, s150, s136, s143, s153, s138, s86, s26] at h
          revert h
          generalize x (13) 3 = u_13_3
          generalize x (12) 1 = u_12_1
          revert u_13_3 u_12_1
          decide
        have s156 : x (5) 5 = true := by
          have h := C_cov_5_5
          rw [s17, s66, s54, s148, s14] at h
          revert h
          generalize x (5) 5 = u_5_5
          revert u_5_5
          decide
        have s157 : x (12) 5 = true := by
          have h := C_cov_5_12
          rw [s31, s146, s132, s145, s28] at h
          revert h
          generalize x (12) 5 = u_12_5
          revert u_12_5
          decide
        have s158 : x (13) 5 = true := by
          have h := C_cov_5_13
          rw [s33, s147, s136, s30] at h
          revert h
          generalize x (13) 5 = u_13_5
          generalize x (12) 1 = u_12_1
          revert u_13_5 u_12_1
          decide
        have s159 : x (12) 1 = true := by
          have h := C_tight_12
          rw [s31, s154, s150, s157, s147, s32] at h
          revert h
          generalize x (12) 1 = u_12_1
          generalize x (12) 2 = u_12_2
          revert u_12_1 u_12_2
          decide
        have s160 : x (12) 2 = false := by
          have h := C_tight_12
          rw [s31, s159, s154, s150, s157, s147, s32] at h
          revert h
          generalize x (12) 2 = u_12_2
          revert u_12_2
          decide
        have s161 : x (13) 1 = true := by
          have h := C_tight_13
          rw [s33, s155, s158, s34] at h
          revert h
          generalize x (13) 1 = u_13_1
          generalize x (13) 2 = u_13_2
          generalize x (13) 4 = u_13_4
          generalize x (13) 6 = u_13_6
          revert u_13_1 u_13_2 u_13_4 u_13_6
          decide
        have s162 : x (13) 6 = false := by
          have h := C_ex_1_13
          rw [s33, s159, s32] at h
          revert h
          generalize x (13) 6 = u_13_6
          revert u_13_6
          decide
        have s163 : x (14) 6 = false := by
          have h := C_ex_1_14
          rw [s35, s161, s34] at h
          revert h
          generalize x (14) 6 = u_14_6
          revert u_14_6
          decide
        have s164 : x (6) 4 = false := by
          have h := C_ex_2_6
          rw [s19, s64, s156, s59, s54, s14] at h
          revert h
          generalize x (6) 4 = u_6_4
          generalize x (3) 3 = u_3_3
          revert u_6_4 u_3_3
          decide
        have s165 : x (3) 3 = false := by
          have h := C_ex_2_6
          rw [s19, s164, s64, s156, s59, s54, s14] at h
          revert h
          generalize x (3) 3 = u_3_3
          revert u_3_3
          decide
        have h := C_ex_2_13
        rw [s33, s159, s157, s136, s132, s153, s28] at h
        revert h
        generalize x (13) 4 = u_13_4
        revert u_13_4
        decide
    · have s166 : x (7) 6 = false := by
        have h := C_ex_1_7
        rw [s21, c61, s20] at h
        revert h
        generalize x (7) 6 = u_7_6
        revert u_7_6
        decide
      have s167 : x (6) 5 = false := by
        have h := C_ex_2_7
        rw [s21, s60, c61, s57, s16] at h
        revert h
        generalize x (6) 5 = u_6_5
        generalize x (5) 2 = u_5_2
        generalize x (5) 6 = u_5_6
        revert u_6_5 u_5_2 u_5_6
        decide
      have s168 : x (5) 1 = true := by
        have h := C_cov_5_6
        rw [s19, s167, s59, s16] at h
        revert h
        generalize x (5) 1 = u_5_1
        generalize x (5) 6 = u_5_6
        revert u_5_1 u_5_6
        decide
      have s169 : x (5) 6 = true := by
        have h := C_cov_5_6
        rw [s19, s167, s168, s59, s16] at h
        revert h
        generalize x (5) 6 = u_5_6
        revert u_5_6
        decide
      have s170 : x (7) 2 = false := by
        have h := C_tight_7
        rw [s21, s60, s166, s22] at h
        revert h
        generalize x (7) 1 = u_7_1
        generalize x (7) 2 = u_7_2
        generalize x (7) 3 = u_7_3
        generalize x (7) 5 = u_7_5
        revert u_7_1 u_7_2 u_7_3 u_7_5
        decide
      have s171 : x (4) 1 = false := by
        have h := C_ex_1_5
        rw [s17, s169, s16] at h
        revert h
        generalize x (4) 1 = u_4_1
        revert u_4_1
        decide
      have s172 : x (6) 6 = false := by
        have h := C_ex_1_6
        rw [s19, s168, s18] at h
        revert h
        generalize x (6) 6 = u_6_6
        revert u_6_6
        decide
      have s173 : x (5) 2 = false := by
        have h := C_ex_2_7
        rw [s21, s60, c61, s167, s169, s57, s16] at h
        revert h
        generalize x (5) 2 = u_5_2
        revert u_5_2
        decide
      have s174 : x (1) 4 = true := by
        have h := C_cov_2_5
        rw [s17, s173, s171, s57, s45, s48, s44, s2, s3] at h
        revert h
        generalize x (3) 2 = u_3_2
        generalize x (2) 3 = u_2_3
        generalize x (1) 4 = u_1_4
        revert u_3_2 u_2_3 u_1_4
        decide
      have s175 : x (7) 5 = true := by
        have h := C_cov_5_7
        rw [s21, c61, s172, s173, s18] at h
        revert h
        generalize x (7) 5 = u_7_5
        revert u_7_5
        decide
      have s176 : x (4) 5 = false := by
        have h := C_tight_4
        rw [s15, s171, s59, s57, s55, s54, s16] at h
        revert h
        generalize x (4) 5 = u_4_5
        revert u_4_5
        decide
      have s177 : x (6) 2 = false := by
        have h := C_tight_6
        rw [s19, c61, s167, s172, s20] at h
        revert h
        generalize x (6) 2 = u_6_2
        generalize x (6) 3 = u_6_3
        generalize x (6) 4 = u_6_4
        revert u_6_2 u_6_3 u_6_4
        decide
      have s178 : x (7) 1 = true := by
        have h := C_tight_7
        rw [s21, s170, s60, s175, s166, s22] at h
        revert h
        generalize x (7) 1 = u_7_1
        generalize x (7) 3 = u_7_3
        revert u_7_1 u_7_3
        decide
      have s179 : x (8) 6 = false := by
        have h := C_ex_1_8
        rw [s23, s178, s22] at h
        revert h
        generalize x (8) 6 = u_8_6
        revert u_8_6
        decide
      have s180 : x (-2) 3 = false := by
        have h := C_ex_2_1
        rw [s9, s174, h_0_1, s2, s5] at h
        revert h
        generalize x (-1) 2 = u_m1_2
        generalize x (-1) 6 = u_m1_6
        generalize x (-2) 3 = u_m2_3
        revert u_m1_2 u_m1_6 u_m2_3
        decide
      have s181 : x (8) 4 = false := by
        have h := C_ex_2_8
        rw [s23, s178, s175, s177, s172, s18] at h
        revert h
        generalize x (8) 4 = u_8_4
        generalize x (5) 3 = u_5_3
        revert u_8_4 u_5_3
        decide
      have s182 : x (5) 3 = false := by
        have h := C_ex_2_8
        rw [s23, s181, s178, s175, s177, s172, s18] at h
        revert h
        generalize x (5) 3 = u_5_3
        revert u_5_3
        decide
      have s183 : x (6) 3 = true := by
        have h := C_cov_2_7
        rw [s21, s170, c61, s173, s57, s176, s45, s49, s48, s12] at h
        revert h
        generalize x (6) 3 = u_6_3
        generalize x (5) 4 = u_5_4
        revert u_6_3 u_5_4
        decide
      have s184 : x (8) 3 = true := by
        have h := C_cov_3_8
        rw [s23, s178, s60, s177, s167, s182, s169, s55, s16] at h
        revert h
        generalize x (8) 3 = u_8_3
        revert u_8_3
        decide
      have s185 : x (8) 5 = true := by
        have h := C_cov_5_8
        rw [s23, s178, s166, s177, s20] at h
        revert h
        generalize x (8) 5 = u_8_5
        revert u_8_5
        decide
      have s186 : x (9) 5 = true := by
        have h := C_cov_5_9
        rw [s25, s179, s170, s22] at h
        revert h
        generalize x (9) 5 = u_9_5
        generalize x (8) 1 = u_8_1
        revert u_9_5 u_8_1
        decide
      have s187 : x (8) 1 = true := by
        have h := C_tight_8
        rw [s23, s184, s181, s185, s179, s24] at h
        revert h
        generalize x (8) 1 = u_8_1
        generalize x (8) 2 = u_8_2
        revert u_8_1 u_8_2
        decide
      have s188 : x (8) 2 = false := by
        have h := C_tight_8
        rw [s23, s187, s184, s181, s185, s179, s24] at h
        revert h
        generalize x (8) 2 = u_8_2
        revert u_8_2
        decide
      have s189 : x (9) 1 = true := by
        have h := C_tight_9
        rw [s25, s186, s26] at h
        revert h
        generalize x (9) 1 = u_9_1
        generalize x (9) 2 = u_9_2
        generalize x (9) 3 = u_9_3
        generalize x (9) 4 = u_9_4
        generalize x (9) 6 = u_9_6
        revert u_9_1 u_9_2 u_9_3 u_9_4 u_9_6
        decide
      have s190 : x (9) 6 = false := by
        have h := C_ex_1_9
        rw [s25, s187, s24] at h
        revert h
        generalize x (9) 6 = u_9_6
        revert u_9_6
        decide
      have s191 : x (10) 6 = false := by
        have h := C_ex_1_10
        rw [s27, s189, s26] at h
        revert h
        generalize x (10) 6 = u_10_6
        revert u_10_6
        decide
      have h := C_ex_2_9
      rw [s25, s187, s185, s170, s166, s183, s20] at h
      revert h
      generalize x (9) 4 = u_9_4
      revert u_9_4
      decide
  · have s192 : x (3) 6 = false := by
      have h := C_ex_1_3
      rw [s13, c47, s12] at h
      revert h
      generalize x (3) 6 = u_3_6
      revert u_3_6
      decide
    have s193 : x (2) 5 = false := by
      have h := C_ex_2_3
      rw [s13, s45, c47, s46, s44, h_0_3, s3] at h
      revert h
      generalize x (2) 5 = u_2_5
      revert u_2_5
      decide
    have s194 : x (1) 1 = true := by
      have h := C_cov_5_2
      rw [s11, s193, s44, s1, s3] at h
      revert h
      generalize x (1) 1 = u_1_1
      revert u_1_1
      decide
    have s195 : x (3) 2 = false := by
      have h := C_tight_3
      rw [s13, s45, s192, s14] at h
      revert h
      generalize x (3) 1 = u_3_1
      generalize x (3) 2 = u_3_2
      generalize x (3) 3 = u_3_3
      generalize x (3) 5 = u_3_5
      revert u_3_1 u_3_2 u_3_3 u_3_5
      decide
    have s196 : x (2) 6 = false := by
      have h := C_ex_1_2
      rw [s11, s194, s10] at h
      revert h
      generalize x (2) 6 = u_2_6
      revert u_2_6
      decide
    have s197 : x (3) 5 = true := by
      have h := C_cov_5_3
      rw [s13, c47, s196, s46, s10] at h
      revert h
      generalize x (3) 5 = u_3_5
      revert u_3_5
      decide
    have s198 : x (2) 2 = false := by
      have h := C_tight_2
      rw [s11, c47, s193, s196, s12] at h
      revert h
      generalize x (2) 2 = u_2_2
      generalize x (2) 3 = u_2_3
      generalize x (2) 4 = u_2_4
      revert u_2_2 u_2_3 u_2_4
      decide
    have s199 : x (3) 1 = true := by
      have h := C_tight_3
      rw [s13, s195, s45, s197, s192, s14] at h
      revert h
      generalize x (3) 1 = u_3_1
      generalize x (3) 3 = u_3_3
      revert u_3_1 u_3_3
      decide
    have s200 : x (4) 6 = false := by
      have h := C_ex_1_4
      rw [s15, s199, s14] at h
      revert h
      generalize x (4) 6 = u_4_6
      revert u_4_6
      decide
    have s201 : x (4) 4 = false := by
      have h := C_ex_2_4
      rw [s15, s199, s197, s198, s196, s10] at h
      revert h
      generalize x (4) 4 = u_4_4
      generalize x (1) 3 = u_1_3
      revert u_4_4 u_1_3
      decide
    have s202 : x (1) 3 = false := by
      have h := C_ex_2_4
      rw [s15, s201, s199, s197, s198, s196, s10] at h
      revert h
      generalize x (1) 3 = u_1_3
      revert u_1_3
      decide
    have s203 : x (4) 3 = true := by
      have h := C_cov_3_4
      rw [s15, s199, s45, s198, s193, s202, s44, h_0_4, s3] at h
      revert h
      generalize x (4) 3 = u_4_3
      revert u_4_3
      decide
    have s204 : x (4) 5 = true := by
      have h := C_cov_5_4
      rw [s15, s199, s192, s198, s12] at h
      revert h
      generalize x (4) 5 = u_4_5
      revert u_4_5
      decide
    have s205 : x (5) 5 = true := by
      have h := C_cov_5_5
      rw [s17, s200, s195, s14] at h
      revert h
      generalize x (5) 5 = u_5_5
      generalize x (4) 1 = u_4_1
      revert u_5_5 u_4_1
      decide
    have s206 : x (4) 1 = true := by
      have h := C_tight_4
      rw [s15, s203, s201, s204, s200, s16] at h
      revert h
      generalize x (4) 1 = u_4_1
      generalize x (4) 2 = u_4_2
      revert u_4_1 u_4_2
      decide
    have s207 : x (4) 2 = false := by
      have h := C_tight_4
      rw [s15, s206, s203, s201, s204, s200, s16] at h
      revert h
      generalize x (4) 2 = u_4_2
      revert u_4_2
      decide
    have s208 : x (5) 1 = true := by
      have h := C_tight_5
      rw [s17, s205, s18] at h
      revert h
      generalize x (5) 1 = u_5_1
      generalize x (5) 2 = u_5_2
      generalize x (5) 3 = u_5_3
      generalize x (5) 4 = u_5_4
      generalize x (5) 6 = u_5_6
      revert u_5_1 u_5_2 u_5_3 u_5_4 u_5_6
      decide
    have s209 : x (5) 6 = false := by
      have h := C_ex_1_5
      rw [s17, s206, s16] at h
      revert h
      generalize x (5) 6 = u_5_6
      revert u_5_6
      decide
    have s210 : x (6) 6 = false := by
      have h := C_ex_1_6
      rw [s19, s208, s18] at h
      revert h
      generalize x (6) 6 = u_6_6
      revert u_6_6
      decide
    have s211 : x (5) 4 = false := by
      have h := C_ex_2_5
      rw [s17, s206, s204, s195, s192, s12] at h
      revert h
      generalize x (5) 4 = u_5_4
      generalize x (2) 3 = u_2_3
      revert u_5_4 u_2_3
      decide
    have s212 : x (2) 3 = false := by
      have h := C_ex_2_5
      rw [s17, s211, s206, s204, s195, s192, s12] at h
      revert h
      generalize x (2) 3 = u_2_3
      revert u_2_3
      decide
    have s213 : x (6) 4 = false := by
      have h := C_ex_2_6
      rw [s19, s208, s205, s207, s200, s14] at h
      revert h
      generalize x (6) 4 = u_6_4
      generalize x (3) 3 = u_3_3
      revert u_6_4 u_3_3
      decide
    have s214 : x (3) 3 = false := by
      have h := C_ex_2_6
      rw [s19, s213, s208, s205, s207, s200, s14] at h
      revert h
      generalize x (3) 3 = u_3_3
      revert u_3_3
      decide
    have s215 : x (7) 4 = false := by
      have h := C_ex_2_7
      rw [s21, s209, s203, s16] at h
      revert h
      generalize x (7) 4 = u_7_4
      generalize x (6) 1 = u_6_1
      generalize x (6) 5 = u_6_5
      generalize x (5) 2 = u_5_2
      revert u_7_4 u_6_1 u_6_5 u_5_2
      decide
    have s216 : x (-1) 5 = true := by
      have h := C_cov_2_4
      rw [s15, s207, s199, s214, s198, s202, h_0_4, h_0_6, s7] at h
      revert h
      generalize x (2) 4 = u_2_4
      generalize x (1) 5 = u_1_5
      generalize x (-1) 5 = u_m1_5
      revert u_2_4 u_1_5 u_m1_5
      decide
    have s217 : x (6) 5 = true := by
      have h := C_cov_5_6
      rw [s19, s208, s209, s207, s16] at h
      revert h
      generalize x (6) 5 = u_6_5
      revert u_6_5
      decide
    have s218 : x (5) 2 = false := by
      have h := C_tight_5
      rw [s17, s208, s211, s205, s209, s18] at h
      revert h
      generalize x (5) 2 = u_5_2
      generalize x (5) 3 = u_5_3
      revert u_5_2 u_5_3
      decide
    have s219 : x (6) 1 = true := by
      have h := C_tight_6
      rw [s19, s213, s217, s210, s20] at h
      revert h
      generalize x (6) 1 = u_6_1
      generalize x (6) 2 = u_6_2
      generalize x (6) 3 = u_6_3
      revert u_6_1 u_6_2 u_6_3
      decide
    have s220 : x (6) 2 = false := by
      have h := C_tight_6
      rw [s19, s219, s213, s217, s210, s20] at h
      revert h
      generalize x (6) 2 = u_6_2
      generalize x (6) 3 = u_6_3
      revert u_6_2 u_6_3
      decide
    have s221 : x (7) 6 = false := by
      have h := C_ex_1_7
      rw [s21, s219, s20] at h
      revert h
      generalize x (7) 6 = u_7_6
      revert u_7_6
      decide
    have h := C_ex_2_7
    rw [s21, s215, s219, s217, s218, s209, s203, s16] at h
    revert h
    decide
