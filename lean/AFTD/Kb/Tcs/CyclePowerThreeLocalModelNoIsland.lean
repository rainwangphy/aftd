import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight

/-!
# cycle_power_three_local_model_no_island

Topic: combinatorics   Node: 3309c9fa6c58

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Finite base of cycle_power_dyadic_optimal_count_no_middle_island_of_dyadic_neighbourhood (exponent 3, D = 8).

A local exponent-3 class model cannot contain the island {0, 3, 4, 7}. Let y : ℤ → ℕ → Bool, where y q b says the class rooted at q contains offset b (offsets 0..7). Suppose the classes y q with -7 ≤ q ≤ 7 are tight at exponent 3; for -1 ≤ v ≤ 5 each rank i < 3 (pairs at distance 8 - 2^i) is covered exactly once at v; for v ≤ 5 and 1 ≤ v + d each distance d with 1 ≤ d < 8 is covered at v by a class containing both ends; and for 1 ≤ v ≤ 5 exactly 4 classes contain v. Then the class rooted at 0 is not exactly {0, 3, 4, 7}.
-/

def cp3T (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Bool :=
  2*(b0 && b7).toNat + (b0 && b6).toNat + (b1 && b7).toNat + (b0 && b4).toNat + (b1 && b5).toNat +
    (b2 && b6).toNat + (b3 && b7).toNat ==
  b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat + b6.toNat + b7.toNat

theorem cp3lm_tight_of (b : ℕ → Bool) (h : cycle_power_dyadic_class_weight 3 b =
    (Finset.range 8).sum (fun a => (b a).toNat)) :
    cp3T (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) = true := by
  unfold cycle_power_dyadic_class_weight at h
  norm_num [Finset.sum_range_succ] at h
  revert h
  generalize b 0 = c0; generalize b 1 = c1; generalize b 2 = c2; generalize b 3 = c3
  generalize b 4 = c4; generalize b 5 = c5; generalize b 6 = c6; generalize b 7 = c7
  revert c0 c1 c2 c3 c4 c5 c6 c7
  decide

theorem cycle_power_three_local_model_no_island (y : ℤ → ℕ → Bool)
    (htight : ∀ q : ℤ, -7 ≤ q → q ≤ 7 → cycle_power_dyadic_class_weight 3 (y q) =
      (Finset.range 8).sum (fun a => (y q a).toNat))
    (hexact : ∀ i < 3, ∀ v : ℤ, -1 ≤ v → v ≤ 5 → (Finset.range (2^i)).sum (fun a =>
      (y (v-(a : ℤ)) a && y (v-(a : ℤ)) (a+8-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 8 → ∀ v : ℤ, 1 ≤ v + d → v ≤ 5 →
      ∃ a : ℕ, a < 8-d ∧ y (v-(a : ℤ)) a = true ∧ y (v-(a : ℤ)) (a+d) = true)
    (hcount : ∀ v : ℤ, 1 ≤ v → v ≤ 5 →
      (Finset.range 8).sum (fun a => (y (v-(a : ℤ)) a).toNat) = 4) :
    ¬ ∀ b < 8, y 0 b = (decide (b = 0) || decide (b = 3) || decide (b = 4) || decide (b = 7)) := by
  intro hI
  have I0 : y (0) 0 = true := by have h := hI 0 (by norm_num); simpa using h
  have I1 : y (0) 1 = false := by have h := hI 1 (by norm_num); simpa using h
  have I2 : y (0) 2 = false := by have h := hI 2 (by norm_num); simpa using h
  have I3 : y (0) 3 = true := by have h := hI 3 (by norm_num); simpa using h
  have I4 : y (0) 4 = true := by have h := hI 4 (by norm_num); simpa using h
  have I5 : y (0) 5 = false := by have h := hI 5 (by norm_num); simpa using h
  have I6 : y (0) 6 = false := by have h := hI 6 (by norm_num); simpa using h
  have I7 : y (0) 7 = true := by have h := hI 7 (by norm_num); simpa using h
  have C_cnt_2 : (y (2) 0).toNat + (y (1) 1).toNat + (y (0) 2).toNat + (y (-1) 3).toNat + (y (-2) 4).toNat + (y (-3) 5).toNat + (y (-4) 6).toNat + (y (-5) 7).toNat = 4 := by have h := hcount (2) (by norm_num) (by norm_num); simpa [Finset.sum_range_succ] using h
  have C_cnt_3 : (y (3) 0).toNat + (y (2) 1).toNat + (y (1) 2).toNat + (y (0) 3).toNat + (y (-1) 4).toNat + (y (-2) 5).toNat + (y (-3) 6).toNat + (y (-4) 7).toNat = 4 := by have h := hcount (3) (by norm_num) (by norm_num); simpa [Finset.sum_range_succ] using h
  have C_cnt_4 : (y (4) 0).toNat + (y (3) 1).toNat + (y (2) 2).toNat + (y (1) 3).toNat + (y (0) 4).toNat + (y (-1) 5).toNat + (y (-2) 6).toNat + (y (-3) 7).toNat = 4 := by have h := hcount (4) (by norm_num) (by norm_num); simpa [Finset.sum_range_succ] using h
  have C_cnt_5 : (y (5) 0).toNat + (y (4) 1).toNat + (y (3) 2).toNat + (y (2) 3).toNat + (y (1) 4).toNat + (y (0) 5).toNat + (y (-1) 6).toNat + (y (-2) 7).toNat = 4 := by have h := hcount (5) (by norm_num) (by norm_num); simpa [Finset.sum_range_succ] using h
  have C_cov_2_0 : ((y (0) 0 && y (0) 2) || (y (-1) 1 && y (-1) 3) || (y (-2) 2 && y (-2) 4) || (y (-3) 3 && y (-3) 5) || (y (-4) 4 && y (-4) 6) || (y (-5) 5 && y (-5) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 2 (by norm_num) (by norm_num) (0) (by norm_num) (by norm_num)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_2_2 : ((y (2) 0 && y (2) 2) || (y (1) 1 && y (1) 3) || (y (0) 2 && y (0) 4) || (y (-1) 3 && y (-1) 5) || (y (-2) 4 && y (-2) 6) || (y (-3) 5 && y (-3) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 2 (by norm_num) (by norm_num) (2) (by norm_num) (by norm_num)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_2_3 : ((y (3) 0 && y (3) 2) || (y (2) 1 && y (2) 3) || (y (1) 2 && y (1) 4) || (y (0) 3 && y (0) 5) || (y (-1) 4 && y (-1) 6) || (y (-2) 5 && y (-2) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 2 (by norm_num) (by norm_num) (3) (by norm_num) (by norm_num)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_2_4 : ((y (4) 0 && y (4) 2) || (y (3) 1 && y (3) 3) || (y (2) 2 && y (2) 4) || (y (1) 3 && y (1) 5) || (y (0) 4 && y (0) 6) || (y (-1) 5 && y (-1) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 2 (by norm_num) (by norm_num) (4) (by norm_num) (by norm_num)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_2_5 : ((y (5) 0 && y (5) 2) || (y (4) 1 && y (4) 3) || (y (3) 2 && y (3) 4) || (y (2) 3 && y (2) 5) || (y (1) 4 && y (1) 6) || (y (0) 5 && y (0) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 2 (by norm_num) (by norm_num) (5) (by norm_num) (by norm_num)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_3_1 : ((y (1) 0 && y (1) 3) || (y (0) 1 && y (0) 4) || (y (-1) 2 && y (-1) 5) || (y (-2) 3 && y (-2) 6) || (y (-3) 4 && y (-3) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 3 (by norm_num) (by norm_num) (1) (by norm_num) (by norm_num)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_3_2 : ((y (2) 0 && y (2) 3) || (y (1) 1 && y (1) 4) || (y (0) 2 && y (0) 5) || (y (-1) 3 && y (-1) 6) || (y (-2) 4 && y (-2) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 3 (by norm_num) (by norm_num) (2) (by norm_num) (by norm_num)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_3_3 : ((y (3) 0 && y (3) 3) || (y (2) 1 && y (2) 4) || (y (1) 2 && y (1) 5) || (y (0) 3 && y (0) 6) || (y (-1) 4 && y (-1) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 3 (by norm_num) (by norm_num) (3) (by norm_num) (by norm_num)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_m1 : ((y (-1) 0 && y (-1) 5) || (y (-2) 1 && y (-2) 6) || (y (-3) 2 && y (-3) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (-1) (by norm_num) (by norm_num)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_0 : ((y (0) 0 && y (0) 5) || (y (-1) 1 && y (-1) 6) || (y (-2) 2 && y (-2) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (0) (by norm_num) (by norm_num)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_2 : ((y (2) 0 && y (2) 5) || (y (1) 1 && y (1) 6) || (y (0) 2 && y (0) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (2) (by norm_num) (by norm_num)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_5_3 : ((y (3) 0 && y (3) 5) || (y (2) 1 && y (2) 6) || (y (1) 2 && y (1) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 5 (by norm_num) (by norm_num) (3) (by norm_num) (by norm_num)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_6_m2 : ((y (-2) 0 && y (-2) 6) || (y (-3) 1 && y (-3) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 6 (by norm_num) (by norm_num) (-2) (by norm_num) (by norm_num)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_7_m2 : ((y (-2) 0 && y (-2) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 7 (by norm_num) (by norm_num) (-2) (by norm_num) (by norm_num)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_7_m3 : ((y (-3) 0 && y (-3) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 7 (by norm_num) (by norm_num) (-3) (by norm_num) (by norm_num)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_7_m4 : ((y (-4) 0 && y (-4) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 7 (by norm_num) (by norm_num) (-4) (by norm_num) (by norm_num)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_7_m5 : ((y (-5) 0 && y (-5) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 7 (by norm_num) (by norm_num) (-5) (by norm_num) (by norm_num)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_cov_7_m6 : ((y (-6) 0 && y (-6) 7)) = true := by
    obtain ⟨a, ha, h1, h2⟩ := hcover 7 (by norm_num) (by norm_num) (-6) (by norm_num) (by norm_num)
    interval_cases a <;> (norm_num at h1 h2; simp [h1, h2])
  have C_ex_0_m1 : (y (-1) 0 && y (-1) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (-1) (by norm_num) (by norm_num); simpa [Finset.sum_range_succ] using h
  have C_ex_0_1 : (y (1) 0 && y (1) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (1) (by norm_num) (by norm_num); simpa [Finset.sum_range_succ] using h
  have C_ex_0_2 : (y (2) 0 && y (2) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (2) (by norm_num) (by norm_num); simpa [Finset.sum_range_succ] using h
  have C_ex_0_3 : (y (3) 0 && y (3) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (3) (by norm_num) (by norm_num); simpa [Finset.sum_range_succ] using h
  have C_ex_0_4 : (y (4) 0 && y (4) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (4) (by norm_num) (by norm_num); simpa [Finset.sum_range_succ] using h
  have C_ex_0_5 : (y (5) 0 && y (5) 7).toNat = 1 := by have h := hexact 0 (by norm_num) (5) (by norm_num) (by norm_num); simpa [Finset.sum_range_succ] using h
  have C_ex_1_m1 : (y (-1) 0 && y (-1) 6).toNat + (y (-2) 1 && y (-2) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (-1) (by norm_num) (by norm_num); simpa [Finset.sum_range_succ] using h
  have C_ex_1_0 : (y (0) 0 && y (0) 6).toNat + (y (-1) 1 && y (-1) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (0) (by norm_num) (by norm_num); simpa [Finset.sum_range_succ] using h
  have C_ex_1_1 : (y (1) 0 && y (1) 6).toNat + (y (0) 1 && y (0) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (1) (by norm_num) (by norm_num); simpa [Finset.sum_range_succ] using h
  have C_ex_1_2 : (y (2) 0 && y (2) 6).toNat + (y (1) 1 && y (1) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (2) (by norm_num) (by norm_num); simpa [Finset.sum_range_succ] using h
  have C_ex_1_3 : (y (3) 0 && y (3) 6).toNat + (y (2) 1 && y (2) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (3) (by norm_num) (by norm_num); simpa [Finset.sum_range_succ] using h
  have C_ex_1_4 : (y (4) 0 && y (4) 6).toNat + (y (3) 1 && y (3) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (4) (by norm_num) (by norm_num); simpa [Finset.sum_range_succ] using h
  have C_ex_1_5 : (y (5) 0 && y (5) 6).toNat + (y (4) 1 && y (4) 7).toNat = 1 := by have h := hexact 1 (by norm_num) (5) (by norm_num) (by norm_num); simpa [Finset.sum_range_succ] using h
  have C_ex_2_m1 : (y (-1) 0 && y (-1) 4).toNat + (y (-2) 1 && y (-2) 5).toNat + (y (-3) 2 && y (-3) 6).toNat + (y (-4) 3 && y (-4) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (-1) (by norm_num) (by norm_num); simpa [Finset.sum_range_succ] using h
  have C_ex_2_0 : (y (0) 0 && y (0) 4).toNat + (y (-1) 1 && y (-1) 5).toNat + (y (-2) 2 && y (-2) 6).toNat + (y (-3) 3 && y (-3) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (0) (by norm_num) (by norm_num); simpa [Finset.sum_range_succ] using h
  have C_ex_2_3 : (y (3) 0 && y (3) 4).toNat + (y (2) 1 && y (2) 5).toNat + (y (1) 2 && y (1) 6).toNat + (y (0) 3 && y (0) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (3) (by norm_num) (by norm_num); simpa [Finset.sum_range_succ] using h
  have C_ex_2_4 : (y (4) 0 && y (4) 4).toNat + (y (3) 1 && y (3) 5).toNat + (y (2) 2 && y (2) 6).toNat + (y (1) 3 && y (1) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (4) (by norm_num) (by norm_num); simpa [Finset.sum_range_succ] using h
  have C_ex_2_5 : (y (5) 0 && y (5) 4).toNat + (y (4) 1 && y (4) 5).toNat + (y (3) 2 && y (3) 6).toNat + (y (2) 3 && y (2) 7).toNat = 1 := by have h := hexact 2 (by norm_num) (5) (by norm_num) (by norm_num); simpa [Finset.sum_range_succ] using h
  have C_tight_m2 : cp3T (y (-2) 0) (y (-2) 1) (y (-2) 2) (y (-2) 3) (y (-2) 4) (y (-2) 5) (y (-2) 6) (y (-2) 7) = true := cp3lm_tight_of (y (-2)) (htight (-2) (by norm_num) (by norm_num))
  have C_tight_m3 : cp3T (y (-3) 0) (y (-3) 1) (y (-3) 2) (y (-3) 3) (y (-3) 4) (y (-3) 5) (y (-3) 6) (y (-3) 7) = true := cp3lm_tight_of (y (-3)) (htight (-3) (by norm_num) (by norm_num))
  have C_tight_m4 : cp3T (y (-4) 0) (y (-4) 1) (y (-4) 2) (y (-4) 3) (y (-4) 4) (y (-4) 5) (y (-4) 6) (y (-4) 7) = true := cp3lm_tight_of (y (-4)) (htight (-4) (by norm_num) (by norm_num))
  have C_tight_2 : cp3T (y (2) 0) (y (2) 1) (y (2) 2) (y (2) 3) (y (2) 4) (y (2) 5) (y (2) 6) (y (2) 7) = true := cp3lm_tight_of (y (2)) (htight (2) (by norm_num) (by norm_num))
  have C_tight_3 : cp3T (y (3) 0) (y (3) 1) (y (3) 2) (y (3) 3) (y (3) 4) (y (3) 5) (y (3) 6) (y (3) 7) = true := cp3lm_tight_of (y (3)) (htight (3) (by norm_num) (by norm_num))
  have C_tight_4 : cp3T (y (4) 0) (y (4) 1) (y (4) 2) (y (4) 3) (y (4) 4) (y (4) 5) (y (4) 6) (y (4) 7) = true := cp3lm_tight_of (y (4)) (htight (4) (by norm_num) (by norm_num))
  have s1 : y (-1) 0 = true := by
    have h := C_ex_0_m1
    revert h
    generalize y (-1) 0 = u_m1_0
    generalize y (-1) 7 = u_m1_7
    revert u_m1_0 u_m1_7
    decide
  have s2 : y (-1) 7 = true := by
    have h := C_ex_0_m1
    rw [s1] at h
    revert h
    generalize y (-1) 7 = u_m1_7
    revert u_m1_7
    decide
  have s3 : y (1) 0 = true := by
    have h := C_ex_0_1
    revert h
    generalize y (1) 0 = u_1_0
    generalize y (1) 7 = u_1_7
    revert u_1_0 u_1_7
    decide
  have s4 : y (1) 7 = true := by
    have h := C_ex_0_1
    rw [s3] at h
    revert h
    generalize y (1) 7 = u_1_7
    revert u_1_7
    decide
  have s5 : y (2) 0 = true := by
    have h := C_ex_0_2
    revert h
    generalize y (2) 0 = u_2_0
    generalize y (2) 7 = u_2_7
    revert u_2_0 u_2_7
    decide
  have s6 : y (2) 7 = true := by
    have h := C_ex_0_2
    rw [s5] at h
    revert h
    generalize y (2) 7 = u_2_7
    revert u_2_7
    decide
  have s7 : y (3) 0 = true := by
    have h := C_ex_0_3
    revert h
    generalize y (3) 0 = u_3_0
    generalize y (3) 7 = u_3_7
    revert u_3_0 u_3_7
    decide
  have s8 : y (3) 7 = true := by
    have h := C_ex_0_3
    rw [s7] at h
    revert h
    generalize y (3) 7 = u_3_7
    revert u_3_7
    decide
  have s9 : y (4) 0 = true := by
    have h := C_ex_0_4
    revert h
    generalize y (4) 0 = u_4_0
    generalize y (4) 7 = u_4_7
    revert u_4_0 u_4_7
    decide
  have s10 : y (4) 7 = true := by
    have h := C_ex_0_4
    rw [s9] at h
    revert h
    generalize y (4) 7 = u_4_7
    revert u_4_7
    decide
  have s11 : y (5) 0 = true := by
    have h := C_ex_0_5
    revert h
    generalize y (5) 0 = u_5_0
    generalize y (5) 7 = u_5_7
    revert u_5_0 u_5_7
    decide
  have s12 : y (5) 7 = true := by
    have h := C_ex_0_5
    rw [s11] at h
    revert h
    generalize y (5) 7 = u_5_7
    revert u_5_7
    decide
  have s13 : y (-1) 1 = true := by
    have h := C_ex_1_0
    rw [I0, I6, s2] at h
    revert h
    generalize y (-1) 1 = u_m1_1
    revert u_m1_1
    decide
  have s14 : y (1) 6 = true := by
    have h := C_ex_1_1
    rw [s3, I1, I7] at h
    revert h
    generalize y (1) 6 = u_1_6
    revert u_1_6
    decide
  have s15 : y (-1) 5 = false := by
    have h := C_ex_2_0
    rw [I0, I4, s13] at h
    revert h
    generalize y (-1) 5 = u_m1_5
    generalize y (-2) 2 = u_m2_2
    generalize y (-2) 6 = u_m2_6
    generalize y (-3) 3 = u_m3_3
    generalize y (-3) 7 = u_m3_7
    revert u_m1_5 u_m2_2 u_m2_6 u_m3_3 u_m3_7
    decide
  have s16 : y (3) 4 = false := by
    have h := C_ex_2_3
    rw [s7, s14, I3, I7] at h
    revert h
    generalize y (3) 4 = u_3_4
    generalize y (2) 1 = u_2_1
    generalize y (2) 5 = u_2_5
    generalize y (1) 2 = u_1_2
    revert u_3_4 u_2_1 u_2_5 u_1_2
    decide
  have s17 : y (1) 2 = false := by
    have h := C_ex_2_3
    rw [s7, s16, s14, I3, I7] at h
    revert h
    generalize y (2) 1 = u_2_1
    generalize y (2) 5 = u_2_5
    generalize y (1) 2 = u_1_2
    revert u_2_1 u_2_5 u_1_2
    decide
  have s18 : y (-6) 0 = true := by
    have h := C_cov_7_m6
    revert h
    generalize y (-6) 0 = u_m6_0
    generalize y (-6) 7 = u_m6_7
    revert u_m6_0 u_m6_7
    decide
  have s19 : y (-6) 7 = true := by
    have h := C_cov_7_m6
    rw [s18] at h
    revert h
    generalize y (-6) 7 = u_m6_7
    revert u_m6_7
    decide
  have s20 : y (-5) 0 = true := by
    have h := C_cov_7_m5
    revert h
    generalize y (-5) 0 = u_m5_0
    generalize y (-5) 7 = u_m5_7
    revert u_m5_0 u_m5_7
    decide
  have s21 : y (-5) 7 = true := by
    have h := C_cov_7_m5
    rw [s20] at h
    revert h
    generalize y (-5) 7 = u_m5_7
    revert u_m5_7
    decide
  have s22 : y (-4) 0 = true := by
    have h := C_cov_7_m4
    revert h
    generalize y (-4) 0 = u_m4_0
    generalize y (-4) 7 = u_m4_7
    revert u_m4_0 u_m4_7
    decide
  have s23 : y (-4) 7 = true := by
    have h := C_cov_7_m4
    rw [s22] at h
    revert h
    generalize y (-4) 7 = u_m4_7
    revert u_m4_7
    decide
  have s24 : y (-3) 0 = true := by
    have h := C_cov_7_m3
    revert h
    generalize y (-3) 0 = u_m3_0
    generalize y (-3) 7 = u_m3_7
    revert u_m3_0 u_m3_7
    decide
  have s25 : y (-3) 7 = true := by
    have h := C_cov_7_m3
    rw [s24] at h
    revert h
    generalize y (-3) 7 = u_m3_7
    revert u_m3_7
    decide
  have s26 : y (-2) 0 = true := by
    have h := C_cov_7_m2
    revert h
    generalize y (-2) 0 = u_m2_0
    generalize y (-2) 7 = u_m2_7
    revert u_m2_0 u_m2_7
    decide
  have s27 : y (-2) 7 = true := by
    have h := C_cov_7_m2
    rw [s26] at h
    revert h
    generalize y (-2) 7 = u_m2_7
    revert u_m2_7
    decide
  have s28 : y (-3) 3 = false := by
    have h := C_ex_2_0
    rw [I0, I4, s13, s15, s25] at h
    revert h
    generalize y (-2) 2 = u_m2_2
    generalize y (-2) 6 = u_m2_6
    generalize y (-3) 3 = u_m3_3
    revert u_m2_2 u_m2_6 u_m3_3
    decide
  cases hs : y (-3) 2
  · have s29 : y (-2) 1 = true := by
      have h := C_cov_5_m1
      rw [s1, s15, hs, s25] at h
      revert h
      generalize y (-2) 1 = u_m2_1
      generalize y (-2) 6 = u_m2_6
      revert u_m2_1 u_m2_6
      decide
    have s30 : y (-2) 6 = true := by
      have h := C_cov_5_m1
      rw [s1, s15, s29, hs, s25] at h
      revert h
      generalize y (-2) 6 = u_m2_6
      revert u_m2_6
      decide
    have s31 : y (3) 1 = false := by
      have h := C_cnt_4
      rw [s9, I4, s15, s30, s25] at h
      revert h
      generalize y (3) 1 = u_3_1
      generalize y (2) 2 = u_2_2
      generalize y (1) 3 = u_1_3
      revert u_3_1 u_2_2 u_1_3
      decide
    have s32 : y (2) 2 = false := by
      have h := C_cnt_4
      rw [s9, s31, I4, s15, s30, s25] at h
      revert h
      generalize y (2) 2 = u_2_2
      generalize y (1) 3 = u_1_3
      revert u_2_2 u_1_3
      decide
    have s33 : y (1) 3 = false := by
      have h := C_cnt_4
      rw [s9, s31, s32, I4, s15, s30, s25] at h
      revert h
      generalize y (1) 3 = u_1_3
      revert u_1_3
      decide
    have s34 : y (3) 5 = false := by
      have h := C_tight_3
      rw [s7, s31, s16, s8] at h
      revert h
      generalize y (3) 2 = u_3_2
      generalize y (3) 3 = u_3_3
      generalize y (3) 5 = u_3_5
      generalize y (3) 6 = u_3_6
      revert u_3_2 u_3_3 u_3_5 u_3_6
      decide
    have s35 : y (-1) 6 = false := by
      have h := C_ex_1_m1
      rw [s1, s29, s27] at h
      revert h
      generalize y (-1) 6 = u_m1_6
      revert u_m1_6
      decide
    have s36 : y (4) 6 = true := by
      have h := C_ex_1_4
      rw [s9, s31, s8] at h
      revert h
      generalize y (4) 6 = u_4_6
      revert u_4_6
      decide
    have s37 : y (-2) 2 = false := by
      have h := C_ex_2_0
      rw [I0, I4, s13, s15, s30, s28, s25] at h
      revert h
      generalize y (-2) 2 = u_m2_2
      revert u_m2_2
      decide
    have s38 : y (4) 4 = true := by
      have h := C_ex_2_4
      rw [s9, s31, s34, s32, s33, s4] at h
      revert h
      generalize y (4) 4 = u_4_4
      generalize y (2) 6 = u_2_6
      revert u_4_4 u_2_6
      decide
    have s39 : y (4) 2 = true := by
      have h := C_cov_2_4
      rw [s9, s31, s32, s33, I4, I6, s15, s2] at h
      revert h
      generalize y (4) 2 = u_4_2
      generalize y (3) 3 = u_3_3
      generalize y (2) 4 = u_2_4
      generalize y (1) 5 = u_1_5
      revert u_4_2 u_3_3 u_2_4 u_1_5
      decide
    have h := C_cov_5_0
    rw [I0, I5, s13, s35, s37, s27] at h
    revert h
    decide
  · have s41 : y (-3) 6 = true := by
      have h := C_tight_m3
      rw [s24, hs, s28, s25] at h
      revert h
      generalize y (-3) 1 = u_m3_1
      generalize y (-3) 4 = u_m3_4
      generalize y (-3) 5 = u_m3_5
      generalize y (-3) 6 = u_m3_6
      revert u_m3_1 u_m3_4 u_m3_5 u_m3_6
      decide
    have s42 : y (-1) 4 = false := by
      have h := C_ex_2_m1
      rw [s1, hs, s41, s23] at h
      revert h
      generalize y (-1) 4 = u_m1_4
      generalize y (-2) 1 = u_m2_1
      generalize y (-2) 5 = u_m2_5
      generalize y (-4) 3 = u_m4_3
      revert u_m1_4 u_m2_1 u_m2_5 u_m4_3
      decide
    have s43 : y (-4) 3 = false := by
      have h := C_ex_2_m1
      rw [s1, s42, hs, s41, s23] at h
      revert h
      generalize y (-2) 1 = u_m2_1
      generalize y (-2) 5 = u_m2_5
      generalize y (-4) 3 = u_m4_3
      revert u_m2_1 u_m2_5 u_m4_3
      decide
    have s44 : y (2) 1 = false := by
      have h := C_cnt_3
      rw [s7, s17, I3, s42, s41, s23] at h
      revert h
      generalize y (2) 1 = u_2_1
      generalize y (-2) 5 = u_m2_5
      revert u_2_1 u_m2_5
      decide
    have s45 : y (-2) 5 = false := by
      have h := C_cnt_3
      rw [s7, s44, s17, I3, s42, s41, s23] at h
      revert h
      generalize y (-2) 5 = u_m2_5
      revert u_m2_5
      decide
    have s46 : y (2) 5 = false := by
      have h := C_tight_2
      rw [s5, s44, s6] at h
      revert h
      generalize y (2) 2 = u_2_2
      generalize y (2) 3 = u_2_3
      generalize y (2) 4 = u_2_4
      generalize y (2) 5 = u_2_5
      generalize y (2) 6 = u_2_6
      revert u_2_2 u_2_3 u_2_4 u_2_5 u_2_6
      decide
    have s47 : y (3) 6 = true := by
      have h := C_ex_1_3
      rw [s7, s44, s6] at h
      revert h
      generalize y (3) 6 = u_3_6
      revert u_3_6
      decide
    have s48 : y (3) 2 = true := by
      have h := C_cov_2_3
      rw [s7, s44, s17, I3, I5, s42, s45, s27] at h
      revert h
      generalize y (3) 2 = u_3_2
      generalize y (2) 3 = u_2_3
      generalize y (1) 4 = u_1_4
      generalize y (-1) 6 = u_m1_6
      revert u_3_2 u_2_3 u_1_4 u_m1_6
      decide
    have s49 : y (3) 3 = true := by
      have h := C_cov_3_3
      rw [s7, s44, s17, I3, I6, s42, s2] at h
      revert h
      generalize y (3) 3 = u_3_3
      generalize y (2) 4 = u_2_4
      generalize y (1) 5 = u_1_5
      revert u_3_3 u_2_4 u_1_5
      decide
    have s50 : y (1) 1 = true := by
      have h := C_cov_5_2
      rw [s5, s46, s14, I2, I7] at h
      revert h
      generalize y (1) 1 = u_1_1
      revert u_1_1
      decide
    have s51 : y (3) 5 = true := by
      have h := C_cov_5_3
      rw [s7, s44, s17, s4] at h
      revert h
      generalize y (3) 5 = u_3_5
      generalize y (2) 6 = u_2_6
      revert u_3_5 u_2_6
      decide
    have s52 : y (3) 1 = true := by
      have h := C_tight_3
      rw [s7, s48, s49, s16, s51, s47, s8] at h
      revert h
      generalize y (3) 1 = u_3_1
      revert u_3_1
      decide
    have s53 : y (2) 6 = false := by
      have h := C_ex_1_2
      rw [s5, s50, s4] at h
      revert h
      generalize y (2) 6 = u_2_6
      revert u_2_6
      decide
    have s54 : y (4) 6 = false := by
      have h := C_ex_1_4
      rw [s9, s52, s8] at h
      revert h
      generalize y (4) 6 = u_4_6
      revert u_4_6
      decide
    have s55 : y (4) 4 = false := by
      have h := C_ex_2_4
      rw [s9, s52, s51, s53, s4] at h
      revert h
      generalize y (4) 4 = u_4_4
      generalize y (2) 2 = u_2_2
      generalize y (1) 3 = u_1_3
      revert u_4_4 u_2_2 u_1_3
      decide
    have s56 : y (1) 3 = false := by
      have h := C_ex_2_4
      rw [s9, s55, s52, s51, s53, s4] at h
      revert h
      generalize y (2) 2 = u_2_2
      generalize y (1) 3 = u_1_3
      revert u_2_2 u_1_3
      decide
    have s57 : y (5) 4 = false := by
      have h := C_ex_2_5
      rw [s11, s48, s47, s6] at h
      revert h
      generalize y (5) 4 = u_5_4
      generalize y (4) 1 = u_4_1
      generalize y (4) 5 = u_4_5
      generalize y (2) 3 = u_2_3
      revert u_5_4 u_4_1 u_4_5 u_2_3
      decide
    have s58 : y (2) 3 = false := by
      have h := C_ex_2_5
      rw [s11, s57, s48, s47, s6] at h
      revert h
      generalize y (4) 1 = u_4_1
      generalize y (4) 5 = u_4_5
      generalize y (2) 3 = u_2_3
      revert u_4_1 u_4_5 u_2_3
      decide
    have s59 : y (2) 2 = false := by
      have h := C_cnt_4
      rw [s9, s52, s56, I4, s15, s25] at h
      revert h
      generalize y (2) 2 = u_2_2
      generalize y (-2) 6 = u_m2_6
      revert u_2_2 u_m2_6
      decide
    have s60 : y (-2) 6 = false := by
      have h := C_cnt_4
      rw [s9, s52, s59, s56, I4, s15, s25] at h
      revert h
      generalize y (-2) 6 = u_m2_6
      revert u_m2_6
      decide
    have s61 : y (-2) 2 = false := by
      have h := C_tight_m2
      rw [s26, s45, s60, s27] at h
      revert h
      generalize y (-2) 1 = u_m2_1
      generalize y (-2) 2 = u_m2_2
      generalize y (-2) 3 = u_m2_3
      generalize y (-2) 4 = u_m2_4
      revert u_m2_1 u_m2_2 u_m2_3 u_m2_4
      decide
    have s62 : y (4) 2 = false := by
      have h := C_tight_4
      rw [s9, s55, s54, s10] at h
      revert h
      generalize y (4) 1 = u_4_1
      generalize y (4) 2 = u_4_2
      generalize y (4) 3 = u_4_3
      generalize y (4) 5 = u_4_5
      revert u_4_1 u_4_2 u_4_3 u_4_5
      decide
    have s63 : y (-3) 5 = true := by
      have h := C_cov_2_2
      rw [s5, s59, s50, s56, I2, I4, s15, s60, s25] at h
      revert h
      generalize y (-1) 3 = u_m1_3
      generalize y (-2) 4 = u_m2_4
      generalize y (-3) 5 = u_m3_5
      revert u_m1_3 u_m2_4 u_m3_5
      decide
    have s64 : y (-3) 4 = true := by
      have h := C_cov_3_1
      rw [s3, s56, I1, I4, s15, s60, s25] at h
      revert h
      generalize y (-1) 2 = u_m1_2
      generalize y (-2) 3 = u_m2_3
      generalize y (-3) 4 = u_m3_4
      revert u_m1_2 u_m2_3 u_m3_4
      decide
    have s65 : y (-1) 6 = true := by
      have h := C_cov_5_0
      rw [I0, I5, s13, s61, s27] at h
      revert h
      generalize y (-1) 6 = u_m1_6
      revert u_m1_6
      decide
    have s66 : y (-3) 1 = true := by
      have h := C_cov_6_m2
      rw [s26, s60, s25] at h
      revert h
      generalize y (-3) 1 = u_m3_1
      revert u_m3_1
      decide
    have s67 : y (-1) 3 = false := by
      have h := C_cnt_2
      rw [s5, s50, I2, s63, s21] at h
      revert h
      generalize y (-1) 3 = u_m1_3
      generalize y (-2) 4 = u_m2_4
      generalize y (-4) 6 = u_m4_6
      revert u_m1_3 u_m2_4 u_m4_6
      decide
    have s68 : y (-2) 4 = false := by
      have h := C_cnt_2
      rw [s5, s50, I2, s67, s63, s21] at h
      revert h
      generalize y (-2) 4 = u_m2_4
      generalize y (-4) 6 = u_m4_6
      revert u_m2_4 u_m4_6
      decide
    have s69 : y (-4) 6 = false := by
      have h := C_cnt_2
      rw [s5, s50, I2, s67, s68, s63, s21] at h
      revert h
      generalize y (-4) 6 = u_m4_6
      revert u_m4_6
      decide
    have s70 : y (4) 1 = false := by
      have h := C_cnt_5
      rw [s11, s48, s58, I5, s65, s27] at h
      revert h
      generalize y (4) 1 = u_4_1
      generalize y (1) 4 = u_1_4
      revert u_4_1 u_1_4
      decide
    have s71 : y (1) 4 = false := by
      have h := C_cnt_5
      rw [s11, s70, s48, s58, I5, s65, s27] at h
      revert h
      generalize y (1) 4 = u_1_4
      revert u_1_4
      decide
    have s72 : y (-4) 2 = false := by
      have h := C_tight_m4
      rw [s22, s43, s69, s23] at h
      revert h
      generalize y (-4) 1 = u_m4_1
      generalize y (-4) 2 = u_m4_2
      generalize y (-4) 4 = u_m4_4
      generalize y (-4) 5 = u_m4_5
      revert u_m4_1 u_m4_2 u_m4_4 u_m4_5
      decide
    have s73 : y (4) 5 = false := by
      have h := C_tight_4
      rw [s9, s70, s62, s55, s54, s10] at h
      revert h
      generalize y (4) 3 = u_4_3
      generalize y (4) 5 = u_4_5
      revert u_4_3 u_4_5
      decide
    have s74 : y (-2) 1 = false := by
      have h := C_ex_1_m1
      rw [s1, s65, s27] at h
      revert h
      generalize y (-2) 1 = u_m2_1
      revert u_m2_1
      decide
    have s75 : y (5) 6 = true := by
      have h := C_ex_1_5
      rw [s11, s70, s10] at h
      revert h
      generalize y (5) 6 = u_5_6
      revert u_5_6
      decide
    have s76 : y (-5) 5 = true := by
      have h := C_cov_2_0
      rw [I0, I2, s13, s67, s61, s68, s28, s63, s69, s21] at h
      revert h
      generalize y (-4) 4 = u_m4_4
      generalize y (-5) 5 = u_m5_5
      revert u_m4_4 u_m5_5
      decide
    have s77 : y (5) 2 = true := by
      have h := C_cov_2_5
      rw [s11, s70, s48, s16, s58, s46, s71, s14, I5, I7] at h
      revert h
      generalize y (5) 2 = u_5_2
      generalize y (4) 3 = u_4_3
      revert u_5_2 u_4_3
      decide
    have h := C_cov_3_2
    rw [s5, s58, s50, s71, I2, I5, s67, s65, s68, s27] at h
    revert h
    decide
