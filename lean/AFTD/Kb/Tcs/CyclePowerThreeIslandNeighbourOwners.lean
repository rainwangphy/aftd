import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerThreeMiddleOffsetOuterFullOrIsland
import AFTD.Kb.Tcs.CyclePowerDyadicExactEndpoints
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent

/-!
# cycle_power_three_island_neighbour_owners

Topic: combinatorics   Node: 0870960d72e4

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper for the cycle-power equivalence covering problem, in the integer class model with no count or periodicity hypothesis.

Consider tight integer Boolean class models with exact dyadic ownership and full ordinary pair coverage. At width eight, if the class at p has offsets {0,3,4,7}, the class at p−1 lacks offset 4, and the classes at p+3 and p+7 each contain offsets 2 and 6.
-/

theorem cycle_power_three_island_neighbour_owners (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight 3 (x p) =
      (Finset.range (2^3)).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < 3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^3-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^3 → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^3-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (hI : ∀ a < 8, x p a =
      (decide (a < 1) || (decide (3 ≤ a) && decide (a < 5)) || decide (7 ≤ a))) :
    x (p-1) 4 = false ∧ x (p+3) 2 = true ∧ x (p+3) 6 = true ∧
    x (p+7) 2 = true ∧ x (p+7) 6 = true := by
  have shape := cycle_power_three_middle_offset_outer_full_or_island x htight hexact hcover
  have ends := cycle_power_dyadic_exact_endpoints 3 (by omega) x hexact
  have mid (r : ℤ) : (x r 2 = true ∨ x r 3 = true ∨ x r 4 = true ∨ x r 5 = true) →
      (x r 1 = true ∧ x r 6 = true) ∨
      (x r 1 = false ∧ x r 2 = false ∧ x r 3 = true ∧ x r 4 = true ∧
        x r 5 = false ∧ x r 6 = false) := by
    intro h
    obtain ⟨i,a,b,c⟩ : ∃ i : ℕ, 2 ≤ i ∧ i < 6 ∧ x r i = true := by
      rcases h with h|h|h|h
      · exact ⟨2,by decide,by decide,h⟩
      · exact ⟨3,by decide,by decide,h⟩
      · exact ⟨4,by decide,by decide,h⟩
      · exact ⟨5,by decide,by decide,h⟩
    rcases shape r i a b c with H|H
    · exact Or.inl ⟨(H 1 (by decide)).1,(H 0 (by decide)).2⟩
    · right
      exact ⟨H 1 (by decide),H 2 (by decide),H 3 (by decide),H 4 (by decide),
        H 5 (by decide),H 6 (by decide)⟩
  have ex1 (r : ℤ) : x r 6 = !x (r-1) 1 := by
    have e := hexact 1 (by decide) r
    norm_num [Finset.sum_range_succ, (ends r).1, show x (r-1) 7 = true from (ends _).2] at e
    revert e
    generalize x r 6 = a
    generalize x (r-1) 1 = b
    revert a b
    decide
  have ex2 (r : ℤ) : ((x r 4 || x (r-1) 5 || x (r-2) 2 || x (r-3) 3) = true) ∧
      (x r 4 = true → x (r-1) 5 = false ∧ x (r-2) 2 = false ∧ x (r-3) 3 = false) ∧
      (x (r-1) 5 = true → x (r-2) 2 = false ∧ x (r-3) 3 = false) ∧
      (x (r-2) 2 = true → x (r-3) 3 = false) := by
    have e := hexact 2 (by decide) r
    have a : (x (r-1) 1 && x (r-1) 5) = x (r-1) 5 := by
      have h := (cycle_power_dyadic_tight_class_parent 3 2 (by decide) (by decide) _ (htight (r-1)) 1 (by decide)).1 (by decide)
      change x (r-1) 5 = true → x (r-1) 1 = true at h
      cases e5 : x (r-1) 5
      · simp
      · simp [h e5]
    have b : (x (r-2) 2 && x (r-2) 6) = x (r-2) 2 := by
      have h := (cycle_power_dyadic_tight_class_parent 3 2 (by decide) (by decide) _ (htight (r-2)) 2 (by decide)).2 (by decide)
      change x (r-2) 2 = true → x (r-2) 6 = true at h
      cases e2 : x (r-2) 2
      · simp
      · simp [h e2]
    norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.cast_ofNat,Nat.cast_zero,
      sub_zero,zero_add, (ends r).1, show x (r-3) 7 = true from (ends _).2,
      Bool.true_and,Bool.and_true,a,b] at e
    revert e
    generalize x r 4 = w
    generalize x (r-1) 5 = y
    generalize x (r-2) 2 = z
    generalize x (r-3) 3 = t
    revert w y z t
    decide
  have c2 (r : ℤ) : (x (r-0) 0 = true ∧ x (r-0) 2 = true) ∨
      (x (r-1) 1 = true ∧ x (r-1) 3 = true) ∨
      (x (r-2) 2 = true ∧ x (r-2) 4 = true) ∨
      (x (r-3) 3 = true ∧ x (r-3) 5 = true) ∨
      (x (r-4) 4 = true ∧ x (r-4) 6 = true) ∨
      (x (r-5) 5 = true ∧ x (r-5) 7 = true) := by
    obtain ⟨a,ha,u,v⟩ := hcover 2 (by decide) (by decide) r
    interval_cases a <;> norm_num at u v ⊢ <;> simp [u,v]
  have c3 (r : ℤ) : (x (r-0) 0 = true ∧ x (r-0) 3 = true) ∨
      (x (r-1) 1 = true ∧ x (r-1) 4 = true) ∨
      (x (r-2) 2 = true ∧ x (r-2) 5 = true) ∨
      (x (r-3) 3 = true ∧ x (r-3) 6 = true) ∨
      (x (r-4) 4 = true ∧ x (r-4) 7 = true) := by
    obtain ⟨a,ha,u,v⟩ := hcover 3 (by decide) (by decide) r
    interval_cases a <;> norm_num at u v ⊢ <;> simp [u,v]
  have c5 (r : ℤ) : (x (r-0) 0 = true ∧ x (r-0) 5 = true) ∨
      (x (r-1) 1 = true ∧ x (r-1) 6 = true) ∨
      (x (r-2) 2 = true ∧ x (r-2) 7 = true) := by
    obtain ⟨a,ha,u,v⟩ := hcover 5 (by decide) (by decide) r
    interval_cases a <;> norm_num at u v ⊢ <;> simp [u,v]
  have I3 : x p 3 = true := hI 3 (by decide)
  have I4 : x p 4 = true := hI 4 (by decide)
  have I1 : x p 1 = false := hI 1 (by decide)
  have I6 : x p 6 = false := hI 6 (by decide)
  have ex1_m1 := ex1 (p+(-1))
  have ex1_0 := ex1 (p+(0))
  have ex1_2 := ex1 (p+(2))
  have ex1_4 := ex1 (p+(4))
  have ex1_6 := ex1 (p+(6))
  have ex1_7 := ex1 (p+(7))
  have ex2_m1 := ex2 (p+(-1))
  have ex2_0 := ex2 (p+(0))
  have ex2_3 := ex2 (p+(3))
  have ex2_5 := ex2 (p+(5))
  have ex2_6 := ex2 (p+(6))
  have ex2_7 := ex2 (p+(7))
  have c2_3 := c2 (p+(3))
  have c2_7 := c2 (p+(7))
  have c3_3 := c3 (p+(3))
  have c3_7 := c3 (p+(7))
  have c5_m1 := c5 (p+(-1))
  have c5_0 := c5 (p+(0))
  have c5_2 := c5 (p+(2))
  have c5_6 := c5 (p+(6))
  have mid_m3 := mid (p+(-3))
  have mid_m2 := mid (p+(-2))
  have mid_m1 := mid (p+(-1))
  have mid_0 := mid (p+(0))
  have mid_1 := mid (p+(1))
  have mid_2 := mid (p+(2))
  have mid_3 := mid (p+(3))
  have mid_4 := mid (p+(4))
  have mid_5 := mid (p+(5))
  have mid_6 := mid (p+(6))
  have mid_7 := mid (p+(7))
  clear * - I3 I4 I1 I6 ex1_m1 ex1_0 ex1_2 ex1_4 ex1_6 ex1_7 ex2_m1 ex2_0 ex2_3 ex2_5 ex2_6 ex2_7 c2_3 c2_7 c3_3 c3_7 c5_m1 c5_0 c5_2 c5_6 mid_m3 mid_m2 mid_m1 mid_0 mid_1 mid_2 mid_3 mid_4 mid_5 mid_6 mid_7
  grind (splits := 50)
