import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerThreeCountFreeNoClassThreeOneWithoutSix
import AFTD.Kb.Tcs.CyclePowerThreeCountFreeNoClassThreeSixWithoutOne
import AFTD.Kb.Tcs.CyclePowerThreeCountFreeNoClassThreeAlone
import AFTD.Kb.Tcs.CyclePowerThreeCountFreeNoClassFourSixWithoutOne
import AFTD.Kb.Tcs.CyclePowerThreeCountFreeNoClassFourOneWithoutSix
import AFTD.Kb.Tcs.CyclePowerThreeCountFreeNoClassFourAlone

/-!
# cycle_power_three_inner_offset_outer_full_or_island

Topic: combinatorics   Node: 1a9479e33c2a

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-11); no claim about the open problem itself.

Let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent 3, D = 8 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < 3 and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+8-2^i); covered: for 1 <= d < 8 and every v some a < 8-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Then every class that contains the offset 3 or the offset 4 contains the offsets 0, 1, 6, 7 or is exactly the island {0, 3, 4, 7}. This is the case j = 0 (exponent 3) of the conjecture cycle_power_dyadic_inner_offset_outer_full_or_island.
-/

theorem cycle_power_three_inner_offset_outer_full_or_island (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight 3 (x p) =
      (Finset.range (2^3)).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < 3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^3-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^3 → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^3-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true) :
    ∀ (p : ℤ) (a : ℕ), 3 ≤ a → a < 5 → x p a = true →
      (∀ i < 2, x p i = true ∧ x p (i + 6) = true) ∨
      (∀ b < 8, x p b = (decide (b < 1) || (decide (3 ≤ b) && decide (b < 5)) || decide (7 ≤ b))) := by
  intro p a ha0 ha1 hxa
  -- the model shifted so that the class p sits at the root 0
  have yt : ∀ q, cycle_power_dyadic_class_weight 3 ((fun (r : ℤ) (b : ℕ) => x (p + r) b) q) =
      (Finset.range (2^3)).sum (fun a => ((fun (r : ℤ) (b : ℕ) => x (p + r) b) q a).toNat) :=
    fun q => htight (p + q)
  have ye : ∀ i < 3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      ((fun (r : ℤ) (b : ℕ) => x (p + r) b) (v-(a : ℤ)) a &&
        (fun (r : ℤ) (b : ℕ) => x (p + r) b) (v-(a : ℤ)) (a+2^3-2^i)).toNat) = 1 := by
    intro i hi v
    have h := hexact i hi (p + v)
    simpa only [add_sub_assoc] using h
  have yc : ∀ d : ℕ, 1 ≤ d → d < 2^3 → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^3-d ∧ (fun (r : ℤ) (b : ℕ) => x (p + r) b) (v-(a : ℤ)) a = true ∧
        (fun (r : ℤ) (b : ℕ) => x (p + r) b) (v-(a : ℤ)) (a+d) = true := by
    intro d hd1 hd2 v
    obtain ⟨a, ha, h1, h2⟩ := hcover d hd1 hd2 (p + v)
    exact ⟨a, ha, by simpa only [add_sub_assoc] using h1, by simpa only [add_sub_assoc] using h2⟩
  have e : ∀ b, (fun (r : ℤ) (b : ℕ) => x (p + r) b) 0 b = x p b := fun b => by simp
  have F1 := cycle_power_three_count_free_no_class_three_one_without_six _ yt ye yc
  have F2 := cycle_power_three_count_free_no_class_three_six_without_one _ yt ye yc
  have F3 := cycle_power_three_count_free_no_class_three_alone _ yt ye yc
  have F4 := cycle_power_three_count_free_no_class_four_six_without_one _ yt ye yc
  have F5 := cycle_power_three_count_free_no_class_four_one_without_six _ yt ye yc
  have F6 := cycle_power_three_count_free_no_class_four_alone _ yt ye yc
  simp only [e] at F1 F2 F3 F4 F5 F6
  have h0 := hexact 0 (by norm_num) p
  have ht := htight p
  unfold cycle_power_dyadic_class_weight at ht
  norm_num [Finset.sum_range_succ] at ht h0
  have ha34 : x p 3 = true ∨ x p 4 = true := by
    interval_cases a
    · exact Or.inl hxa
    · exact Or.inr hxa
  have key : (x p 0 = true ∧ x p 1 = true ∧ x p 6 = true ∧ x p 7 = true) ∨
      (x p 0 = true ∧ x p 1 = false ∧ x p 2 = false ∧ x p 3 = true ∧ x p 4 = true ∧ x p 5 = false ∧
        x p 6 = false ∧ x p 7 = true) := by
    have G1 : (x p 3 && x p 1 && !x p 6) = false := by
      cases h3 : x p 3 <;> cases h1 : x p 1 <;> cases h6 : x p 6 <;> first | rfl | exact (F1 h3 h1 h6).elim
    have G2 : (x p 3 && x p 6 && !x p 1) = false := by
      cases h3 : x p 3 <;> cases h6 : x p 6 <;> cases h1 : x p 1 <;> first | rfl | exact (F2 h3 h6 h1).elim
    have G3 : (x p 3 && !x p 6 && !x p 1 && !x p 4) = false := by
      cases h3 : x p 3 <;> cases h6 : x p 6 <;> cases h1 : x p 1 <;> cases h4 : x p 4 <;>
        first | rfl | exact (F3 h3 h6 h1 h4).elim
    have G4 : (x p 4 && x p 6 && !x p 1) = false := by
      cases h4 : x p 4 <;> cases h6 : x p 6 <;> cases h1 : x p 1 <;> first | rfl | exact (F4 h4 h6 h1).elim
    have G5 : (x p 4 && x p 1 && !x p 6) = false := by
      cases h4 : x p 4 <;> cases h1 : x p 1 <;> cases h6 : x p 6 <;> first | rfl | exact (F5 h4 h1 h6).elim
    have G6 : (x p 4 && !x p 1 && !x p 6 && !x p 3) = false := by
      cases h4 : x p 4 <;> cases h1 : x p 1 <;> cases h6 : x p 6 <;> cases h3 : x p 3 <;>
        first | rfl | exact (F6 h4 h1 h6 h3).elim
    clear F1 F2 F3 F4 F5 F6
    revert ht h0 ha34 G1 G2 G3 G4 G5 G6
    generalize x p 0 = c0; generalize x p 1 = c1; generalize x p 2 = c2; generalize x p 3 = c3
    generalize x p 4 = c4; generalize x p 5 = c5; generalize x p 6 = c6; generalize x p 7 = c7
    cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> cases c6 <;> cases c7 <;> decide
  rcases key with ⟨k0, k1, k6, k7⟩ | ⟨k0, k1, k2, k3, k4, k5, k6, k7⟩
  · left
    intro i hi
    interval_cases i
    · exact ⟨k0, k6⟩
    · exact ⟨k1, k7⟩
  · right
    intro b hb
    interval_cases b <;> simp [k0, k1, k2, k3, k4, k5, k6, k7]
