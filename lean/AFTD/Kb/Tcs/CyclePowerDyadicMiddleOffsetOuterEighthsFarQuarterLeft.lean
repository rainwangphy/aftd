import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_middle_offset_outer_eighths_far_quarter_left

Topic: combinatorics   Node: e6418721750a

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-07) as the mirror image of cycle_power_dyadic_middle_offset_outer_eighths_far_quarter; no claim about the open problem itself.

Mirror image of the far-quarter half of the outer-eighths case of the fold step, no vertex-count hypothesis and no fold hypothesis. Let G = 2^(j+1), D = 8G = 2^(j+4), and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+4 (x r a says that the class rooted at r contains offset a). Assume (hinner) every class with an offset in [3G, 5G) contains [0, 2G) and [6G, 8G) completely or is exactly the island [0, G) ∪ [3G, 5G) ∪ [7G, 8G). If the class x p contains an offset a in [5G, 6G) and contains the outer eighths [0, G) and [7G, 8G), then it contains the whole quarter [0, 2G): x p k = true for every k < 2G.
-/

theorem rt1h_reflect (m : ℕ) (x : ℤ → ℕ → Bool) (c : ℤ)
    (htight : ∀ p, cycle_power_dyadic_class_weight m (x p) =
      (Finset.range (2^m)).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < m, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^m-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^m → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^m-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true) :
    (∀ p, cycle_power_dyadic_class_weight m (fun a => x (c - p) (2^m - 1 - a)) =
      (Finset.range (2^m)).sum (fun a => (x (c - p) (2^m - 1 - a)).toNat)) ∧
    (∀ i < m, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (c - (v-(a : ℤ))) (2^m - 1 - a) && x (c - (v-(a : ℤ))) (2^m - 1 - (a+2^m-2^i))).toNat) = 1) ∧
    (∀ d : ℕ, 1 ≤ d → d < 2^m → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^m-d ∧ x (c - (v-(a : ℤ))) (2^m - 1 - a) = true ∧
        x (c - (v-(a : ℤ))) (2^m - 1 - (a+d)) = true) := by
  have hmpos : 0 < 2^m := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro p
    rw [Finset.sum_range_reflect (fun a => (x (c - p) a).toNat) (2^m), ← htight (c - p)]
    unfold cycle_power_dyadic_class_weight
    congr 1
    · beta_reduce
      rw [show 2^m - 1 - 0 = 2^m - 1 by omega, show 2^m - 1 - (2^m - 1) = 0 by omega, Bool.and_comm]
    · apply Finset.sum_congr rfl
      intro i hi
      have him : i < m := Finset.mem_range.mp hi
      have hle : 2^i ≤ 2^m := Nat.pow_le_pow_right (by norm_num) him.le
      by_cases h0 : i = 0
      · simp [h0]
      · rw [if_neg h0, if_neg h0]
        rw [← Finset.sum_range_reflect (fun a => (x (c - p) a && x (c - p) (a + 2^m - 2^i)).toNat) (2^i)]
        apply Finset.sum_congr rfl
        intro a ha
        have hai : a < 2^i := Finset.mem_range.mp ha
        beta_reduce
        rw [show 2^m - 1 - (a + 2^m - 2^i) = 2^i - 1 - a by omega,
          show 2^i - 1 - a + 2^m - 2^i = 2^m - 1 - a by omega, Bool.and_comm]
  · intro i hi v
    have hle : 2^i ≤ 2^m := Nat.pow_le_pow_right (by norm_num) hi.le
    have hipos : 0 < 2^i := by positivity
    refine Eq.trans ?_ (hexact i hi (c - v + ((2^i - 1 : ℕ):ℤ)))
    rw [← Finset.sum_range_reflect (fun a => (x (c - v + ((2^i - 1 : ℕ):ℤ) - (a:ℤ)) a &&
        x (c - v + ((2^i - 1 : ℕ):ℤ) - (a:ℤ)) (a + 2^m - 2^i)).toNat) (2^i)]
    apply Finset.sum_congr rfl
    intro a ha
    have hai : a < 2^i := Finset.mem_range.mp ha
    rw [show c - v + ((2^i - 1 : ℕ):ℤ) - ((2^i - 1 - a : ℕ):ℤ) = c - (v - (a:ℤ)) by omega,
      show 2^m - 1 - (a + 2^m - 2^i) = 2^i - 1 - a by omega,
      show 2^i - 1 - a + 2^m - 2^i = 2^m - 1 - a by omega, Bool.and_comm]
  · intro d hd1 hd2 v
    obtain ⟨a, ha, h0, h1⟩ := hcover d hd1 hd2 (c - v + ((2^m - 1 - d : ℕ):ℤ))
    refine ⟨2^m - 1 - d - a, by omega, ?_, ?_⟩
    · rw [show c - (v - ((2^m - 1 - d - a : ℕ):ℤ)) = c - v + ((2^m - 1 - d : ℕ):ℤ) - (a:ℤ) by omega,
        show 2^m - 1 - (2^m - 1 - d - a) = a + d by omega]
      exact h1
    · rw [show c - (v - ((2^m - 1 - d - a : ℕ):ℤ)) = c - v + ((2^m - 1 - d : ℕ):ℤ) - (a:ℤ) by omega,
        show 2^m - 1 - (2^m - 1 - d - a + d) = a by omega]
      exact h0

theorem cycle_power_dyadic_middle_offset_outer_eighths_far_quarter_left (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+4) (x p) =
      (Finset.range (2^(j+4))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+4, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+4)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+4) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+4)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (hinner : ∀ (p : ℤ) (a : ℕ), 3*2^(j+1) ≤ a → a < 5*2^(j+1) → x p a = true →
      (∀ i < 2^(j+2), x p i = true ∧ x p (i + 3*2^(j+2)) = true) ∨
      (∀ b < 2^(j+4), x p b = (decide (b < 2^(j+1)) ||
        (decide (3*2^(j+1) ≤ b) && decide (b < 5*2^(j+1))) || decide (7*2^(j+1) ≤ b))))
    (p : ℤ) (a : ℕ) (ha0 : 5*2^(j+1) ≤ a) (ha1 : a < 3*2^(j+2)) (hxa : x p a = true)
    (heighth : ∀ i < 2^(j+1), x p i = true ∧ x p (i + 7*2^(j+1)) = true) :
    ∀ k < 2^(j+2), x p k = true := by
  have h2 : (2:ℕ)^(j+2) = 2*2^(j+1) := by ring
  have hD : (2:ℕ)^(j+4) = 8*2^(j+1) := by ring
  have hgpos : 0 < 2^(j+1) := by positivity
  obtain ⟨hR1, hR2, hR3⟩ := rt1h_reflect (j+4) x (2*p) htight hexact hcover
  have hpp : 2*p - p = p := by ring
  have hin : ∀ (q : ℤ) (b : ℕ), 3*2^(j+1) ≤ b → b < 5*2^(j+1) →
      x (2*p - q) (2^(j+4) - 1 - b) = true →
      (∀ i < 2^(j+2), x (2*p - q) (2^(j+4) - 1 - i) = true ∧
        x (2*p - q) (2^(j+4) - 1 - (i + 3*2^(j+2))) = true) ∨
      (∀ b < 2^(j+4), x (2*p - q) (2^(j+4) - 1 - b) = (decide (b < 2^(j+1)) ||
        (decide (3*2^(j+1) ≤ b) && decide (b < 5*2^(j+1))) || decide (7*2^(j+1) ≤ b))) := by
    intro q b hb1 hb2 hx
    rcases hinner (2*p - q) (2^(j+4) - 1 - b) (by omega) (by omega) hx with h | h
    · left
      intro i hi
      constructor
      · have := (h (2^(j+2) - 1 - i) (by omega)).2
        rwa [show 2^(j+2) - 1 - i + 3*2^(j+2) = 2^(j+4) - 1 - i by omega] at this
      · have := (h (2^(j+2) - 1 - i) (by omega)).1
        rwa [show 2^(j+4) - 1 - (i + 3*2^(j+2)) = 2^(j+2) - 1 - i by omega]
    · right
      intro b hb
      rw [h (2^(j+4) - 1 - b) (by omega)]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      omega
  have hmain := cycle_power_dyadic_middle_offset_outer_eighths_far_quarter j
    (fun r b => x (2*p - r) (2^(j+4) - 1 - b)) hR1 hR2 hR3 hin p (2^(j+4) - 1 - a)
    (by omega) (by omega)
    (by
      show x (2*p - p) (2^(j+4) - 1 - (2^(j+4) - 1 - a)) = true
      rw [hpp, show 2^(j+4) - 1 - (2^(j+4) - 1 - a) = a by omega]; exact hxa)
    (by
      intro i hi
      show x (2*p - p) (2^(j+4) - 1 - i) = true ∧ x (2*p - p) (2^(j+4) - 1 - (i + 7*2^(j+1))) = true
      rw [hpp]
      constructor
      · have := (heighth (2^(j+1) - 1 - i) (by omega)).2
        rwa [show 2^(j+1) - 1 - i + 7*2^(j+1) = 2^(j+4) - 1 - i by omega] at this
      · have := (heighth (2^(j+1) - 1 - i) (by omega)).1
        rwa [show 2^(j+4) - 1 - (i + 7*2^(j+1)) = 2^(j+1) - 1 - i by omega])
  intro k hk
  by_cases hk1 : k < 2^(j+1)
  · exact (heighth k hk1).1
  · have := hmain (2^(j+2) - 1 - k) (by omega)
    have this' : x (2*p - p) (2^(j+4) - 1 - (2^(j+2) - 1 - k + 3*2^(j+2))) = true := this
    rw [hpp, show 2^(j+4) - 1 - (2^(j+2) - 1 - k + 3*2^(j+2)) = k by omega] at this'
    exact this'
