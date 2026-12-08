import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarterLeft

/-!
# cycle_power_dyadic_middle_offset_outer_eighths_outer_full_of_near_quarter

Topic: combinatorics   Node: 3a3c867168f3

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-08); no claim about the open problem itself.

Conditional assembly of the outer-eighths case of the fold step. Let G = 2^(j+1), D = 8G = 2^(j+4). Assume (hNQ) the near-quarter statement for every model at exponent j+4: for every tight, exactly dyadically covered, fully covered integer Boolean class model with the inner hypothesis and the fold hypothesis (as below), every class that contains an offset in [2G, 3G), no offset in [3G, 5G), the far quarter [6G, 8G) and the first eighth [0, G) contains [0, 2G). Let G = 2^(j+1), D = 8G = 2^(j+4), and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+4 (x r a says that the class rooted at r contains offset a; no vertex-count hypothesis). Assume (hinner) every class with an offset in [3G, 5G) contains [0, 2G) and [6G, 8G) completely or is exactly the island [0, G) ∪ [3G, 5G) ∪ [7G, 8G); and (hfold) the fold y p a = x p a || x p (a + 4G) has the property one exponent lower: every y p with an offset in [G, 3G) contains [0, G) and [3G, 4G) or equals [0, G/2) ∪ [3G/2, 5G/2) ∪ [7G/2, 4G) on [0, 4G). Let the class x p contain an offset a in [2G, 6G) and no offset in [3G, 5G). If x p contains [0, G) and [7G, 8G), then it contains [0, 2G) and [6G, 8G) completely. This is cycle_power_dyadic_middle_offset_outer_eighths_outer_full with its remaining open half as a hypothesis.
-/

theorem cycle_power_dyadic_middle_offset_outer_eighths_outer_full_of_near_quarter (j : ℕ)
    (hNQ : ∀ (x : ℤ → ℕ → Bool)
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
    (hfold : ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) →
      (x p a || x p (a + 2^(j+3))) = true →
      (∀ i < 2^(j+1), (x p i || x p (i + 2^(j+3))) = true ∧
        (x p (i + 3*2^(j+1)) || x p (i + 3*2^(j+1) + 2^(j+3))) = true) ∨
      (∀ b < 2^(j+3), (x p b || x p (b + 2^(j+3))) = (decide (b < 2^j) ||
        (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))))
    (p : ℤ) (a : ℕ) (ha0 : 2^(j+2) ≤ a) (ha1 : a < 3*2^(j+1)) (hxa : x p a = true)
    (hno : ∀ c, 3*2^(j+1) ≤ c → c < 5*2^(j+1) → x p c = false)
    (hquarter : ∀ i < 2^(j+2), x p (i + 3*2^(j+2)) = true)
    (heighth : ∀ i < 2^(j+1), x p i = true),
    ∀ k < 2^(j+2), x p k = true)
    (x : ℤ → ℕ → Bool)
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
    (hfold : ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) →
      (x p a || x p (a + 2^(j+3))) = true →
      (∀ i < 2^(j+1), (x p i || x p (i + 2^(j+3))) = true ∧
        (x p (i + 3*2^(j+1)) || x p (i + 3*2^(j+1) + 2^(j+3))) = true) ∨
      (∀ b < 2^(j+3), (x p b || x p (b + 2^(j+3))) = (decide (b < 2^j) ||
        (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))))
    (p : ℤ) (a : ℕ) (ha0 : 2^(j+2) ≤ a) (ha1 : a < 3*2^(j+2)) (hxa : x p a = true)
    (hno : ∀ c, 3*2^(j+1) ≤ c → c < 5*2^(j+1) → x p c = false)
    (heighth : ∀ i < 2^(j+1), x p i = true ∧ x p (i + 7*2^(j+1)) = true) :
    ∀ i < 2^(j+2), x p i = true ∧ x p (i + 3*2^(j+2)) = true := by
  have h2 : (2:ℕ)^(j+2) = 2*2^(j+1) := by ring
  have h3 : (2:ℕ)^(j+3) = 4*2^(j+1) := by ring
  have hD : (2:ℕ)^(j+4) = 8*2^(j+1) := by ring
  have hG : (2:ℕ)^(j+1) = 2*2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  by_cases hlt : a < 3*2^(j+1)
  · have hfar := cycle_power_dyadic_middle_offset_outer_eighths_far_quarter j x htight hexact hcover
      hinner p a ha0 hlt hxa heighth
    have hq : ∀ i < 2^(j+2), x p (i + 3*2^(j+2)) = true := by
      intro i hi
      by_cases hi1 : i < 2^(j+1)
      · exact hfar i hi1
      · have := (heighth (i - 2^(j+1)) (by omega)).2
        rwa [show i - 2^(j+1) + 7*2^(j+1) = i + 3*2^(j+2) by omega] at this
    have hnear := hNQ x htight hexact hcover
      hinner hfold p a ha0 hlt hxa hno hq (fun i hi => (heighth i hi).1)
    exact fun i hi => ⟨hnear i hi, hq i hi⟩
  · have ha5 : 5*2^(j+1) ≤ a := by
      by_contra hc
      have := hno a (by omega) (by omega)
      rw [hxa] at this
      exact Bool.noConfusion this
    have hleft := cycle_power_dyadic_middle_offset_outer_eighths_far_quarter_left j x htight hexact
      hcover hinner p a ha5 ha1 hxa heighth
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
    have key : ∀ (q : ℤ) (b : ℕ), b < 2^(j+3) →
        (x (2*p - q) (2^(j+4) - 1 - b) || x (2*p - q) (2^(j+4) - 1 - (b + 2^(j+3))))
          = (x (2*p - q) (2^(j+3) - 1 - b) || x (2*p - q) (2^(j+3) - 1 - b + 2^(j+3))) := by
      intro q b hb
      have e1 : 2^(j+4) - 1 - b = 2^(j+3) - 1 - b + 2^(j+3) := by omega
      have e2 : 2^(j+4) - 1 - (b + 2^(j+3)) = 2^(j+3) - 1 - b := by omega
      rw [e1, e2, Bool.or_comm]
    have hfo : ∀ (q : ℤ) (b : ℕ), 2^(j+1) ≤ b → b < 3*2^(j+1) →
        (x (2*p - q) (2^(j+4) - 1 - b) || x (2*p - q) (2^(j+4) - 1 - (b + 2^(j+3)))) = true →
        (∀ i < 2^(j+1), (x (2*p - q) (2^(j+4) - 1 - i) ||
            x (2*p - q) (2^(j+4) - 1 - (i + 2^(j+3)))) = true ∧
          (x (2*p - q) (2^(j+4) - 1 - (i + 3*2^(j+1))) ||
            x (2*p - q) (2^(j+4) - 1 - (i + 3*2^(j+1) + 2^(j+3)))) = true) ∨
        (∀ b < 2^(j+3), (x (2*p - q) (2^(j+4) - 1 - b) ||
            x (2*p - q) (2^(j+4) - 1 - (b + 2^(j+3)))) = (decide (b < 2^j) ||
          (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) := by
      intro q b hb1 hb2 hx
      rw [key q b (by omega)] at hx
      rcases hfold (2*p - q) (2^(j+3) - 1 - b) (by omega) (by omega) hx with h | h
      · left
        intro i hi
        constructor
        · rw [key q i (by omega)]
          have := (h (2^(j+1) - 1 - i) (by omega)).2
          rwa [show 2^(j+1) - 1 - i + 3*2^(j+1) = 2^(j+3) - 1 - i by omega] at this
        · rw [key q (i + 3*2^(j+1)) (by omega)]
          have := (h (2^(j+1) - 1 - i) (by omega)).1
          rwa [show 2^(j+1) - 1 - i = 2^(j+3) - 1 - (i + 3*2^(j+1)) by omega] at this
      · right
        intro b hb
        rw [key q b hb, h (2^(j+3) - 1 - b) (by omega)]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        omega
    have hnear := hNQ
      (fun r b => x (2*p - r) (2^(j+4) - 1 - b)) hR1 hR2 hR3 hin hfo p (2^(j+4) - 1 - a)
      (by omega) (by omega)
      (by
        show x (2*p - p) (2^(j+4) - 1 - (2^(j+4) - 1 - a)) = true
        rw [hpp, show 2^(j+4) - 1 - (2^(j+4) - 1 - a) = a by omega]; exact hxa)
      (by
        intro c hc1 hc2
        show x (2*p - p) (2^(j+4) - 1 - c) = false
        rw [hpp]; exact hno _ (by omega) (by omega))
      (by
        intro i hi
        show x (2*p - p) (2^(j+4) - 1 - (i + 3*2^(j+2))) = true
        rw [hpp]; exact hleft _ (by omega))
      (by
        intro i hi
        show x (2*p - p) (2^(j+4) - 1 - i) = true
        rw [hpp]
        have := (heighth (2^(j+1) - 1 - i) (by omega)).2
        rwa [show 2^(j+1) - 1 - i + 7*2^(j+1) = 2^(j+4) - 1 - i by omega] at this)
    intro i hi
    refine ⟨hleft i hi, ?_⟩
    have := hnear (2^(j+2) - 1 - i) (by omega)
    have this' : x (2*p - p) (2^(j+4) - 1 - (2^(j+2) - 1 - i)) = true := this
    rw [hpp, show 2^(j+4) - 1 - (2^(j+2) - 1 - i) = i + 3*2^(j+2) by omega] at this'
    exact this'
