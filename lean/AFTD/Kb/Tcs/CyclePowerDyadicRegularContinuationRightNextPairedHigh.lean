import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicRegularContinuationRightBitOne
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.C

/-!
# cycle_power_dyadic_regular_continuation_right_next_paired_high

Topic: combinatorics   Node: 65c1060b9ef1

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Partial result towards the stated cycle_power_dyadic_regular_continuation_right_next_paired: the pairs (D - 2^i, D - 2^i + 1), 1 ≤ i ≤ t, of the class at p0+2 (these include the pair at D/2).

Part of the rightward continuation, uniform in the exponent. Let t ≥ 2 and D = 2^(t+1). In a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent t+1 with exactly t+2 active classes at every vertex, suppose that for every root r with p0 - 3·2^t ≤ r ≤ p0: if p0 - r is even, the class rooted at r contains offset 1 and its offsets come in consecutive pairs (2i and 2i+1 both in or both out, i < 2^t); if p0 - r is odd, that class consists of its two endpoints only, and suppose the class rooted at p0+1 consists of its two endpoints only. Then for every 1 ≤ i ≤ t the class rooted at p0+2 contains offset D - 2^i exactly when it contains offset D - 2^i + 1.
-/

theorem cpd_next_paired_high_two_le (s : Finset ℕ) (f : ℕ → ℕ) (a b : ℕ) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) (hfa : f a = 1) (hfb : f b = 1) : 2 ≤ s.sum f := by
  have hsub : ({a, b} : Finset ℕ) ⊆ s := by
    intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact ha
    · exact hb
  have := Finset.sum_le_sum_of_subset (f := f) hsub
  rw [Finset.sum_pair hab, hfa, hfb] at this
  exact this

theorem cycle_power_dyadic_regular_continuation_right_next_paired_high (t : ℕ) (ht : 2 ≤ t)
    (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (t+1) (x p) =
      (Finset.range (2^(t+1))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < t+1, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(t+1)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(t+1) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(t+1)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (hcount : ∀ v : ℤ, (Finset.range (2^(t+1))).sum (fun a =>
      (x (v-(a : ℤ)) a).toNat) = (t+1)+1)
    (p0 : ℤ)
    (hreg : ∀ r : ℤ, p0 - 3*2^t ≤ r → r ≤ p0 →
      ((p0 - r) % 2 = 0 → x r 1 = true ∧ ∀ i < 2^t, x r (2*i) = x r (2*i+1)) ∧
      ((p0 - r) % 2 = 1 → ∀ a, 0 < a → a < 2^(t+1) - 1 → x r a = false))
    (hend1 : ∀ a, 0 < a → a < 2^(t+1) - 1 → x (p0+1) a = false) :
    ∀ i, 1 ≤ i → i ≤ t → x (p0+2) (2^(t+1) - 2^i) = x (p0+2) (2^(t+1) - 2^i + 1) := by
  intro i hi1 hit
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = 2^t := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ℕ, I = 2^i := ⟨_, rfl⟩
  have hD : (2:ℕ)^(t+1) = 2*T := by rw [hT, pow_succ]; ring
  have hIT : I ≤ T := by rw [hI, hT]; exact Nat.pow_le_pow_right (by norm_num) hit
  obtain ⟨I', hI'⟩ : ∃ I' : ℕ, I = 2 * I' := ⟨2^(i-1), by rw [hI, ← pow_succ']; congr 1; omega⟩
  have hI2 : 2 ≤ I := by
    rw [hI]
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^i := Nat.pow_le_pow_right (by norm_num) hi1
  have hTz : ((2:ℤ))^t = (T:ℤ) := by rw [hT]; push_cast; rfl
  have hx : ∀ (q q' : ℤ) (a a' : ℕ), q = q' → a = a' → x q a = x q' a' := by
    intro q q' a a' h1 h2; rw [h1, h2]
  have hends : ∀ v : ℤ, x v 0 = true ∧ x v (2^(t+1) - 1) = true := by
    intro v
    have h := hexact 0 (by omega) v
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, sub_zero,
      Nat.zero_add] at h
    revert h
    generalize x v 0 = u
    generalize x v (2^(t+1) - 1) = w
    cases u <;> cases w <;> simp
  have hb1 := (cycle_power_dyadic_regular_continuation_right_bit_one t ht x htight hexact hcount
    p0 hreg).2
  rw [← hI]
  have h2 := hexact i (by omega) (p0+2)
  have h3 := hexact i (by omega) (p0+3)
  rw [← hI] at h2 h3
  cases hA : x (p0+2) (2^(t+1) - I) <;> cases hB : x (p0+2) (2^(t+1) - I + 1)
  · rfl
  · -- the class at p0+2 owns the rank-i pair at p0+3; any owner at p0+2 gives a second one
    exfalso
    have hne : (Finset.range I).sum (fun a =>
        (x (p0+2-(a : ℤ)) a && x (p0+2-(a : ℤ)) (a+2^(t+1)-I)).toNat) ≠ 0 := by omega
    obtain ⟨a, ha, hfa⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Finset.mem_range] at ha
    have hfa' : x (p0+2-(a:ℤ)) a = true ∧ x (p0+2-(a:ℤ)) (a+2^(t+1)-I) = true := by
      revert hfa
      cases x (p0+2-(a:ℤ)) a <;> cases x (p0+2-(a:ℤ)) (a+2^(t+1)-I) <;> simp
    rcases Nat.lt_or_ge a 2 with hlt | hge
    · rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
      · rw [hx _ (p0+2) (0+2^(t+1)-I) (2^(t+1)-I) (by simp) (by omega), hA] at hfa'
        exact absurd hfa'.2 (by decide)
      · rw [hx _ (p0+1) 1 1 (by push_cast; ring) rfl, hend1 1 (by omega) (by omega)] at hfa'
        exact absurd hfa'.1 (by decide)
    · have hr := hreg (p0+2-(a:ℤ)) (by rw [hTz]; omega) (by omega)
      rcases Nat.mod_two_eq_zero_or_one a with hpar | hpar
      · have hp := (hr.1 (by omega)).2
        have e1 := hp (a/2) (by omega)
        have e2 := hp ((a+2^(t+1)-I)/2) (by omega)
        rw [hx _ _ (2*(a/2)) a rfl (by omega)] at e1
        rw [hx _ _ (2*((a+2^(t+1)-I)/2)) (a+2^(t+1)-I) rfl (by omega)] at e2
        have := cpd_next_paired_high_two_le (Finset.range I) (fun a =>
          (x (p0+3-(a : ℤ)) a && x (p0+3-(a : ℤ)) (a+2^(t+1)-I)).toNat) 1 (a+1)
          (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) (by omega)
          (by
            show (x (p0+3-((1:ℕ):ℤ)) 1 && x (p0+3-((1:ℕ):ℤ)) (1+2^(t+1)-I)).toNat = 1
            rw [hx _ (p0+2) 1 1 (by push_cast; ring) rfl,
              hx _ (p0+2) (1+2^(t+1)-I) (2^(t+1)-I+1) (by push_cast; ring) (by omega), hb1, hB]; rfl)
          (by
            show (x (p0+3-((a+1:ℕ):ℤ)) (a+1) && x (p0+3-((a+1:ℕ):ℤ)) (a+1+2^(t+1)-I)).toNat = 1
            rw [hx _ (p0+2-(a:ℤ)) (a+1) (2*(a/2)+1) (by push_cast; ring) (by omega),
              hx _ (p0+2-(a:ℤ)) (a+1+2^(t+1)-I) (2*((a+2^(t+1)-I)/2)+1) (by push_cast; ring) (by omega),
              ← e1, ← e2, hfa'.1, hfa'.2]; rfl)
        omega
      · rw [hr.2 (by omega) a (by omega) (by omega)] at hfa'
        exact absurd hfa'.1 (by decide)
  · -- the class at p0+2 owns the rank-i pair at p0+2; the cover of D - I + 1 there gives another
    exfalso
    obtain ⟨a, ha, h1, h2'⟩ := hcover (2^(t+1) - I + 1) (by omega) (by omega) (p0+2)
    have hown : (x (p0+2-((0:ℕ):ℤ)) 0 && x (p0+2-((0:ℕ):ℤ)) (0+2^(t+1)-I)).toNat = 1 := by
      rw [hx _ (p0+2) 0 0 (by simp) rfl, hx _ (p0+2) (0+2^(t+1)-I) (2^(t+1)-I) (by simp) (by omega),
        (hends _).1, hA]; rfl
    rcases Nat.lt_or_ge a 2 with hlt | hge
    · rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
      · rw [hx _ (p0+2) (0 + (2^(t+1)-I+1)) (2^(t+1)-I+1) (by simp) (by omega), hB] at h2'
        exact absurd h2' (by decide)
      · rw [hx _ (p0+1) 1 1 (by push_cast; ring) rfl, hend1 1 (by omega) (by omega)] at h1
        exact absurd h1 (by decide)
    · have hr := hreg (p0+2-(a:ℤ)) (by rw [hTz]; omega) (by omega)
      rcases Nat.mod_two_eq_zero_or_one a with hpar | hpar
      · have e2 := (hr.1 (by omega)).2 ((a+2^(t+1)-I)/2) (by omega)
        rw [hx _ _ (2*((a+2^(t+1)-I)/2)) (a+2^(t+1)-I) rfl (by omega),
          hx _ _ (2*((a+2^(t+1)-I)/2)+1) (a + (2^(t+1)-I+1)) rfl (by omega), h2'] at e2
        have := cpd_next_paired_high_two_le (Finset.range I) (fun a =>
          (x (p0+2-(a : ℤ)) a && x (p0+2-(a : ℤ)) (a+2^(t+1)-I)).toNat) 0 a
          (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) (by omega) hown
          (by show (x (p0+2-(a:ℤ)) a && x (p0+2-(a:ℤ)) (a+2^(t+1)-I)).toNat = 1
              rw [h1, e2]; rfl)
        omega
      · rw [hr.2 (by omega) a (by omega) (by omega)] at h1
        exact absurd h1 (by decide)
  · rfl
