import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter
import AFTD.Kb.Tcs.CyclePowerDyadicHighCornersImpFinalSegment

/-!
# cycle_power_dyadic_full_class_shifted_first_block

Topic: combinatorics   Node: 12bee46e7d5d

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper for the shifted power case of cycle_power_dyadic_full_class_right_no_inner_offset. Adapts cycle_power_dyadic_full_class_top_low_dyadic_chain_upper_half and cycle_power_dyadic_high_corners_imp_final_segment.

Write G = 2^j, Q = 2G, H = 4G and D = 8G. In a tight integer Boolean class model with exact dyadic ownership and ordinary coverage, suppose 1 ≤ r ≤ G and the class at p+r contains p+H. Suppose the class at p+Q contains p+H−1 and p+D. If the class at p−1 is full, the class at p+Q contains every offset below Q.
-/

theorem cycle_power_dyadic_full_class_shifted_first_block (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (hfull : ∀ b < 2^(j+3), x (p-1) b = true)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 2^j)
    (hch : x (p + ((2^(j+1) : ℕ) : ℤ)) (2^(j+1) - 1) = true ∧
      x (p + ((2^(j+1) : ℕ) : ℤ)) (2^(j+3)-2^(j+1)) = true)
    (hT : x (p + (r : ℤ)) (2^(j+2) - r) = true) :
    ∀ a < 2^(j+1), x (p + ((2^(j+1) : ℕ) : ℤ)) a = true := by
  have hzero (u : ℤ) : x u 0 = true := by
    have h := hexact 0 (by omega) u
    simp at h
    exact h.1
  have upper : ∀ k, k ≤ j → ∀ (W : ℤ) (b0 : ℕ), b0 < 2^(k+1+1) →
      W + (b0 : ℤ) = p + ((2^(k+1+1) : ℕ) : ℤ) → x W b0 = true →
      x W (b0 + 2^(j+3) - 2^(k+1+1)) = true →
      (∀ s : ℕ, 2^(k+1) < s → s < 2^(k+1+1) → W ≠ p + (s : ℤ)) →
      x (p + ((2^(k+1) : ℕ) : ℤ)) (2^(j+3) - 2^(k+1)) = true →
      x (p + ((2^(k+1) : ℕ) : ℤ)) (2^(k+1)-1) = true →
      ∀ a0, 2^k ≤ a0 → a0 < 2^(k+1) → x (p + ((2^(k+1) : ℕ) : ℤ)) a0 = true := by
    intro i hi W b0 hb0 hWv hW0 hW hWn hM hxlast a0 ha1 ha2
    by_cases hlast : a0 = 2^(i+1)-1
    · rw [hlast]; exact hxlast
    have hparA := fun (q : ℤ) (a : ℕ) (ha : a < 2^(i+1)) =>
      cycle_power_dyadic_tight_class_parent (j+3) (i+1) (by omega) (by omega) (x q) (htight q) a ha
    have hparB := fun (q : ℤ) (a : ℕ) (ha : a < 2^(i+1+1)) =>
      cycle_power_dyadic_tight_class_parent (j+3) (i+1+1) (by omega) (by omega) (x q) (htight q) a ha
    simp only [Nat.add_sub_cancel] at hparA hparB
    obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 2^i := ⟨_, rfl⟩
    have hI : 2^(i+1) = 2*E := by rw [hE]; ring
    have hII : 2^(i+1+1) = 4*E := by rw [hE]; ring
    have hE1 : 1 ≤ E := by rw [hE]; exact Nat.one_le_two_pow
    have hED : 4*E ≤ 2^(j+2) := by
      rw [← hII]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hD : (2:ℕ)^(j+3) = 2*2^(j+2) := by ring
    have hj1 : (2:ℕ)^(j+2) = 2*2^(j+1) := by ring
    rw [← hE] at ha1 hparA
    -- the class at p + 2E owns the rank-(i+1) pair ending at p + D
    -- cover the pair (p + 2E + a0, p + D)
    obtain ⟨b, hb, hu1, hu2⟩ := hcover (2^(j+3) - 2*E - a0) (by omega) (by omega)
      (p + ((2*E + a0 : ℕ) : ℤ))
    obtain ⟨U, hU⟩ : ∃ U : ℤ, U = p + ((2*E + a0 : ℕ) : ℤ) - (b : ℤ) := ⟨_, rfl⟩
    rw [← hU] at hu1 hu2
    by_cases c1 : 2*E ≤ b
    · exfalso
      have u := (hparB U b (by omega)).2 (by omega) hu1
      have := rt1h_own (j+3) x hexact (i+1+1) (by omega) U (p-1) b (b + 2^(j+3) - 2^(i+1+1))
        (2*E + a0 + 1) (2*E + a0 + 1 + 2^(j+3) - 2^(i+1+1))
        (by omega) (by omega) rfl rfl (by omega) hu1 u
        (hfull _ (by omega)) (hfull _ (by omega))
      omega
    by_cases c2 : b < a0
    · exfalso
      -- the coverer is rooted more than 2E above p and owns the rank-(i+2) pair ending at p + D
      have u := (hparB U (b + (2*E - a0)) (by omega)).1 (by omega)
        (by rwa [show b + (2*E - a0) + 2^(j+3) - 2^(i+1+1) = b + (2^(j+3) - 2*E - a0) by omega])
      have eqUW := rt1h_own (j+3) x hexact (i+1+1) (by omega) U W
        (b + (2*E - a0)) (b + (2^(j+3) - 2*E - a0)) b0 (b0 + 2^(j+3) - 2^(i+1+1))
        (by omega) hb0 (by omega) rfl (by rw [hWv]; omega) u hu2 hW0 hW
      exact hWn (2*E + a0 - b) (by omega) (by omega) (by omega)
    · -- the coverer owns the rank-(i+1) pair ending at p + D, so it is the class at p + 2E
      have u := (hparA U (b - a0) (by omega)).1 (by omega)
        (by rwa [show b - a0 + 2^(j+3) - 2^(i+1) = b + (2^(j+3) - 2*E - a0) by omega])
      have hUM := rt1h_own (j+3) x hexact (i+1) (by omega) U (p + ((2^(i+1) : ℕ) : ℤ))
        (b - a0) (b + (2^(j+3) - 2*E - a0)) 0 (2^(j+3) - 2^(i+1))
        (by omega) (by omega) (by omega) (by omega) (by omega) u hu2
        (hzero _) hM
      have hba : b = a0 := by omega
      rw [hUM, hba] at hu1
      exact hu1
  have hK : (2:ℕ)^(j+1) = 2*2^j := by ring
  have hH : (2:ℕ)^(j+2) = 2*2^(j+1) := by ring
  have hD : (2:ℕ)^(j+3) = 4*2^(j+1) := by ring
  have hW := cycle_power_dyadic_tight_class_parent (j+3) (j+1+1) (by omega) (by omega)
    (x (p+(r:ℤ))) (htight _) (2^(j+2)-r) (by omega)
  simp only [Nat.add_sub_cancel] at hW
  have hu := upper j le_rfl (p+(r:ℤ)) (2^(j+2)-r) (by omega) (by omega) hT
    (hW.2 (by omega) hT) (by intro s hs hs' he; omega) hch.2 hch.1
  let R := p + ((2^(j+1) : ℕ) : ℤ)
  have par := fun b hb => cycle_power_dyadic_tight_class_parent (j+3) (j+1)
    (by omega) (by omega) (x R) (htight _) b hb
  simp only [Nat.add_sub_cancel] at par
  have corners (l : ℕ) (_hl : 1 ≤ l) (hle : l ≤ j+1) : x R (2^(j+3)-2^l) = true := by
    by_cases he : l = j+1
    · rw [he]; exact hch.2
    have hle' : 2^l ≤ 2^j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hl0 : 0 < 2^l := by positivity
    have h := (par (2^(j+1)-2^l) (by omega)).2 (by omega)
      (hu _ (by omega) (by omega))
    rwa [show 2^(j+1)-2^l+2^(j+3)-2^(j+1) = 2^(j+3)-2^l by omega] at h
  intro a ha
  by_cases al : a < 2^j
  · have high := cycle_power_dyadic_high_corners_imp_final_segment (j+3) x htight hexact hcover
      R (j+1) (by omega) corners (2^(j+1)-1-a) (by omega)
    exact (par a ha).1 al (by
      rwa [show a+2^(j+3)-2^(j+1) = 2^(j+3)-1-(2^(j+1)-1-a) by omega])
  · exact hu a (by omega) ha
