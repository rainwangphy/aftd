import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassRightNearHalfNoTopLow
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassRightNoShiftedPower
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassShiftedEndgame
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassShiftedExceptionNoLastLow
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassShiftedExceptionCorners
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassRightNoHalfVertex
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassShiftedFirstBlock
import AFTD.Kb.Tcs.CyclePowerDyadicHalfClassNoLastLowOfPair
import AFTD.Kb.Tcs.CyclePowerDyadicFarClassLowCornersOfFirstBlock

/-!
# cycle_power_dyadic_full_class_right_no_first_shift

Topic: combinatorics   Node: f7f37fabca35

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper for the first shifted vertex next to a full class in cycle_power_dyadic_full_class_right_no_inner_offset. Uses exact dyadic ownership and ordinary coverage without any vertex count.

Write G = 2^j, H = 4G and D = 8G. In any tight integer Boolean class model with exact ownership of dyadic pairs and full ordinary coverage, suppose the class rooted at p is full. No class at p+r with 2 ≤ r < 2G contains vertex p+H+1. This is the first shifted case of the inner offset exclusion next to a full class.
-/

theorem cycle_power_dyadic_full_class_right_no_first_shift (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (hfull : ∀ b < 2^(j+3), x p b = true)
    (r : ℕ) (hr1 : 2 ≤ r) (hr : r < 2^(j+1)) :
    x (p + (r:ℤ)) (2^(j+2) - r + 1) = false := by
  have eQ : (2:ℕ)^(j+1) = 2*2^j := by ring
  have eH : (2:ℕ)^(j+2) = 4*2^j := by ring
  have eD : (2:ℕ)^(j+3) = 8*2^j := by ring
  by_cases hz : 2^j+1 < r
  · exact cycle_power_dyadic_full_class_right_near_half_no_top_low j x htight hexact
      hcover p hfull r 1 hr hz
  have hj : 1 ≤ j := by
    by_contra! h
    have h0 : j = 0 := by omega
    rw [h0] at hr
    norm_num at hr
    omega
  have hg : 2 ≤ 2^j := Nat.one_lt_two_pow (by omega)
  by_cases he : r = 2^j+1
  · rw [show p+(r:ℤ)=p+((2^j:ℕ):ℤ)+1 by omega,show 2^(j+2)-r+1=2^(j+2)-2^j by omega]
    exact cycle_power_dyadic_full_class_right_no_shifted_power j x htight hexact hcover
      p hfull j hj le_rfl
  have hr' : r ≤ 2^j := by omega
  cases h : x (p+(r:ℤ)) (2^(j+2)-r+1)
  · rfl
  exfalso
  let u := r-1
  have hu : 1 ≤ u := by unfold u; omega
  have hu' : u ≤ 2^j := by unfold u; omega
  have hT : x (p+1+(u:ℤ)) (2^(j+2)-u) = true := by
    rw [show p+1+(u:ℤ)=p+(r:ℤ) by unfold u; omega,
      show 2^(j+2)-u=2^(j+2)-r+1 by unfold u; omega]
    exact h
  have hf : ∀ b < 2^(j+3), x (p+1-1) b = true := by simpa using hfull
  have finish := cycle_power_dyadic_full_class_shifted_endgame j x htight hexact hcover
    (p+1) hf u hu (by omega) hT
  by_cases hq : x (p + ((2^(j+1):ℕ):ℤ)) (2^(j+1)) = true
  · rw [eQ] at hq
    rw [show 2^(j+2)-r+1=4*2^j+1-r by omega] at h
    have h2 := cycle_power_dyadic_full_class_shifted_exception_no_last_low j x htight hexact
      hcover p (2^j) rfl hg hfull hq r hr1 hr' h
    have h3 := cycle_power_dyadic_full_class_shifted_exception_corners j x htight hexact
      hcover p (2^j) rfl hg hfull hq r hr1 hr' h
    apply finish
    · rw [show p+1+((2^(j+1):ℕ):ℤ)=p+((2*2^j+1:ℕ):ℤ) by omega,eH]
      exact h2
    · rw [show p+1+((2^(j+2):ℕ):ℤ)=p+((4*2^j+1:ℕ):ℤ) by omega]
      exact fun l hl hl' => h3 l hl (by omega)
  have hch : x (p+1+((2^(j+1):ℕ):ℤ)) (2^(j+1)-1) = true ∧
      x (p+1+((2^(j+1):ℕ):ℤ)) (2^(j+3)-2^(j+1)) = true := by
    obtain ⟨b,hb,h1,h2⟩ := hcover (2^(j+2)+1) (by omega) (by omega) (p+((2^(j+2):ℕ):ℤ))
    let U := p+((2^(j+2):ℕ):ℤ)-(b:ℤ)
    have own := fun (R : ℤ) (a : ℕ) ha => cycle_power_dyadic_tight_class_parent (j+3) (j+2)
      (by omega) (by omega) (x R) (htight _) a ha
    simp only [show j+2-1 = j+1 by omega] at own
    by_cases hb' : 2^(j+1) ≤ b
    · exfalso
      by_cases heq : b = 2^(j+1)
      · apply hq
        rw [show p+((2^(j+1):ℕ):ℤ)=U by unfold U; omega,← heq]
        exact h1
      have no := cycle_power_dyadic_full_class_right_no_half_vertex j x htight hexact
        hcover p hfull (2^(j+2)-b) (by omega) (by omega)
      rw [show p+((2^(j+2)-b:ℕ):ℤ)=U by unfold U; omega,
        show 2^(j+2)-(2^(j+2)-b)=b by omega] at no
      exact Bool.false_ne_true (no.symm.trans h1)
    by_cases lt : b+1 < 2^(j+1)
    · exfalso
      have w := (own U (b+1) (by omega)).1 lt (by
        rw [show b+1+2^(j+3)-2^(j+2)=b+(2^(j+2)+1) by omega]; exact h2)
      have y := (own (p+1+(u:ℤ)) (2^(j+2)-u) (by omega)).2 (by omega) hT
      have := rt1h_own (j+3) x hexact (j+2) (by omega) U (p+1+(u:ℤ)) (b+1) (b+(2^(j+2)+1))
        (2^(j+2)-u) _ (by omega) (by omega) (by omega) rfl (by unfold U; omega) w h2 hT y
      unfold U at this
      omega
    rw [show p+1+((2^(j+1):ℕ):ℤ)=U by unfold U; omega,
      show 2^(j+1)-1=b by omega,show 2^(j+3)-2^(j+1)=b+(2^(j+2)+1) by omega]
    exact ⟨h1,h2⟩
  have hbl := cycle_power_dyadic_full_class_shifted_first_block j x htight hexact hcover
    (p+1) hf u hu hu' hch hT
  exact finish (cycle_power_dyadic_half_class_no_last_low_of_pair j x htight hexact hcover
    (p+1) u hu hu' hch hT) (cycle_power_dyadic_far_class_low_corners_of_first_block j x htight
    hexact hcover (p+1) u hu hu' hbl hT)
