import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassRightNearHalfNoTopLow
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTranslatedEndgame
import AFTD.Kb.Tcs.CyclePowerDyadicFirstQuarterOfProjectedCorner
import AFTD.Kb.Tcs.CyclePowerDyadicHalfClassNoLastLowOfPair
import AFTD.Kb.Tcs.CyclePowerDyadicFarClassLowCornersOfFirstBlock

/-!
# cycle_power_dyadic_full_class_least_shift_earlier_owner

Topic: combinatorics   Node: 53db416d070d

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper for the cycle-power equivalence covering problem, in the integer class model with no count or periodicity hypothesis.

Consider tight integer Boolean class models with exact dyadic ownership and full ordinary pair coverage. Let G = 2^j. Assume at exponent n+3 for all n ≥ 1 with n+1 = j that every class meeting the middle half in every such model has full outer quarters or is the island consisting of the two outer eighths and the central quarter. Let G ≥ 2 and suppose the class at p is full in a model of width 8G. Suppose 1 ≤ t < 2G is the first shift, including zero among the earlier shifts, for which some p+r with t < r < 2G contains p+4G+t. Then a class at p+b with 2G ≤ b < 2G+t covers p+4G+t−1 and p+8G+t.
-/

theorem cycle_power_dyadic_full_class_least_shift_earlier_owner (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (ih : ∀ n : ℕ, 1 ≤ n → n+1=j → ∀ y : ℤ → ℕ → Bool,
      (∀ p, cycle_power_dyadic_class_weight (n+3) (y p) =
        (Finset.range (2^(n+3))).sum (fun a => (y p a).toNat)) →
      (∀ l < n+3, ∀ v : ℤ, (Finset.range (2^l)).sum (fun a =>
        (y (v-(a : ℤ)) a && y (v-(a : ℤ)) (a+2^(n+3)-2^l)).toNat) = 1) →
      (∀ d : ℕ, 1 ≤ d → d < 2^(n+3) → ∀ v : ℤ,
        ∃ a : ℕ, a < 2^(n+3)-d ∧ y (v-(a : ℤ)) a = true ∧ y (v-(a : ℤ)) (a+d) = true) →
      ∀ (q : ℤ) (a : ℕ), 2^(n+1) ≤ a → a < 3*2^(n+1) → y q a = true →
        (∀ c < 2^(n+1), y q c = true ∧ y q (c+3*2^(n+1)) = true) ∨
        (∀ b < 2^(n+3), y q b = (decide (b < 2^n) ||
          (decide (3*2^n ≤ b) && decide (b < 5*2^n)) || decide (7*2^n ≤ b))))
    (G : ℕ) (hG : G = 2^j) (hg : 2 ≤ G)
    (t r : ℕ) (ht : 1 ≤ t) (ht' : t < 2*G) (hr : t < r) (hr' : r < 2*G)
    (hfull : ∀ b < 2^(j+3), x p b = true)
    (hmin : ∀ e s : ℕ, e < t → e < s → s < 2*G → x (p+(s:ℤ)) (4*G+e-s) = false)
    (hT : x (p+(r:ℤ)) (4*G+t-r) = true) :
    ∃ b : ℕ, 2*G ≤ b ∧ b < 2*G+t ∧ x (p+(b:ℤ)) (4*G+t-1-b) = true ∧
        x (p+(b:ℤ)) (8*G+t-b) = true := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
  obtain ⟨cov,last,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,oH⟩ := sc (4*G) (by omega)
  obtain ⟨lQ,hQ,oQ⟩ := sc (2*G) (by omega)
  obtain ⟨lG,hL,oG⟩ := sc G (by omega)
  have hu : r ≤ G+t := by
    by_contra! h
    have no := cycle_power_dyadic_full_class_right_near_half_no_top_low j x htight hexact
      hcover p hfull r t (by omega) (by omega)
    rw [show 2^(j+2)-r+t=4*G+t-r by omega] at no
    exact Bool.false_ne_true (no.symm.trans hT)
  have T8 := hH r (4*G+t) (8*G+t) (by omega) (by omega) (by omega) (by omega) hT
  obtain ⟨b,hb,hb',b4,b8⟩ := cov (4*G+t-1) (8*G+t) (by omega) (by omega) (by omega)
  have hble : 2*G ≤ b := by
    by_contra! h
    have no := hmin (t-1) b (by omega) (by omega) h
    rw [show 4*G+(t-1)-b=4*G+t-1-b by omega] at no
    exact Bool.false_ne_true (no.symm.trans b4)
  have hblt : b ≤ 2*G+t := by
    by_contra! h
    have y := lH b (4*G+t) (8*G+t) (by omega) (by omega) (by omega) (by omega) b8
    have := oH b r (4*G+t) (8*G+t) (by omega) (by omega) (by omega) (by omega)
      (by omega) y b8 hT T8
    omega
  let P := p+(t:ℤ)
  have hf : ∀ a < 2^(j+3), x (P-(t:ℤ)) a = true := by simpa [P] using hfull
  have T : x (P+((r-t:ℕ):ℤ)) (2^(j+2)-(r-t)) = true := by
    rw [show P+((r-t:ℕ):ℤ) = p+(r:ℤ) by unfold P; omega,
      show 2^(j+2)-(r-t)=4*G+t-r by omega]
    exact hT
  have finish := cycle_power_dyadic_full_class_translated_endgame j x htight hexact hcover
    P t (by omega) hf (r-t) (by omega) (by omega) T
  by_cases he : b = 2*G+t
  · exfalso
    have eq : P+((2^(j+1):ℕ):ℤ) = p+(b:ℤ) := by unfold P; omega
    have hch : x (P+((2^(j+1):ℕ):ℤ)) (2^(j+1)-1) = true ∧
        x (P+((2^(j+1):ℕ):ℤ)) (2^(j+3)-2^(j+1)) = true := by
      rw [eq,show 2^(j+1)-1=4*G+t-1-b by omega,show 2^(j+3)-2^(j+1)=8*G+t-b by omega]
      exact ⟨b4,b8⟩
    have block : ∀ a < 2^(j+1), x (P+((2^(j+1):ℕ):ℤ)) a = true := by
      have hj : 1 ≤ j := by
        by_contra! hn
        rw [show j=0 by omega] at hG
        norm_num at hG
        omega
      exact cycle_power_dyadic_first_quarter_of_projected_corner j x htight hexact hcover ih hj _ hch.1
    exact finish (cycle_power_dyadic_half_class_no_last_low_of_pair j x htight hexact hcover
      P (r-t) (by omega) (by omega) hch T)
      (cycle_power_dyadic_far_class_low_corners_of_first_block j x htight hexact hcover
        P (r-t) (by omega) (by omega) block T)
  exact ⟨b,hble,by omega,b4,b8⟩
