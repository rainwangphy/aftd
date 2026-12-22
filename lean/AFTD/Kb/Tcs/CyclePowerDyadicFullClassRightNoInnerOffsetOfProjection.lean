import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassRightNoEighthShiftOfProjection
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassLeastShiftEarlierOwner
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTranslatedEndgame
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassMovingCoverConclusion
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter
import AFTD.Kb.Tcs.C

/-!
# cycle_power_dyadic_full_class_right_no_inner_offset_of_projection

Topic: combinatorics   Node: 1e384f4a0b8a

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper for the cycle-power equivalence covering problem, in the integer class model with no count or periodicity hypothesis.

Consider tight integer Boolean class models with exact dyadic ownership and full ordinary pair coverage. Write G = 2^j and consider a model of width 8G with origin p for the relative coordinates. Assume at exponent n+3 for n ≥ 1 with n < j that every class meeting the middle half in any such model contains both full outer quarters or is the island comprising the two outer eighths and central quarter. If the class at p is full, then for 1 ≤ r < 2G the class at p+r contains no offset in [3G,4G).
-/

theorem cycle_power_dyadic_full_class_right_no_shift_of_projection (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (ih : ∀ n : ℕ, 1 ≤ n → n < j → ∀ y : ℤ → ℕ → Bool,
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
    (hfull : ∀ b < 2^(j+3), x p b = true)
    (t r : ℕ) (hr : t < r) (hr' : r < 2^(j+1)) :
    x (p+(r:ℤ)) (2^(j+2)+t-r) = false := by
  induction t using Nat.strong_induction_on generalizing r with
  | h t early =>
    by_cases hsmall : t ≤ 2^j
    · exact cycle_power_dyadic_full_class_right_no_eighth_shift_of_projection j x htight hexact
        hcover p ih hfull t hsmall r hr hr'
    cases hT : x (p+(r:ℤ)) (2^(j+2)+t-r)
    · rfl
    exfalso
    let G := 2^j
    have hG : G = 2^j := rfl
    have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
    have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
    have hg : 2 ≤ G := by omega
    rw [eH] at hT
    have hmin : ∀ e s : ℕ, e < t → e < s → s < 2*G → x (p+(s:ℤ)) (4*G+e-s) = false := by
      intro v s hv hs hs'
      rw [← eH]
      exact early v hv s hs (by omega)
    obtain ⟨b,hble,hblt,b4,b8⟩ := cycle_power_dyadic_full_class_least_shift_earlier_owner j x htight
      hexact hcover p (fun n hn he => ih n hn (by omega)) G hG hg t r (by omega) (by omega)
      hr (by omega) hfull hmin hT
    let P := p+(t:ℤ)
    have hf : ∀ a < 2^(j+3), x (P-(t:ℤ)) a = true := by simpa [P] using hfull
    have T : x (P+((r-t:ℕ):ℤ)) (2^(j+2)-(r-t)) = true := by
      rw [show P+((r-t:ℕ):ℤ) = p+(r:ℤ) by unfold P; omega,
        show 2^(j+2)-(r-t)=4*G+t-r by omega]
      exact hT
    have finish := cycle_power_dyadic_full_class_translated_endgame j x htight hexact hcover
      P t (by omega) hf (r-t) (by omega) (by omega) T
    let q := t-1
    have eqq : q+1=t := by unfold q; omega
    let A := p+(q:ℤ)
    have hf' : ∀ a < 2^(j+3), x (A-(q:ℤ)) a = true := by simpa [A] using hfull
    have h4 : x (A+((b-q:ℕ):ℤ)) (4*G-(b-q)) = true := by
      rw [show A+((b-q:ℕ):ℤ) = p+(b:ℤ) by unfold A; omega,
        show 4*G-(b-q)=4*G+t-1-b by omega]
      exact b4
    have hT' : x (A+((r-q:ℕ):ℤ)) (4*G+1-(r-q)) = true := by
      rw [show A+((r-q:ℕ):ℤ) = p+(r:ℤ) by unfold A; omega,
        show 4*G+1-(r-q)=4*G+t-r by omega]
      exact hT
    obtain ⟨no,cor⟩ := cycle_power_dyadic_full_class_moving_cover_conclusion j x htight hexact
      hcover A G hG hg q (b-q) (r-q) (by omega) (by omega) (by omega) (by omega)
      (by omega) hf' h4 (fun n hn he => ih n hn (by omega)) hT'
    apply finish
    · rw [show P+((2^(j+1):ℕ):ℤ)=A+((2*G+1:ℕ):ℤ) by unfold P A; omega,eH]
      exact no
    · rw [show P+((2^(j+2):ℕ):ℤ)=A+((4*G+1:ℕ):ℤ) by unfold P A; omega]
      exact cor

theorem cycle_power_dyadic_full_class_right_no_inner_offset_of_projection (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (ih : ∀ n : ℕ, 1 ≤ n → n < j → ∀ y : ℤ → ℕ → Bool,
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
    (hfull : ∀ b < 2^(j+3), x p b = true)
    (r a : ℕ) (hr1 : 1 ≤ r) (hr : r < 2^(j+1)) (ha1 : 3*2^j ≤ a) (ha2 : a < 4*2^j) :
    x (p + (r : ℤ)) a = false := by
  have eQ : (2:ℕ)^(j+1)=2*2^j := by ring
  have eH : (2:ℕ)^(j+2)=4*2^j := by ring
  have eD : (2:ℕ)^(j+3)=8*2^j := by ring
  by_cases h : 4*2^j ≤ a+r
  · have z := cycle_power_dyadic_full_class_right_no_shift_of_projection j x htight hexact
      hcover p ih hfull (a+r-4*2^j) r (by omega) hr
    rwa [show 2^(j+2)+(a+r-4*2^j)-r=a by omega] at z
  cases eq : x (p+(r:ℤ)) a
  · rfl
  exfalso
  have w := (cycle_power_dyadic_tight_class_parent (j+3) (j+2) (by omega)
    (by omega) _ (htight _) a (by omega)).2 (by change 2^(j+1) ≤ _; omega) eq
  have := rt1h_own (j+3) x hexact (j+2) (by omega) (p+(r:ℤ)) p a _
    (a+r) (a+r+4*2^j) (by omega) (by omega) rfl (by omega) (by omega)
    eq w (hfull _ (by omega)) (hfull _ (by omega))
  omega
