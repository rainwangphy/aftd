import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassRightNoInnerOffsetOfProjection

/-!
# cycle_power_dyadic_full_class_right_no_inner_offset_small

Topic: combinatorics   Node: 2948dd6489d6

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper for the cycle-power equivalence covering problem, in the integer class model with no count or periodicity hypothesis.

Consider tight integer Boolean class models with exact dyadic ownership and full ordinary pair coverage. Write G = 2^j and consider a model of width 8G with origin p for the relative coordinates. If j ≤ 1 and the class at p is full, then for 1 ≤ r < 2G the class at p+r contains no offset in [3G,4G).
-/

theorem cycle_power_dyadic_full_class_right_no_inner_offset_small (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (hj : j ≤ 1)
    (hfull : ∀ b < 2^(j+3), x p b = true)
    (r a : ℕ) (hr1 : 1 ≤ r) (hr : r < 2^(j+1)) (ha1 : 3*2^j ≤ a) (ha2 : a < 4*2^j) :
    x (p + (r : ℤ)) a = false := by
  exact cycle_power_dyadic_full_class_right_no_inner_offset_of_projection j x htight hexact
    hcover p (fun n hn he => by omega) hfull r a hr1 hr ha1 ha2
