import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassRightNoHalfVertex
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassLeastShiftEdge

/-!
# cycle_power_dyadic_full_class_right_no_early_shifts

Topic: combinatorics   Node: 032f864eef68

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper toward cycle_power_dyadic_full_class_right_no_inner_offset in the count-free integer model.

Write G = 2^j, Q = 2G, H = 4G and D = 8G. In a tight integer Boolean class model with exact dyadic ownership and ordinary pair coverage, suppose the class at p is full. For every natural t with 2t < G and t < r < Q, the class rooted at p+r does not contain the vertex p+H+t. This excludes an initial interval of shifts uniformly in the exponent, without a vertex-count assumption.
-/

theorem cycle_power_dyadic_full_class_right_no_early_shifts (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (hfull : ∀ b < 2^(j+3), x p b = true)
    (t : ℕ) (ht : 2*t < 2^j) (r : ℕ) (hr : t < r) (hr' : r < 2^(j+1)) :
    x (p+(r:ℤ)) (2^(j+2)+t-r) = false := by
  have eQ : (2:ℕ)^(j+1) = 2*2^j := by ring
  have eH : (2:ℕ)^(j+2) = 4*2^j := by ring
  induction t using Nat.strong_induction_on generalizing r with
  | h t ih =>
    by_cases he : t = 0
    · rw [he,Nat.add_zero]
      exact cycle_power_dyadic_full_class_right_no_half_vertex j x htight hexact hcover
        p hfull r (by omega) hr'
    cases h : x (p+(r:ℤ)) (2^(j+2)+t-r)
    · rfl
    exfalso
    rw [eH] at h
    have hmin : ∀ e s : ℕ, e < t → e < s → s < 2*2^j → x (p+(s:ℤ)) (4*2^j+e-s) = false := by
      intro e s he' hes hs
      rw [← eH]
      exact ih e he' (by omega) s hes (by omega)
    have hh := cycle_power_dyadic_full_class_least_shift_edge j x htight hexact hcover p
      (2^j) rfl (by omega) t r (by omega) (by omega) hr (by omega) hfull hmin h
    omega
