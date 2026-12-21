import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassRightNoSubEighthShiftsOfProjection

/-!
# cycle_power_dyadic_full_class_right_no_sub_eighth_shifts_small

Topic: combinatorics   Node: 6490e71e8920

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper toward cycle_power_dyadic_full_class_right_no_inner_offset in the count-free integer model.

Write G = 2^j, E = G/2 and D = 8G. In a tight integer Boolean class model with exact dyadic ownership and ordinary pair coverage, let p be a full root. Suppose j ≤ 3. Then for every 0 ≤ t < G and t < r < 2G, the class rooted at p+r misses the vertex p+4G+t.
-/

theorem cycle_power_dyadic_full_class_right_no_sub_eighth_shifts_small (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (hj : j ≤ 3)
    (hfull : ∀ b < 2^(j+3), x p b = true)
    (t : ℕ) (ht : t < 2^j) (r : ℕ) (hr : t < r) (hr' : r < 2^(j+1)) :
    x (p+(r:ℤ)) (2^(j+2)+t-r) = false := by
  exact cycle_power_dyadic_full_class_right_no_sub_eighth_shifts_of_projection j x htight hexact hcover p
    (fun n hn heq => by omega) hfull t ht r hr hr'
