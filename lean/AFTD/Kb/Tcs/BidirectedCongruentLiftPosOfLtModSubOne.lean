import AFTD.Prelude

/-!
# bidirected_congruent_lift_pos_of_lt_mod_sub_one

Topic: graphs   Node: e1530d5df0b8

Provenance: helper lemma. step towards prescribed_signed_flow_lift_sharp_bound_at_connectivity

For any natural numbers q and B with B < q - 1, and any integer x such that q divides x - 1 and |x| ≤ B, x is strictly positive.
-/

/-- Any integer congruent to 1 modulo q with absolute value at most B must be strictly positive whenever B < q - 1. -/
theorem bidirected_congruent_lift_pos_of_lt_mod_sub_one (q B : ℕ) (x : ℤ)
    (hB : B < q - 1) (hcong : (q : ℤ) ∣ x - 1) (hbound : |x| ≤ (B : ℤ)) :
    0 < x := by
  by_contra! hn
  have hd : (q : ℤ) ∣ 1 - x := dvd_sub_comm.mpr hcong
  have := Int.le_of_dvd (by omega : 0 < 1 - x) hd
  have := (abs_le.mp hbound).1
  omega
