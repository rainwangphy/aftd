import AFTD.Prelude

/-!
# unit_sub_smul_pow_eq

Topic: combinatorics   Node: e1ef6b58614a

Provenance: helper lemma. step towards constant_distance_potential_linear_programming_bound

For unit vectors u, v and positive r, the 2p-th power of ‖u − r v‖ equals (2r)^p times the p-th power of ((r+1/r)/2 − ⟨u,v⟩).
-/

/-- Converts a squared distance to a shifted power of an inner product. -/
theorem unit_sub_smul_pow_eq {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hr : 0 < r) (p : ℕ) :
    ‖u - r • v‖ ^ (2 * p) = (2 * r) ^ p * ((r + r⁻¹) / 2 - inner ℝ u v) ^ p := by
  rw [pow_mul,←mul_pow,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
    real_inner_smul_right,hu,hv]
  congr 1
  field_simp
  ring
