import AFTD.Prelude
import AFTD.Kb.Tcs.SequentialCalibrationError

/-!
# sequential_calibration_signed_score

Topic: online_algorithms   Node: ac08f38190b6

Provenance: helper lemma. Supporting lemma for OP-3720, sequential calibration model of arXiv:2612.20611 Sections 2 and 6 using rational reports and private bits.

For any rational forecast history H and real weights u on the rationals with absolute value at most one, the sum over rounds of the weight at the forecast times the signed residual is at most the calibration error.
-/

theorem sequential_calibration_signed_score (H : List (ℚ × Bool))
    (u : ℚ → ℝ) (hu : ∀ q, |u q| ≤ 1) :
    (H.map (fun z => u z.1 * ((if z.2 then (1:ℝ) else 0) - (z.1:ℝ)))).sum ≤
      sequential_calibration_error H := by
  let R (L : List (ℚ × Bool)) (q : ℚ) :=
    (L.map (fun z => if z.1 = q then (if z.2 then (1:ℝ) else 0) - (q:ℝ) else 0)).sum
  let G := (H.map Prod.fst).toFinset
  have eq (L : List (ℚ × Bool)) (hL : ∀ z ∈ L, z.1 ∈ G) :
      (L.map (fun z => u z.1 * ((if z.2 then (1:ℝ) else 0) - (z.1:ℝ)))).sum =
        ∑ q ∈ G, u q * R L q := by
    induction L with
    | nil => simp [R]
    | cons z L ih =>
      have zm := hL z (by simp)
      have tl := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))
      have r (q) : u q * R (z::L) q =
          (if z.1 = q then u q * ((if z.2 then (1:ℝ) else 0) - (q:ℝ)) else 0) + u q * R L q := by
        simp [R,mul_add,mul_ite]
      simp only [List.map_cons,List.sum_cons,tl,r,Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos zm]
  rw [eq H (fun z hz => List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩))]
  change (∑ q ∈ G, u q * R H q) ≤ ∑ q ∈ G, |R H q|
  apply Finset.sum_le_sum
  intro q _
  calc
    _ ≤ |u q * R H q| := le_abs_self _
    _ = |u q| * |R H q| := abs_mul _ _
    _ ≤ 1 * |R H q| := mul_le_mul_of_nonneg_right (hu q) (abs_nonneg _)
    _ = _ := one_mul _
