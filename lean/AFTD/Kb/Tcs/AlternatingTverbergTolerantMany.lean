import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.MomentCurve
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# alternating_tverberg_tolerant_many

Topic: combinatorics   Node: d936a8d2f26b

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment and the order-type homogeneous insertion argument.

A length guaranteeing tolerance t for r ≥ 2 alternating classes must be strictly larger than tr.
-/

set_option maxHeartbeats 1200000

/-- A length guaranteeing tolerance t for r ≥ 2 alternating classes must be strictly larger than tr. -/
theorem alternating_tverberg_tolerant_many {d r t n : ℕ} (hr : 2 ≤ r)
    (h : alternating_tverberg_tolerant d r t n) : t*r < n := by
  have hcurve : is_order_type_homogeneous d n (moment_curve d n) := by
    left
    intro f
    let v : Fin (d+1) → ℝ := fun j => ((f j).val : ℝ)
    have hmat : (fun i j => Matrix.vecCons (1 : ℝ) (moment_curve d n (f j)) i) =
        (Matrix.vandermonde v).transpose := by
      ext i j
      cases i using Fin.cases with
      | zero => simp [Matrix.vandermonde_apply]
      | succ i => simp [Matrix.vandermonde_apply, moment_curve, v]
    rw [hmat, Matrix.det_transpose, Matrix.det_vandermonde]
    refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => sub_pos.mpr ?_
    have hlt : (f i).val < (f j).val := f.strictMono (Finset.mem_Ioi.mp hj)
    dsimp [v]
    exact_mod_cast hlt
  by_contra! hle
  let i : Fin r := ⟨r-1, by omega⟩
  let Y := Finset.univ.filter fun k : Fin n => k.val % r = i.val
  have hY : Y.card ≤ t := by
    rw [← Finset.card_range t]
    apply Finset.card_le_card_of_injOn (fun k : Fin n => k.val / r)
    · intro k _
      exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mpr
        (lt_of_lt_of_le k.isLt hle))
    · intro j hj k hk he
      have hj' : j.val % r = i.val := (Finset.mem_filter.mp hj).2
      have hk' : k.val % r = i.val := (Finset.mem_filter.mp hk).2
      apply Fin.ext
      change j.val / r = k.val / r at he
      rw [← Nat.mod_add_div j.val r, ← Nat.mod_add_div k.val r, hj', hk', he]
  obtain ⟨x, hx⟩ := h _ hcurve Y hY
  have hxi := Set.mem_iInter.mp hx i
  have hempty : {k : Fin n | k.val % r = i.val ∧ k ∉ Y} = ∅ := by
    exact Set.eq_empty_iff_forall_notMem.mpr fun k hk =>
      hk.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩)
  rw [hempty, Set.image_empty, convexHull_empty] at hxi
  exact hxi
