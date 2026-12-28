import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergPacketIff
import AFTD.Kb.Tcs.AlternatingTverbergInsertionIff
import AFTD.Kb.Tcs.AlternatingTverbergThresholdMem
import AFTD.Kb.Tcs.IsOrderTypeHomogeneousMomentCurve
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.Tcs.MomentCurve
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness
import AFTD.Kb.Tcs.AlternatingTverbergAssignment

/-!
# alternating_tverberg_packet_criterion

Topic: combinatorics   Node: 3ecf4ed6d6f2

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

Exact tolerance increments for every tolerance are equivalent to realizing a zero-tolerance failure of extremal length by a separated nondecreasing assignment with r−1 consecutive labels on one point of an ambient homogeneous sequence.
-/

set_option maxHeartbeats 2800000

/-- Exact tolerance increments for every tolerance are equivalent to realizing a zero-tolerance failure of extremal length by a separated nondecreasing assignment with r−1 consecutive labels on one point of an ambient homogeneous sequence. -/
theorem alternating_tverberg_packet_criterion {d r : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r) :
    (∀ t, alternating_tverberg_number d r t = alternating_tverberg_number d r 0 + r*t) ↔
      ∃ (m : ℕ) (p : Fin m → Fin d → ℝ)
        (g : Fin (alternating_tverberg_number d r 0 - 1) → Fin m) (a : ℕ) (site : Fin m),
        d+1 ≤ m ∧ is_order_type_homogeneous d m p ∧ alternating_tverberg_assignment r p g ∧
        a+(r-1) ≤ alternating_tverberg_number d r 0 - 1 ∧
        ∀ k : Fin (alternating_tverberg_number d r 0 - 1),
          a ≤ k.val → k.val < a+(r-1) → g k = site := by
  let M := alternating_tverberg_number d r 0
  have hm : r ≤ M := by
    by_contra! bad
    obtain ⟨x,hx⟩ := alternating_tverberg_threshold_mem (d := d) hr 0 (moment_curve d M)
      (is_order_type_homogeneous_moment_curve d M) ∅ (by simp)
    let c : Fin r := ⟨M,bad⟩
    have hi : {k : Fin M | k.val % r = c.val ∧ k ∉ (∅ : Finset (Fin M))} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun k hk => ?_
      have hv : k.val % r = M := hk.1
      rw [Nat.mod_eq_of_lt (k.isLt.trans bad)] at hv
      exact k.isLt.ne hv
    have hh : x ∈ convexHull ℝ (moment_curve d M ''
        {k : Fin M | k.val % r = c.val ∧ k ∉ (∅ : Finset (Fin M))}) := Set.mem_iInter.mp hx c
    rw [hi, Set.image_empty, convexHull_empty] at hh
    exact hh
  exact (alternating_tverberg_insertion_iff hd hr).trans
    (alternating_tverberg_packet_iff hr (Nat.sub_le_sub_right hm 1))
