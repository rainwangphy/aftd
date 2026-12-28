import AFTD.Prelude
import AFTD.Kb.Tcs.OrderTypeHomogeneousNoAlternation
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# order_type_homogeneous_after_pass

Topic: combinatorics   Node: bd073856ec4a

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

If a strict affine threshold holds on the first point of an order-type homogeneous sequence in positive dimension d, there is no alternating subsequence of length d+1 beginning with failure.
-/

set_option maxHeartbeats 1600000

/-- If a strict affine threshold holds on the first point of an order-type homogeneous sequence in positive dimension d, there is no alternating subsequence of length d+1 beginning with failure. -/
theorem order_type_homogeneous_after_pass {d n : ℕ} (hd : 1 ≤ d) (hn : 0 < n)
    (p : Fin n → Fin d → ℝ) (hp : is_order_type_homogeneous d n p)
    (L : (Fin d → ℝ) →L[ℝ] ℝ) (b : ℝ) (h0 : b < L (p ⟨0,hn⟩)) :
    ¬ ∃ f : Fin (d-1+2) ↪o Fin n, ∀ j, b < L (p (f j)) ↔ j.val % 2 = 1 := by
  classical
  cases d with
  | zero => omega
  | succ d =>
    rintro ⟨f,hf⟩
    let z : Fin n := ⟨0,hn⟩
    let S := Finset.univ.filter fun k => b < L (p k)
    obtain ⟨a,ha,hmin⟩ := S.exists_min_image (fun k => L (p k))
      ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩⟩
    have ha' := (Finset.mem_filter.mp ha).2
    have inv (k) : -L (p a) < (-L) (p k) ↔ ¬ b < L (p k) := by
      rw [neg_apply,neg_lt_neg_iff]
      constructor
      · exact fun h h' => not_le.mpr h (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩))
      · exact fun h => lt_of_le_of_lt (le_of_not_gt h) ha'
    have hlt : z < f 0 := by
      refine lt_of_le_of_ne (show z ≤ f 0 from Nat.zero_le _) ?_
      intro h
      have h' := (hf 0).mp (show b < L (p (f 0)) from h ▸ (show b < L (p z) from h0))
      simp at h'
    let g : Fin (d+1+2) → Fin n := Fin.cons z f
    have hg : StrictMono g := Fin.strictMono_cons.mpr
      ⟨fun j => hlt.trans_le (f.monotone (Fin.zero_le j)),f.strictMono⟩
    apply order_type_homogeneous_no_alternation p hp (-L) (-L (p a))
    refine ⟨OrderEmbedding.ofStrictMono g hg,fun j => ?_⟩
    change -L (p a) < (-L) (p (g j)) ↔ _
    rw [inv]
    cases j using Fin.cases with
    | zero =>
      simp only [g,Fin.cons_zero, Fin.val_zero]
      have hz : b < L (p z) := h0
      simp [hz]
    | succ j =>
      simp only [g,Fin.cons_succ, hf,Fin.val_succ]
      omega
