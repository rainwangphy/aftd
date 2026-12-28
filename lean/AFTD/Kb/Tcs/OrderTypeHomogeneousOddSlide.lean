import AFTD.Prelude
import AFTD.Kb.Tcs.OrderTypeHomogeneousSmoothing
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# order_type_homogeneous_odd_slide

Topic: combinatorics   Node: cfd782ec33d6

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

In odd dimension either extreme point of an order-type homogeneous sequence can move arbitrarily far along the ray pointing away from the opposite endpoint, preserving order type.
-/

set_option maxHeartbeats 2800000
open OrderedSmoothing

/-- In odd dimension either extreme point of an order-type homogeneous sequence can move arbitrarily far along the ray pointing away from the opposite endpoint, preserving order type. -/
theorem order_type_homogeneous_odd_slide {d n : ℕ} (hd : Odd d)
    (p : Fin (n+1) → Fin d → ℝ) (hp : is_order_type_homogeneous d (n+1) p)
    (a b : Fin (n+1)) (hab : (a=0 ∧ b=Fin.last n) ∨ (a=Fin.last n ∧ b=0))
    (u : ℝ) (hu : u ≤ 0) :
    is_order_type_homogeneous d (n+1) (OrderedSmoothing.slide p a b u) := by
  have hor : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ f, StrictMono f → 0 < minor s p f := by
    rcases hp with hp|hp
    · refine ⟨1, .inl rfl, fun f hf => ?_⟩
      rw [minor,one_mul]
      exact hp (OrderEmbedding.ofStrictMono f hf)
    · refine ⟨-1, .inr rfl, fun f hf => ?_⟩
      rw [minor,neg_one_mul,neg_pos]
      exact hp (OrderEmbedding.ofStrictMono f hf)
  obtain ⟨s, hs, pos⟩ := hor
  have flip (g : Fin (d+1) → Fin (n+1)) :
      minor s p (g ∘ finRotate (d+1)) = -minor s p g := by
    have e : liftMatrix p (g ∘ finRotate (d+1)) =
        (liftMatrix p g).submatrix id (finRotate (d+1)) := rfl
    rw [minor,e,Matrix.det_permute',sign_finRotate,Nat.add_sub_cancel,hd.neg_one_pow]
    simp [minor]
  have rot (i : Fin d) : finRotate (d+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  have all (f : Fin (d+1) → Fin (n+1)) (hf : StrictMono f) :
      0 < minor s (slide p a b u) f := by
    rw [sliding s p a b u f hf]
    by_cases hit : ∃ i, f i = a
    swap
    · push Not at hit
      simp only [if_neg (hit _)]
      linarith [pos f hf]
    apply add_pos_of_pos_of_nonneg (mul_pos (by linarith) (pos f hf))
    apply mul_nonneg_of_nonpos_of_nonpos hu
    obtain ⟨i,hi⟩ := hit
    rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have eq : f 0 = 0 := le_antisymm ((hf.monotone (Fin.zero_le i)).trans_eq hi) (Fin.zero_le _)
      let g (j) := if f j = 0 then Fin.last n else f j
      suffices h : 0 ≤ minor s p (g ∘ finRotate (d+1)) by
        rw [flip,neg_nonneg] at h
        exact h
      apply weak (fun w hw => (pos w hw).le)
      intro j k hjk
      cases k using Fin.lastCases with
      | last =>
        simp [Function.comp,g,eq]
        exact Fin.le_last _
      | cast k =>
        cases j using Fin.lastCases with
        | last => exact False.elim ((Fin.castSucc_lt_last k).not_ge hjk)
        | cast j =>
          have aux (l : Fin d) : f l.succ ≠ 0 :=
            eq ▸ hf.injective.ne (by simp : l.succ ≠ (0 : Fin (d+1)))
          simp only [Function.comp_apply,rot,g,if_neg (aux _)]
          exact hf.monotone (by simpa using hjk)
    · have eq : f (Fin.last d) = Fin.last n :=
        le_antisymm (Fin.le_last _) (hi.symm.trans_le (hf.monotone (Fin.le_last i)))
      let g : Fin (d+1) → Fin (n+1) := Fin.cons 0 (fun j => f j.castSucc)
      have hm : Monotone g := by
        intro j k hjk
        cases j using Fin.cases with
        | zero => simp [g]
        | succ j =>
          cases k using Fin.cases with
          | zero => exact False.elim ((Fin.succ_pos j).not_ge hjk)
          | succ k =>
            simp only [g,Fin.cons_succ]
            exact hf.monotone (by simpa using hjk)
      have heq : (fun j => if f j = Fin.last n then (0 : Fin (n+1)) else f j) =
          g ∘ finRotate (d+1) := by
        funext j
        cases j using Fin.lastCases with
        | last => simp [eq,g]
        | cast j =>
          have h : f j.castSucc ≠ Fin.last n :=
            ne_of_lt ((hf (Fin.castSucc_lt_last j)).trans_le (Fin.le_last _))
          simp [h,rot,g]
      rw [heq,flip,neg_nonpos]
      exact weak (fun w hw => (pos w hw).le) g hm
  rcases hs with rfl|rfl
  · left
    intro f
    have h := all f f.strictMono
    rw [minor,one_mul] at h
    exact h
  · right
    intro f
    have h := all f f.strictMono
    rw [minor,neg_one_mul,neg_pos] at h
    exact h
