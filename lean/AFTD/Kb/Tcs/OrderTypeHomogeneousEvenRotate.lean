import AFTD.Prelude
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# order_type_homogeneous_even_rotate

Topic: combinatorics   Node: 282bb0e7126d

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

A one-place cyclic rotation of an order-type homogeneous sequence of positive length preserves order-type homogeneity in even dimension.
-/

set_option maxHeartbeats 1600000

/-- A one-place cyclic rotation of an order-type homogeneous sequence of positive length preserves order-type homogeneity in even dimension. -/
theorem order_type_homogeneous_even_rotate {d n : ℕ} (hd : Even d)
    (p : Fin (n+1) → Fin d → ℝ) (hp : is_order_type_homogeneous d (n+1) p) :
    is_order_type_homogeneous d (n+1) (p ∘ finRotate (n+1)) := by
  let V (u : Fin (d+1) → Fin (n+1)) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
    fun i j => Matrix.vecCons (1 : ℝ) (p (u j)) i
  have h (f : Fin (d+1) ↪o Fin (n+1)) :
      ∃ g : Fin (d+1) ↪o Fin (n+1), (V (finRotate (n+1) ∘ f)).det = (V g).det := by
    let w : Fin (d+1) → Fin (n+1) := finRotate (n+1) ∘ f
    have hv (j) (hj : f j ≠ Fin.last n) : (w j).val = (f j).val + 1 :=
      coe_finRotate_of_ne_last hj
    have hlt (i j) (hi : i < j) : f i ≠ Fin.last n :=
      ne_of_lt ((f.strictMono hi).trans_le (Fin.le_last _))
    by_cases hf : f (Fin.last d) = Fin.last n
    · let u : Fin (d+1) → Fin (n+1) := Fin.cons 0 (fun i : Fin d => w i.castSucc)
      have hu (i : Fin d) : (u i.succ).val = (f i.castSucc).val + 1 := by
        simpa [u] using hv i.castSucc (hlt _ _ (Fin.castSucc_lt_last i))
      have hmono : StrictMono u := by
        intro i j hij
        cases j using Fin.cases with
        | zero => exact False.elim ((Fin.not_lt_zero i) hij)
        | succ j =>
          cases i using Fin.cases with
          | zero =>
            rw [Fin.lt_def, hu]
            simp [u]
          | succ i =>
            rw [Fin.lt_def, hu, hu]
            exact Nat.succ_lt_succ (f.strictMono (by simpa using hij))
      let g := OrderEmbedding.ofStrictMono u hmono
      have heq : V w = (V g).submatrix id (finRotate (d+1)) := by
        have hcomp (j : Fin (d+1)) : g (finRotate _ j) = w j := by
          cases j using Fin.lastCases with
          | last => simp [g,u,w,hf]
          | cast j =>
            have hc : finRotate _ j.castSucc = j.succ := finRotate_of_lt j.isLt
            rw [hc]
            change u j.succ = w j.castSucc
            simp [u]
        ext i j
        change Matrix.vecCons (1 : ℝ) (p (w j)) i =
          Matrix.vecCons (1 : ℝ) (p (g (finRotate _ j))) i
        rw [hcomp]
      refine ⟨g, ?_⟩
      change (V w).det = _
      rw [heq, Matrix.det_permute', sign_finRotate, Nat.add_sub_cancel,
        hd.neg_one_pow]
      simp
    · have hne (j) : f j ≠ Fin.last n := ne_of_lt
        ((f.monotone (Fin.le_last j)).trans_lt (lt_of_le_of_ne (Fin.le_last _) hf))
      have hmono : StrictMono w := by
        intro i j hij
        rw [Fin.lt_def, hv _ (hne _), hv _ (hne _)]
        exact Nat.succ_lt_succ (f.strictMono hij)
      exact ⟨OrderEmbedding.ofStrictMono w hmono,rfl⟩
  rcases hp with hp|hp
  · left
    intro f
    obtain ⟨g,hg⟩ := h f
    exact hg.symm ▸ (show 0 < (V g).det from hp g)
  · right
    intro f
    obtain ⟨g,hg⟩ := h f
    exact hg.symm ▸ (show (V g).det < 0 from hp g)
