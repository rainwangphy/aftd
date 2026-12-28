import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergFrame
import AFTD.Kb.Tcs.OrderTypeHomogeneousWeakSmoothing
import AFTD.Kb.Tcs.AlternatingTverbergWeakTests
import AFTD.Kb.Tcs.AlternatingTverbergHalfspaceWitness
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.OrderTypeHomogeneousSmoothing
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# alternating_tverberg_frame_iff

Topic: combinatorics   Node: 6648cf4eed32

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

For n ≥ d+1 and r ≥ 2 the alternating tolerance guarantee fails at length n exactly when a rank-(d+1) certificate exists with these parameters.
-/

set_option maxHeartbeats 3000000

/-- For n ≥ d+1 and r ≥ 2 the alternating tolerance guarantee fails at length n exactly when a rank-(d+1) certificate exists with these parameters. -/
theorem alternating_tverberg_frame_iff {r d t n : ℕ} (hr : 2 ≤ r) (hn : d+1 ≤ n) :
    alternating_tverberg_frame r (d+1) t n ↔ ¬ alternating_tverberg_tolerant d r t n := by
  classical
  have bary_det (X : Fin n → Fin (d+1) → ℝ) (hX : ∀ j, ∑ i, X j i = 1) (f : Fin (d+1) → Fin n) :
      Matrix.det (fun i j => Matrix.vecCons (1 : ℝ) (fun l => X (f j) l.succ) i) =
        Matrix.det (fun i j => X (f j) i) := by
    let M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ := fun i j => X (f j) i
    have H := M.det_updateRow_sum 0 (fun _ => 1)
    rw [one_smul] at H
    have eq : M.updateRow 0 (∑ k, (1:ℝ) • M k) =
        (fun i j => Matrix.vecCons (1 : ℝ) (fun l => X (f j) l.succ) i) := by
      ext i j
      cases i using Fin.cases with
      | zero => simp [Matrix.updateRow, Function.update,Finset.sum_apply,M,hX]
      | succ i => simp [Matrix.updateRow, Function.update,M]
    rw [eq] at H
    exact H
  constructor
  · intro h
    obtain ⟨X,s,A,Y,hX,hw,hb,hs,hY,hg⟩ := h
    let p (j) (i : Fin d) := X j i.succ
    let L (l : Fin r) : (Fin d → ℝ) →L[ℝ] ℝ :=
      ∑ i : Fin d, (A l i.succ - A l 0) • ContinuousLinearMap.proj i
    have val (l) (x : Fin d → ℝ) : L l x = ∑ i : Fin d, (A l i.succ - A l 0) * x i := by
      simp [L]
    have pos (j : Fin n) (l : Fin r) (hj : j.val % r = l.val) (hy : j ∉ Y) : -A l 0 < L l (p j) := by
      have h := hg j l hj hy
      have eq := hX j
      rw [Fin.sum_univ_succ] at eq h
      rw [val]
      simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,p]
      linarith only [h,congrArg (fun z : ℝ => A l 0 * z) eq]
    let U (j : Fin n) := ⋂ l : Fin r,
      if j.val % r = l.val ∧ j ∉ Y then {x | -A l 0 < L l x} else Set.univ
    have ho (j) : IsOpen (U j) := by
      apply isOpen_iInter_of_finite
      intro l
      split
      · exact isOpen_lt continuous_const (L l).continuous
      · exact isOpen_univ
    have hm (j) : p j ∈ U j := by
      apply Set.mem_iInter.mpr
      intro l
      split
      · exact pos j l (by tauto) (by tauto)
      · trivial
    have hdet (f : Fin (d+1) → Fin n) : OrderedSmoothing.minor s p f =
        s * Matrix.det (fun i j => X (f j) i) :=
      congrArg (s * ·) (bary_det X hX f)
    obtain ⟨f,hf,hf'⟩ := hb
    obtain ⟨q,hq,hU⟩ := order_type_homogeneous_weak_smoothing p s
      (fun g hg => (hdet g).symm ▸ hw g hg) ⟨f,hf,(hdet f).symm ▸ hf'⟩ U ho hm
    intro good
    obtain ⟨x,hx⟩ := good q hq Y hY
    have hp (l : Fin r) : 0 < L l x + A l 0 := by
      rw [← neg_lt_iff_pos_add]
      refine convexHull_min (t := {z | -A l 0 < L l z}) ?_
        (convex_halfSpace_gt (L l).toLinearMap.isLinear _) (Set.mem_iInter.mp hx l)
      rintro _ ⟨j,hj,rfl⟩
      have h := Set.mem_iInter.mp (hU j) l
      change j.val % r = l.val ∧ j ∉ Y at hj
      rwa [if_pos hj] at h
    have hsum := Finset.sum_pos (s := Finset.univ) (fun l _ => hp l) ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
    simp_rw [val] at hsum
    rw [Finset.sum_add_distrib,hs,Finset.sum_comm] at hsum
    simp only [← Finset.sum_mul,Finset.sum_sub_distrib,hs,sub_zero,zero_mul,Finset.sum_const_zero,
      add_zero,lt_self_iff_false] at hsum
  · intro h
    obtain ⟨p,Y,D,c,hp,hY,he,hg⟩ := alternating_tverberg_halfspace_witness hr h
    let P (j : Fin n) (l : Fin r) := j.val % r = l.val ∧ j ∉ Y
    obtain ⟨F,a,hf,ha⟩ := alternating_tverberg_weak_tests hr p P D c he
      (fun j l h => hg j l h.1 h.2)
    let X (j) : Fin (d+1) → ℝ := Matrix.vecCons (1 - ∑ i, p j i) (p j)
    have hX (j) : ∑ i, X j i = 1 := by simp [X,Fin.sum_univ_succ]
    have hor : ∃ s : ℝ, ∀ f : Fin (d+1) → Fin n, StrictMono f →
        0 < s * Matrix.det (fun i j => X (f j) i) := by
      rcases hp with hp|hp
      · refine ⟨1,fun f h => ?_⟩
        rw [one_mul,← bary_det X hX]
        simp only [X,Matrix.cons_val_succ]
        exact hp (OrderEmbedding.ofStrictMono f h)
      · refine ⟨-1,fun f h => ?_⟩
        rw [neg_one_mul,neg_pos,← bary_det X hX]
        simp only [X,Matrix.cons_val_succ]
        exact hp (OrderEmbedding.ofStrictMono f h)
    obtain ⟨s,hs⟩ := hor
    let B (l : Fin r) (i : Fin (d+1)) :=
      Matrix.vecCons (0:ℝ) (fun j : Fin d => F l (Pi.single j (1:ℝ))) i - a l
    have val (j l) : ∑ i, B l i * X j i = F l (p j) - a l := by
      simp only [B,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hX,mul_one]
      rw [Fin.sum_univ_succ]
      simp only [X,Matrix.cons_val_zero,Matrix.cons_val_succ,zero_mul,zero_add]
      have hq : ∑ i, p j i • (Pi.single i (1:ℝ) : Fin d → ℝ) = p j := by
        ext i
        simp [Finset.sum_apply,Pi.single_apply]
      have h := congrArg (F l) hq
      simp only [map_sum,map_smul,smul_eq_mul] at h
      simp_rw [mul_comm (F l _)]
      rw [h]
    let A (l : Fin r) (i : Fin (d+1)) := B l i - (r:ℝ)⁻¹ * ∑ u, B u i
    have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    refine ⟨X,s,A,Y,hX,fun f h => (hs f h).le,
      ⟨_,Fin.strictMono_castLE hn,hs _ (Fin.strictMono_castLE hn)⟩,?_,hY,?_⟩
    · intro i
      simp only [A,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ hr'.ne',one_mul,sub_self]
    · intro j l hj hy
      simp only [A,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm (f := fun i u => B u i * X j i)]
      simp_rw [val]
      exact sub_pos.mpr ((mul_neg_of_pos_of_neg (inv_pos.mpr hr') (hf (p j))).trans_le
        (sub_nonneg.mpr (ha j l ⟨hj,hy⟩)))
