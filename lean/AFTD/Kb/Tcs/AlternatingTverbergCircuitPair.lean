import AFTD.Prelude
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.Tcs.AlternatingTverbergInterpolationPair
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# alternating_tverberg_circuit_pair

Topic: combinatorics   Node: 7c5537186171

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. An obstruction to proposed separation tables on ordered circuits. See experiments 90077 and 90082.

Suppose linear tests on affine lifts of homogeneous points have strictly negative total at each row and each test has d distinct root rows. In every ordered selection of d+2 rows some test is negative on two rows of opposite position parity with equal counts of roots and selected rows strictly between them.
-/

set_option maxHeartbeats 3000000

/-- Suppose linear tests on affine lifts of homogeneous points have strictly negative total at each row and each test has d distinct root rows. In every ordered selection of d+2 rows some test is negative on two rows of opposite position parity with equal counts of roots and selected rows strictly between them. -/
theorem alternating_tverberg_circuit_pair {d m r : ℕ}
    (p : Fin m → Fin d → ℝ) (hp : is_order_type_homogeneous d m p)
    (F : Fin r → (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ)
    (R : Fin r → Finset (Fin m)) (hR : ∀ i, (R i).card = d)
    (fz : ∀ i k, k ∈ R i → F i (Matrix.vecCons 1 (p k)) = 0)
    (neg : ∀ k, ∑ i, F i (Matrix.vecCons 1 (p k)) < 0)
    (f : Fin (d+2) ↪o Fin m) :
    ∃ i : Fin r, ∃ a b : Fin (d+2), a.val % 2 = 0 ∧ b.val % 2 = 1 ∧
      F i (Matrix.vecCons 1 (p (f a))) < 0 ∧ F i (Matrix.vecCons 1 (p (f b))) < 0 ∧
      ((R i).filter (fun t => min (f a) (f b) < t ∧ t < max (f a) (f b))).card =
        max a.val b.val - min a.val b.val - 1 := by
  classical
  let v (j : Fin (d+2)) := Matrix.vecCons (1 : ℝ) (p (f j))
  let M (j : Fin (d+2)) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
    fun a k => v (j.succAbove k) a
  obtain ⟨s, hs⟩ : ∃ s : ℝ, ∀ j, 0 < s * (M j).det := by
    rcases hp with pos | neg
    · refine ⟨1, fun j => ?_⟩
      rw [one_mul]
      exact pos (j.succAboveOrderEmb.trans f)
    · refine ⟨-1, fun j => ?_⟩
      rw [neg_one_mul, neg_pos]
      exact neg (j.succAboveOrderEmb.trans f)
  let w (j : Fin (d+2)) := (-1 : ℝ) ^ j.val * (s * (M j).det)
  have hw (a : Fin (d+1)) : ∑ j, w j * v j a = 0 := by
    let A : Matrix (Fin (d+2)) (Fin (d+2)) ℝ :=
      fun i j => Matrix.vecCons (v j a) (v j) i
    have hA : A.det = 0 := by
      apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero a)
      funext j
      exact Matrix.cons_val_succ _ _ _
    have hM (j : Fin (d+2)) : A.submatrix Fin.succ j.succAbove = M j := by
      ext i k
      exact Matrix.cons_val_succ (v (j.succAbove k) a) (v (j.succAbove k)) i
    calc
      _ = s * A.det := by
        rw [Matrix.det_succ_row_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hM j, show A 0 j = v j a from Matrix.cons_val_zero _ _]
        unfold w
        ring
      _ = 0 := by rw [hA, mul_zero]
  let U (j : Fin (d+2)) := if j.val % 2 = 0 then s * (M j).det else 0
  let V (j : Fin (d+2)) := if j.val % 2 = 1 then s * (M j).det else 0
  let y := ∑ j, U j • v j
  have hv : ∑ j, V j • v j = y := by
    have hw' (j) : w j = U j - V j := by
      by_cases e : j.val % 2 = 0
      · have he := Nat.even_iff.mpr e
        simp [U,V,w,he.neg_one_pow,e]
      · have ho := Nat.odd_iff.mpr (show j.val % 2 = 1 by omega)
        simp [U,V,w,ho.neg_one_pow,show j.val % 2 = 1 by omega]
    funext a
    have := hw a
    simp_rw [hw',sub_mul] at this
    rw [Finset.sum_sub_distrib,sub_eq_zero] at this
    simpa only [y,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using this.symm
  obtain ⟨i,hi⟩ : ∃ i, F i y < 0 := by
    by_contra! h
    have hn : 0 ≤ ∑ i, F i y := Finset.sum_nonneg fun i _ => h i
    simp only [y,map_sum,map_smul,smul_eq_mul] at hn
    rw [Finset.sum_comm] at hn
    have e (j : Fin (d+2)) : (∑ i, U j * F i (v j)) = U j * (∑ i, F i (v j)) :=
      (Finset.mul_sum _ _ _).symm
    simp_rw [e] at hn
    refine hn.not_gt (Finset.sum_neg' (fun j _ => mul_nonpos_of_nonneg_of_nonpos ?_
      (neg (f j)).le) ⟨0,Finset.mem_univ _,?_⟩)
    · unfold U
      split
      · exact (hs j).le
      · exact le_rfl
    · exact mul_neg_of_pos_of_neg (show 0 < U 0 from hs 0) (neg _)
  let W := Finset.univ.map f.toEmbedding
  have hwc : W.card = d+2 := by simp [W]
  let ext (g : Fin (d+2) → ℝ) := Function.extend f g (fun _ => 0)
  have he (g) (j) : ext g (f j) = g j := by simp only [ext,f.injective.extend_apply]
  have hd (k) (hk : k ∈ W) : ext U k = 0 ∨ ext V k = 0 := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hk
    change ext U (f j) = 0 ∨ ext V (f j) = 0
    rw [he,he]
    by_cases hj : j.val % 2 = 0
    · right; simp [V,hj]
    · left; simp [U,hj]
  have expand (g) : ∑ k ∈ W, ext g k • Matrix.vecCons (1 : ℝ) (p k) =
      ∑ j, g j • v j := by
    unfold W
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ext g (f j) • v j = _
    rw [he]
  obtain ⟨x,hx,z,hz,hnx,hnz,eq⟩ := alternating_tverberg_interpolation_pair p hp W hwc
    (ext U) (ext V) hd y (expand U) ((expand V).trans hv) (R i) (hR i) (F i) (fz i) hi
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hz
  change ext U (f a) * F i (v a) < 0 at hnx
  change ext V (f b) * F i (v b) < 0 at hnz
  rw [he] at hnx hnz
  have ha : a.val % 2 = 0 := by by_contra h; simp [U,h] at hnx
  have hb : b.val % 2 = 1 := by by_contra h; simp [V,h] at hnz
  refine ⟨i,a,b,ha,hb,neg_of_mul_neg_right hnx (by simpa [U,ha] using (hs a).le),
    neg_of_mul_neg_right hnz (by simpa [V,hb] using (hs b).le),?_⟩
  refine eq.trans ?_
  change (W.filter (fun t => min (f a) (f b) < t ∧ t < max (f a) (f b))).card = _
  have hfilter : (W.filter (fun t => min (f a) (f b) < t ∧ t < max (f a) (f b))) =
      (Finset.Ioo (min a b) (max a b)).map f.toEmbedding := by
    ext k
    simp only [W,Finset.mem_filter,Finset.mem_map,Finset.mem_Ioo,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨j,rfl⟩,hj⟩
      change min (f a) (f b) < f j ∧ f j < max (f a) (f b) at hj
      exact ⟨j,by simpa only [min_lt_iff,lt_max_iff,f.lt_iff_lt] using hj,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      refine ⟨⟨j,rfl⟩,?_⟩
      change min (f a) (f b) < f j ∧ f j < max (f a) (f b)
      simpa only [min_lt_iff,lt_max_iff,f.lt_iff_lt] using hj
  rw [hfilter,Finset.card_map,Fin.card_Ioo]
  rfl
