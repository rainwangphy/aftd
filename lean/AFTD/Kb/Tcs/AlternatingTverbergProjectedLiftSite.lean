import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergAffineChartSite
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# alternating_tverberg_projected_lift_site

Topic: combinatorics   Node: f67cd305efb4

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Integer projected height construction from 91742 and 91746. See state/campaigns/op_4489_tolerance_additivity/projected-orders.md.

In positive even dimension, take the height direction followed by integer lifts of consecutive projected moment points with strictly positive consecutive differences of order d. An integer family of zero-sum tests passing the assigned labels and all but the last test at the height direction gives an insertion witness.
-/

set_option maxHeartbeats 1200000

namespace ProjectedMinors

/-- A nonincrease across an integer interval occurs on some unit step. -/
private lemma gap (u : ℕ → ℝ) {a b : ℕ} (hab : a < b) (hle : u b ≤ u a) :
    ∃ j, a ≤ j ∧ j < b ∧ u (j+1) ≤ u j := by
  by_contra! h
  have aux : ∀ k : ℕ, a < k → k ≤ b → u a < u k := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro h₁ h₂
      have hk : a ≤ k := by omega
      have hs := h k hk (by omega)
      rcases hk.eq_or_lt with e | lt
      · subst k
        exact hs
      · exact (ih lt (by omega)).trans hs
  exact (aux b hab le_rfl).not_ge hle

/-- A discrete Rolle argument, with weak signs so that exact zeros are allowed. -/
private lemma bad_difference {d : ℕ} (u : ℕ → ℝ)
    (f : Fin (d+1) → ℕ) (hf : StrictMono f)
    (hs : ∀ i : Fin (d+1), (-1 : ℝ) ^ (d + i.val) * u (f i) ≤ 0) :
    ∃ j, j + d ≤ f (Fin.last d) ∧ (fwdDiff (1 : ℕ))^[d] u j ≤ 0 := by
  induction d generalizing u with
  | zero =>
    refine ⟨f (Fin.last 0), by simp, ?_⟩
    simpa using hs (Fin.last 0)
  | succ d ih =>
    have hgap (i : Fin (d+1)) :
        ∃ j, f i.castSucc ≤ j ∧ j < f i.succ ∧
          (-1 : ℝ) ^ (d + i.val) * fwdDiff 1 u j ≤ 0 := by
      let s := (-1 : ℝ) ^ (d + i.val)
      have hl : 0 ≤ s * u (f i.castSucc) := by
        have h := hs i.castSucc
        rw [Fin.val_castSucc, show d.succ + i.val = d + i.val + 1 by omega,
          pow_succ, mul_neg_one, neg_mul] at h
        exact neg_nonpos.mp h
      have hr : s * u (f i.succ) ≤ 0 := by
        have h := hs i.succ
        rw [Fin.val_succ, show d.succ + (i.val + 1) = d + i.val + 2 by omega,
          pow_add, neg_one_sq, mul_one] at h
        exact h
      obtain ⟨j,ha,hb,hj⟩ := gap (fun n => s * u n)
        (hf (Fin.castSucc_lt_succ (i := i))) (hr.trans hl)
      refine ⟨j,ha,hb,?_⟩
      rw [fwdDiff, mul_sub]
      exact sub_nonpos.mpr hj
    choose t lo hi ht using hgap
    have strict : StrictMono t := by
      intro i j hij
      have he := hf.monotone (Fin.succ_le_castSucc_iff.mpr hij)
      exact (hi i).trans_le (he.trans (lo j))
    obtain ⟨j,hj,hbad⟩ := ih (fwdDiff 1 u) t strict ht
    have he : t (Fin.last d) < f (Fin.last (d+1)) := hi (Fin.last d)
    refine ⟨j,by omega,?_⟩
    rw [Function.iterate_succ_apply]
    exact hbad

/-- When the last d selected values vanish, the first one has sign (-1)^d. -/
lemma residual_sign {d m : ℕ} (u : ℕ → ℝ)
    (hu : ∀ j : ℕ, j+d < m → 0 < (fwdDiff (1 : ℕ))^[d] u j)
    (f : Fin (d+1) → ℕ) (hf : StrictMono f) (hb : f (Fin.last d) < m)
    (hz : ∀ i : Fin d, u (f i.succ) = 0) :
    0 < (-1 : ℝ)^d * u (f 0) := by
  by_contra! h
  have hs (i : Fin (d+1)) : (-1 : ℝ) ^ (d + i.val) * u (f i) ≤ 0 := by
    cases i using Fin.cases with
    | zero => simpa using h
    | succ i => simp [hz]
  obtain ⟨j,hj,hbad⟩ := bad_difference u f hf hs
  exact (hu j (hj.trans_lt hb)).not_ge hbad

/-- Use any basis annihilated by the d-th difference. Only the base minor
on the selected last d nodes has to be known positive. -/
lemma signed_lift {d m : ℕ} (p : ℕ → Fin d → ℝ)
    (hp : ∀ i, (fwdDiff (1 : ℕ))^[d] (fun j => p j i) = 0)
    (h : ℕ → ℝ) (hh : ∀ j : ℕ, j+d < m → 0 < (fwdDiff (1 : ℕ))^[d] h j)
    (f : Fin (d+1) → ℕ) (hf : StrictMono f) (hb : f (Fin.last d) < m)
    (hm : 0 < Matrix.det (fun i k : Fin d => p (f i.succ) k)) :
    0 < (-1 : ℝ)^d * Matrix.det (fun i j => Matrix.vecCons (h (f j)) (p (f j)) i) := by
  classical
  let B : Matrix (Fin d) (Fin d) ℝ := fun i k => p (f i.succ) k
  let y : Fin d → ℝ := fun i => -h (f i.succ)
  let c := Matrix.mulVec B⁻¹ y
  have unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hm.ne'
  have hc : Matrix.mulVec B c = y := by
    unfold c
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv B unit,Matrix.one_mulVec]
  let u := h + ∑ k : Fin d, c k • (fun j => p j k)
  have hz (i : Fin d) : u (f i.succ) = 0 := by
    have hi : (∑ k, c k * p (f i.succ) k) = -h (f i.succ) := by
      simpa only [Matrix.mulVec,dotProduct,B,y,mul_comm] using congrFun hc i
    simp only [u,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [hi,add_neg_cancel]
  have hu : ∀ j : ℕ, j+d < m → 0 < (fwdDiff (1 : ℕ))^[d] u j := by
    intro j hj
    simp only [u,fwdDiff_iter_add,fwdDiff_iter_finsetSum,fwdDiff_iter_const_smul,
      hp,smul_zero,Finset.sum_const_zero,add_zero]
    exact hh j hj
  have sign := residual_sign u hu f hf hb hz
  let M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
    fun j i => Matrix.vecCons (h (f j)) (p (f j)) i
  let a : Fin (d+1) → ℝ := Matrix.vecCons 1 c
  let U := M.updateCol 0 (fun j => u (f j))
  have hU : U.det = M.det := by
    have hu' : (fun j => u (f j)) = (fun j => ∑ i, a i • M j i) := by
      funext j
      rw [Fin.sum_univ_succ]
      simp [u,M,a,Finset.sum_apply]
    unfold U
    rw [hu',Matrix.det_updateCol_sum]
    simp [a]
  have hB : U.submatrix Fin.succ Fin.succ = B := by
    ext i k
    unfold U
    rw [Matrix.submatrix_apply,Matrix.updateCol_ne (Fin.succ_ne_zero k)]
    simp [M,B]
  have hdet : U.det = u (f 0) * B.det := by
    rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ,Fin.succAbove_zero,hB]
    simp [U,hz]
  change 0 < (-1 : ℝ)^d * M.transpose.det
  rw [Matrix.det_transpose]
  rw [← hU,hdet,← mul_assoc]
  exact mul_pos sign hm

/-- Restrict the usual forward difference of a real power to the natural grid. -/
private lemma grid_power {k d : ℕ} (hk : k < d) :
    (fwdDiff (1 : ℕ))^[d] (fun j : ℕ => (j : ℝ)^k) = 0 := by
  funext j
  have h := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) hk) (j : ℝ)
  rw [fwdDiff_iter_eq_sum_shift] at h ⊢
  simpa only [nsmul_one,Nat.cast_id,Nat.cast_add,Pi.zero_apply] using h

private lemma powers_pos {d : ℕ} (f : Fin d → ℕ) (hf : StrictMono f) :
    0 < Matrix.det (fun i k : Fin d => (f i : ℝ)^k.val) := by
  let v : Fin d → ℝ := fun i => (f i : ℝ)
  have he : (fun i k : Fin d => (f i : ℝ)^k.val) = Matrix.vandermonde v := by
    ext i k
    simp [Matrix.vandermonde_apply,v]
  rw [he,Matrix.det_vandermonde]
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => sub_pos.mpr ?_
  dsimp [v]
  exact_mod_cast hf (Finset.mem_Ioi.mp hj)

/-- Positive consecutive d-th differences force the correct strict orientation
on all (d+1)-tuples, with height in the first coordinate. -/
theorem signed_minor {d m : ℕ} (h : ℕ → ℝ)
    (hh : ∀ j : ℕ, j+d < m → 0 < (fwdDiff (1 : ℕ))^[d] h j)
    (f : Fin (d+1) → ℕ) (hf : StrictMono f) (hb : f (Fin.last d) < m) :
    0 < (-1 : ℝ)^d * Matrix.det (fun i j =>
      Matrix.vecCons (h (f j)) (fun k : Fin d => (f j : ℝ)^k.val) i) := by
  exact signed_lift (d := d) (fun n k => (n : ℝ)^k.val) (fun k => grid_power k.isLt)
    h hh f hf hb (powers_pos _ (hf.comp Fin.strictMono_succ))

/-- Integer interface. The tail at indices ≥ m can be arbitrary. -/
theorem minor_int {d m : ℕ} (hd : Even d) (h : ℕ → ℤ)
    (hh : ∀ j : ℕ, j+d < m → 0 < ∑ k ∈ Finset.range (d+1),
      (-1 : ℤ)^(d-k) * (d.choose k : ℤ) * h (j+k))
    (f : Fin (d+1) → ℕ) (hf : StrictMono f) (hb : f (Fin.last d) < m) :
    0 < Matrix.det (fun i j =>
      Matrix.vecCons (h (f j) : ℝ) (fun k : Fin d => (f j : ℝ)^k.val) i) := by
  have hu (j : ℕ) (hj : j+d < m) :
      0 < (fwdDiff (1 : ℕ))^[d] (fun n => (h n : ℝ)) j := by
    have hpos : 0 < ((∑ k ∈ Finset.range (d+1),
        (-1 : ℤ)^(d-k) * (d.choose k : ℤ) * h (j+k) : ℤ) : ℝ) :=
      Int.cast_pos.mpr (hh j hj)
    rw [fwdDiff_iter_eq_sum_shift]
    simpa only [nsmul_one,Nat.cast_id,zsmul_eq_mul,Int.cast_sum,Int.cast_mul] using hpos
  simpa only [hd.neg_one_pow,one_mul] using signed_minor (fun n => (h n : ℝ)) hu f hf hb

/-- The first packet is the height direction. The remaining ones are the
integer lifts of the projected grid. -/
def site (d m : ℕ) (h : ℕ → ℤ) : Fin (m+1) → Fin (d+1) → ℤ :=
  Matrix.vecCons (Matrix.vecCons 1 0)
    (fun j : Fin m => Matrix.vecCons (h j.val) (fun k : Fin d => (j.val : ℤ)^k.val))

/-- Uniform positive orientation including minors containing the first packet. -/
theorem minor_site_int {d m : ℕ} (hd : Even d) (h : ℕ → ℤ)
    (hh : ∀ j : ℕ, j+d < m → 0 < ∑ k ∈ Finset.range (d+1),
      (-1 : ℤ)^(d-k) * (d.choose k : ℤ) * h (j+k))
    (f : Fin (d+1) → Fin (m+1)) (hf : StrictMono f) :
    0 < Matrix.det (fun i j => (site d m h (f j) i : ℝ)) := by
  classical
  let M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ := fun i j => (site d m h (f j) i : ℝ)
  change 0 < M.det
  by_cases h0 : f 0 = 0
  · have hgex (j : Fin d) : ∃ x : Fin m, x.succ = f j.succ :=
      Fin.exists_succ_eq_of_ne_zero (by
        have hpos := hf (Fin.succ_pos j)
        rw [h0] at hpos
        exact hpos.ne')
    choose g hg using hgex
    have hmono : StrictMono (fun i => (g i).val) := by
      intro i j hij
      have ht := hf (Fin.succ_lt_succ_iff.mpr hij)
      rw [← hg i,← hg j] at ht
      exact Fin.succ_lt_succ_iff.mp ht
    let V : Matrix (Fin d) (Fin d) ℝ := fun j i => ((g j).val : ℝ)^i.val
    have hB : M.submatrix Fin.succ Fin.succ = V.transpose := by
      ext i j
      change (site d m h (f j.succ) i.succ : ℝ) = ((g j).val : ℝ)^i.val
      rw [← hg j]
      simp [site]
    have h00 : M 0 0 = 1 := by simp [M,h0,site]
    have hi0 (i : Fin d) : M i.succ 0 = 0 := by simp [M,h0,site]
    have hV : 0 < V.det := powers_pos _ hmono
    rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ,Fin.succAbove_zero,hB,
      Matrix.det_transpose]
    simpa [h00,hi0] using hV
  · have hgex (j : Fin (d+1)) : ∃ x : Fin m, x.succ = f j :=
      Fin.exists_succ_eq_of_ne_zero (by
        have hpos : 0 < f 0 := lt_of_le_of_ne (Fin.zero_le _) (Ne.symm h0)
        exact (hpos.trans_le (hf.monotone (Fin.zero_le j))).ne')
    choose g hg using hgex
    have hmono : StrictMono (fun i => (g i).val) := by
      intro i j hij
      have ht := hf hij
      rw [← hg i,← hg j] at ht
      exact Fin.succ_lt_succ_iff.mp ht
    have hM : M = (fun i j => Matrix.vecCons (h (g j).val : ℝ)
        (fun k : Fin d => ((g j).val : ℝ)^k.val) i) := by
      ext i j
      unfold M
      rw [← hg j]
      cases i using Fin.cases <;> simp [site]
    rw [hM]
    exact minor_int hd h hh (fun i => (g i).val) hmono (g (Fin.last d)).isLt

end ProjectedMinors

set_option maxHeartbeats 3000000

/-- In positive even dimension, take the height direction followed by integer lifts of consecutive projected moment points with strictly positive consecutive differences of order d. An integer family of zero-sum tests passing the assigned labels and all but the last test at the height direction gives an insertion witness. -/
theorem alternating_tverberg_projected_lift_site {d m n r : ℕ}
    (hr : 2 ≤ r) (hd0 : 1 ≤ d) (hd : Even d) (hm : d ≤ m)
    (h : ℕ → ℤ)
    (hh : ∀ j : Fin m, j.val+d < m →
      0 < ∑ k ∈ Finset.range (d+1), (-1 : ℤ)^(d-k) * (d.choose k : ℤ) * h (j.val+k))
    (F : Fin r → Fin (d+1) → ℤ) (hz : ∀ a, ∑ i, F i a = 0)
    (u : Fin n → Fin (m+1)) (hu : Monotone u)
    (hg : ∀ (k : Fin n) (i : Fin r), k.val % r = i.val →
      0 < ∑ a, F i a * ProjectedMinors.site d m h (u k) a)
    (hs : ∀ i : Fin r, i.val+1 < r → 0 < F i 0) :
    alternating_tverberg_insertion_witness d r n := by
  classical
  have hdif (j : ℕ) (hj : j+d < m) :
      0 < ∑ k ∈ Finset.range (d+1), (-1 : ℤ)^(d-k) * (d.choose k : ℤ) * h (j+k) :=
    hh ⟨j, by omega⟩ hj
  let K : ℝ := 1 + ∑ j : Fin m, |(h j.val : ℝ)|
  have hK (j : Fin m) : 0 < (h j.val : ℝ) + K := by
    have ha : |(h j.val : ℝ)| ≤ ∑ l : Fin m, |(h l.val : ℝ)| :=
      Finset.single_le_sum (f := fun l : Fin m => |(h l.val : ℝ)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    unfold K
    linarith only [ha, neg_le_abs (h j.val : ℝ)]
  let a0 : Fin d := ⟨0, by omega⟩
  let c (a : Fin d) := if a = a0 then K else 0
  refine alternating_tverberg_affine_chart_site hr hm
    (fun j a => (ProjectedMinors.site d m h j a : ℝ))
    (ProjectedMinors.minor_site_int hd h hdif) c ?_
    (fun i a => (F i a : ℝ)) ?_ u hu ?_ ?_
  · intro j
    rw [Finset.sum_eq_single a0]
    · rw [show c a0 = K from if_pos rfl]
      cases j using Fin.cases with
      | zero => simp [ProjectedMinors.site]
      | succ j => simpa [ProjectedMinors.site, a0] using hK j
    · intro a _ ha
      simp [c, ha]
    · simp
  · intro a
    exact_mod_cast hz a
  · intro k i hi
    exact_mod_cast hg k i hi
  · intro i hi
    rw [Fin.sum_univ_succ]
    simpa [ProjectedMinors.site] using (show (0 : ℝ) < (F i 0 : ℝ) by exact_mod_cast hs i hi)
