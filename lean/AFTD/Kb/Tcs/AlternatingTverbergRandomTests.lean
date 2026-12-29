import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergFiniteLaw
import AFTD.Kb.Tcs.AlternatingTverbergSingleJump

/-!
# alternating_tverberg_random_tests

Topic: combinatorics   Node: 789cc38338da

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1 and Question 3. Finite averaging variant of https://itsdavis.com/solved-conjectures/results/interleaving-convex-curves/proof/ Corollary 5. The online argument gives the stronger constant 13.

In each of m square real matrices let each row sum to zero and each diagonal entry be positive. For any fixed row index there is a common coefficient vector making the dot products of that row and some other row strictly opposite in at least m/512 matrices.
-/

set_option maxHeartbeats 4400000
open Classical

/-- In each of m square real matrices let each row sum to zero and each diagonal entry be positive. For any fixed row index there is a common coefficient vector making the dot products of that row and some other row strictly opposite in at least m/512 matrices. -/
theorem alternating_tverberg_random_tests {r m : ℕ} (X : Fin m → Fin r → Fin r → ℝ)
    (hpos : ∀ b i, 0 < X b i i) (hz : ∀ b i, (∑ j, X b i j) = 0) (i₀ : Fin r) :
    ∃ c : Fin r → ℝ, (m:ℝ) ≤ 512 * ((Finset.univ.filter (fun b : Fin m =>
      ∃ i, (∑ j, c j * X b i₀ j) * (∑ j, c j * X b i j) < 0)).card:ℝ) := by
  classical
  let L (b) := ∑ j, |X b i₀ j|
  have hp (b) : 0 < L b :=
    lt_of_lt_of_le (abs_pos.mpr (hpos b i₀).ne')
      (Finset.single_le_sum (f:=fun j => |X b i₀ j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i₀))
  let a (b i) := X b i₀ i / L b
  have norm (b) : (∑ i, |a b i|) = 1 := by
    simp only [a, abs_div,abs_of_pos (hp b),← Finset.sum_div]
    exact div_self (hp b).ne'
  have zero (b) : (∑ i, a b i) = 0 := by simp [a,← Finset.sum_div,hz]
  let S := Finset.univ.image fun u : Fin m × Fin r => |a u.1 u.2|
  have hs : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    obtain ⟨⟨b,i⟩,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨abs_nonneg _,(Finset.single_le_sum (f:=fun j => |a b j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans_eq (norm b)⟩
  obtain ⟨n,w,c,hw,h1,hc,hsym⟩ := alternating_tverberg_finite_law S hs
  let W (u : Fin r → Fin n) := ∏ j, w (u j)
  let C (u : Fin r → Fin n) (i) := c (u i)
  let flip (i : Fin r) (v : Fin r → ℝ) (k : Fin r) := if k = i then -v i else v k
  have nw (u) : 0 ≤ W u := Finset.prod_nonneg fun _ _ => hw _
  have mass : (∑ u, W u) = 1 := by
    unfold W
    rw [← Fintype.prod_sum (fun _ : Fin r => w)]
    simp [h1]
  have refl (i : Fin r) (g : (Fin r → ℝ) → ℝ) :
      (∑ u, W u * g (C u)) = ∑ u, W u * g (flip i (C u)) := by
    let e := Equiv.funSplitAt i (Fin n)
    rw [← e.symm.sum_comp (fun u => W u * g (C u)),
        ← e.symm.sum_comp (fun u => W u * g (flip i (C u))),
        Fintype.sum_prod_type_right,Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro z _
    let V (x : ℝ) (k : Fin r) := if h : k=i then x else c (z ⟨k,h⟩)
    let P := ∏ k ∈ Finset.univ.erase i, if h : k=i then (1:ℝ) else w (z ⟨k,h⟩)
    have hw' (j) : W (e.symm (j,z)) = P*w j := by
      unfold W P
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      congr 1
      · apply Finset.prod_congr rfl
        intro k hk
        simp [e, (Finset.mem_erase.mp hk).1]
      · simp [e]
    have cv (j) : C (e.symm (j,z)) = V (c j) := by
      ext k
      by_cases h : k=i <;> simp [e,C,V,h]
    have cf (j) : flip i (C (e.symm (j,z))) = V (-c j) := by
      ext k
      by_cases h : k=i <;> simp [e,C,V,h,flip]
    calc
      _ = P * ∑ j, w j * g (V (c j)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hw',cv,mul_assoc]
      _ = P * ∑ j, w j * g (V (-c j)) := congrArg (P * ·) (hsym fun x => g (V x))
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hw',cf,mul_assoc]
  let good (b) (v : Fin r → ℝ) := ∃ i, (∑ j, v j * X b i₀ j) * (∑ j, v j * X b i j) < 0
  have block (b) : 1 ≤ 512 * ∑ u, if good b (C u) then W u else 0 := by
    let T (i) (j) := a b i * c j
    have laws (i) := hc |a b i| (Finset.mem_image.mpr ⟨(b,i),Finset.mem_univ _,rfl⟩)
    have mean (i) : (∑ j, if 32 ≤ |T i j| then 0 else w j * T i j) = 0 := by
      have h := (laws i).2.2.2
      by_cases ha : 0 ≤ a b i
      · simpa only [T,abs_of_nonneg ha] using h
      simp only [abs_of_neg (lt_of_not_ge ha),neg_mul,abs_neg,mul_neg] at h
      rw [← neg_eq_zero,← Finset.sum_neg_distrib]
      refine Eq.trans (Finset.sum_congr rfl ?_) h
      intro j _
      unfold T
      split <;> simp
    have prob : (∑ i, ∑ j, if 32 ≤ |T i j| then w j else 0) ≤ 1 / 16 := by
      rw [← norm b, Finset.sum_div]
      apply Finset.sum_le_sum
      intro i _
      simpa only [T,abs_mul,abs_abs] using (laws i).2.1
    have second : (∑ i, ∑ j, if 32 ≤ |T i j| then 0 else w j * (T i j)^2) ≤ 128 := by
      calc
        _ ≤ ∑ i, 128 * |a b i| := by
          apply Finset.sum_le_sum
          intro i _
          simpa only [T,abs_mul,abs_abs,mul_pow,sq_abs] using (laws i).2.2.1
        _ = _ := by rw [← Finset.mul_sum,norm,mul_one]
    let E (i) (v : Fin r → ℝ) := 32 ≤ |a b i * v i| ∧
      (∀ k, k ≠ i → |a b k * v k| < 32) ∧ |∑ k ∈ Finset.univ.erase i, a b k * v k| < 32
    have changeSign (i) (v) (hi : a b i < 0) (h : E i v) :
        E i (flip i v) ∧ (good b v ∨ good b (flip i v)) := by
      have rest (Y : Fin r → ℝ) : (∑ k ∈ Finset.univ.erase i, flip i v k * Y k) =
          ∑ k ∈ Finset.univ.erase i, v k * Y k := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [flip,(Finset.mem_erase.mp hj).1]
      have rem : (∑ k ∈ Finset.univ.erase i, a b k * flip i v k) =
          ∑ k ∈ Finset.univ.erase i, a b k * v k := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [flip,(Finset.mem_erase.mp hj).1]
      refine ⟨⟨by simpa [flip] using h.1, fun k hk => by simpa [flip,hk] using h.2.1 k hk,
        rem.symm ▸ h.2.2⟩,?_⟩
      have pos := hpos b i
      have eq (x : Fin r → ℝ) :
          (∑ j, x j * X b i₀ j) = (a b i*x i + ∑ k ∈ Finset.univ.erase i, a b k * x k) * L b := by
        rw [Finset.add_sum_erase _ (fun k => a b k * x k) (Finset.mem_univ i),Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        unfold a
        rw [mul_right_comm,div_mul_cancel₀ _ (hp b).ne',mul_comm]
      have eq' (x : Fin r → ℝ) : (∑ j, x j * X b i j) =
          x i * X b i i + ∑ k ∈ Finset.univ.erase i, x k * X b i k :=
        (Finset.add_sum_erase _ (fun j => x j * X b i j) (Finset.mem_univ i)).symm
      have hh := abs_lt.mp h.2.2
      suffices ((∑ j, v j * X b i₀ j) * (∑ j, v j * X b i j) < 0 ∨
         (∑ j, flip i v j * X b i₀ j) * (∑ j, flip i v j * X b i j) < 0) from
        this.imp (fun z => ⟨i,z⟩) (fun z => ⟨i,z⟩)
      rw [eq,eq,eq',eq',rem,rest,show flip i v i = -v i by simp [flip],mul_neg,neg_mul]
      rcases le_abs.mp h.1 with h'|h'
      · have hv : v i < 0 := by by_contra! hv; linarith [mul_nonpos_of_nonpos_of_nonneg hi.le hv]
        have hv' := mul_neg_of_neg_of_pos hv pos
        by_cases e : (∑ k ∈ Finset.univ.erase i, v k * X b i k) ≤ 0
        · exact .inl (mul_neg_of_pos_of_neg (mul_pos (by linarith) (hp b)) (by linarith))
        · exact .inr (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (hp b)) (by linarith))
      · have hv : 0 < v i := by by_contra! hv; linarith [mul_nonneg_of_nonpos_of_nonpos hi.le hv]
        have hv' := mul_pos hv pos
        by_cases e : (∑ k ∈ Finset.univ.erase i, v k * X b i k) ≤ 0
        · exact .inr (mul_neg_of_pos_of_neg (mul_pos (by linarith) (hp b)) (by linarith))
        · exact .inl (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (hp b)) (by linarith))
    let g (i) (v) := if E i v ∧ good b v then (1:ℝ) else 0
    have part (i) : |a b i| - a b i ≤ 512 * ∑ u, W u * g i (C u) := by
      by_cases hi : 0 ≤ a b i
      · rw [abs_of_nonneg hi,sub_self]
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => mul_nonneg (nw u)
          (by unfold g; split <;> norm_num))
      have hj : ((∑ j, if 32 ≤ |T i j| then w j else 0) / 2) ≤
          ∑ u, if E i (C u) then W u else 0 :=
        alternating_tverberg_single_jump w hw h1 T mean prob second i
      have hmin : |a b i| / 64 ≤ ∑ j, if 32 ≤ |T i j| then w j else 0 := by
        simpa only [T,abs_mul,abs_abs] using (laws i).1
      have hle : (∑ u, if E i (C u) then W u else 0) ≤
          (∑ u, W u * g i (C u)) + ∑ u, W u * g i (flip i (C u)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro u _
        have hg (v) : 0 ≤ W u * g i v := mul_nonneg (nw u) (by unfold g; split <;> norm_num)
        by_cases hu : E i (C u)
        · rw [if_pos hu]
          obtain ⟨h',h''|h''⟩ := changeSign i (C u) (lt_of_not_ge hi) hu
          · have : g i (C u) = 1 := if_pos ⟨hu,h''⟩
            rw [this,mul_one]
            exact le_add_of_nonneg_right (hg _)
          · have : g i (flip i (C u)) = 1 := if_pos ⟨h',h''⟩
            rw [this,mul_one]
            exact le_add_of_nonneg_left (hg _)
        · rw [if_neg hu]
          exact add_nonneg (hg _) (hg _)
      rw [← refl i (g i)] at hle
      linarith only [hj,hmin,hle,neg_le_abs (a b i)]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => part i)
    rw [Finset.sum_sub_distrib,norm,zero,sub_zero,← Finset.mul_sum,Finset.sum_comm] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by norm_num))
    intro u _
    by_cases hh : ∃ i, E i (C u)
    · obtain ⟨i,hi⟩ := hh
      rw [Fintype.sum_eq_single i]
      · simp [g,hi,ite_mul,mul_ite]
      intro j hj
      have hj' : ¬ E j (C u) := fun he => (hi.2.1 j hj).not_ge he.1
      simp [g,hj']
    push Not at hh
    simp only [g,hh,false_and,if_false,mul_zero,Finset.sum_const_zero]
    split <;> first | exact nw u | exact le_rfl
  let num (u : Fin r → Fin n) := (Finset.univ.filter fun b => good b (C u)).card
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun b _ => block b)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    ← Finset.mul_sum,Finset.sum_comm] at h
  have ha (u) : (∑ b, if good b (C u) then W u else 0) = W u * num u := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  simp_rw [ha] at h
  have hn : Nonempty (Fin n) := by
    by_contra! h'
    haveI := h'
    simp at h1
  obtain ⟨u,_,hu⟩ := Finset.univ.exists_max_image num Finset.univ_nonempty
  refine ⟨C u, h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  calc
    _ ≤ ∑ v, W v * (num u : ℝ) := Finset.sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hu v hv)) (nw v)
    _ = _ := by rw [← Finset.sum_mul,mass,one_mul]
