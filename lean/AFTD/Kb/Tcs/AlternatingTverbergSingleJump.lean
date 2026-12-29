import AFTD.Prelude

/-!
# alternating_tverberg_single_jump

Topic: combinatorics   Node: e31036de6ffe

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1 and Question 3. Finite averaging variant of https://itsdavis.com/solved-conjectures/results/interleaving-convex-curves/proof/ Corollary 5. The online argument gives the stronger constant 13.

For independent variables with centered truncations, suppose the sum of their tail probabilities at 32 is at most 1/16 and the sum of their truncated second moments is at most 128. At least half the probability of a specified tail event has no other tail event and the sum of the remaining terms has magnitude less than 32.
-/

set_option maxHeartbeats 3600000

/-- For independent variables with centered truncations, suppose the sum of their tail probabilities at 32 is at most 1/16 and the sum of their truncated second moments is at most 128. At least half the probability of a specified tail event has no other tail event and the sum of the remaining terms has magnitude less than 32. -/
theorem alternating_tverberg_single_jump {r n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw1 : (∑ j, w j) = 1)
    (x : Fin r → Fin n → ℝ)
    (hx : ∀ i, (∑ j, if 32 ≤ |x i j| then 0 else w j * x i j) = 0)
    (hprob : (∑ i, ∑ j, if 32 ≤ |x i j| then w j else 0) ≤ 1 / 16)
    (hvar : (∑ i, ∑ j, if 32 ≤ |x i j| then 0 else w j * (x i j)^2) ≤ 128)
    (i : Fin r) :
    ((∑ j, if 32 ≤ |x i j| then w j else 0) / 2) ≤
      ∑ u : Fin r → Fin n, if 32 ≤ |x i (u i)| ∧
        (∀ k, k ≠ i → |x k (u k)| < 32) ∧
        |∑ k ∈ Finset.univ.erase i, x k (u k)| < 32 then ∏ k, w (u k) else 0 := by
  classical
  let tilt (V : Fin r → Fin n → ℝ) (a : Fin r) (f : Fin n → ℝ)
      (k : Fin r) (j : Fin n) := V k j * (if k = a then f j else 1)
  have tilted (V : Fin r → Fin n → ℝ) (a : Fin r) (f : Fin n → ℝ)
      (u : Fin r → Fin n) :
      (∏ k, tilt V a f k (u k)) = (∏ k, V k (u k)) * f (u a) := by
    unfold tilt
    rw [Finset.prod_mul_distrib]
    simp
  have factor (V : Fin r → Fin n → ℝ) (a : Fin r) (ha : ∀ j, V a j = w j)
      (f : Fin n → ℝ) :
      (∑ u : Fin r → Fin n, (∏ k, V k (u k)) * f (u a)) =
        (∑ u : Fin r → Fin n, ∏ k, V k (u k)) * (∑ j, w j * f j) := by
    calc
      _ = ∏ k, ∑ j, tilt V a f k j := by
        rw [Fintype.prod_sum (κ := fun _ : Fin r => Fin n) (tilt V a f)]
        exact Finset.sum_congr rfl fun u _ => (tilted V a f u).symm
      _ = ∏ k, ((∑ j, V k j) * (if k = a then (∑ j, w j * f j) else 1)) := by
        refine Finset.prod_congr rfl ?_
        intro k _
        by_cases h : k = a
        · subst k
          simp [tilt,ha,hw1]
        simp [tilt,h]
      _ = _ := by
        rw [Finset.prod_mul_distrib,Fintype.prod_sum (κ := fun _ : Fin r => Fin n) V]
        simp
  let R := Finset.univ.erase i
  let mark (k : Fin r) (j : Fin n) := if 32 ≤ |x k j| then (1:ℝ) else 0
  let y (k : Fin r) (j : Fin n) := if 32 ≤ |x k j| then 0 else x k j
  let A (k : Fin r) := ∑ j, w j * mark k j
  let B (k : Fin r) := ∑ j, w j * (y k j)^2
  have am (k j) : 0 ≤ mark k j := by unfold mark; split <;> norm_num
  have a0 (k) : 0 ≤ A k := Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (am k j)
  have b0 (k) : 0 ≤ B k := Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
  have ae (k) : A k = ∑ j, if 32 ≤ |x k j| then w j else 0 := by
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases h : 32 ≤ |x k j| <;> simp [mark,h]
  have be (k) : B k = ∑ j, if 32 ≤ |x k j| then 0 else w j * (x k j)^2 := by
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases h : 32 ≤ |x k j| <;> simp [y,h]
  have zero (k) : (∑ j, w j * y k j) = 0 := by
    refine Eq.trans ?_ (hx k)
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases h : 32 ≤ |x k j| <;> simp [y,h]
  have asum : (∑ k ∈ R, A k) ≤ 1/16 := by
    calc
      _ ≤ ∑ k, A k := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ R) (fun k _ _ => a0 k)
      _ ≤ _ := by simp_rw [ae]; exact hprob
  have bsum : (∑ k ∈ R, B k) ≤ 128 := by
    calc
      _ ≤ ∑ k, B k := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ R) (fun k _ _ => b0 k)
      _ ≤ _ := by simp_rw [be]; exact hvar
  let V := tilt (fun _ => w) i (mark i)
  let P (u : Fin r → Fin n) := ∏ k, V k (u k)
  have pe (u) : P u = (∏ k, w (u k)) * mark i (u i) :=
    tilted (fun _ => w) i (mark i) u
  have p0 (u) : 0 ≤ P u := by
    rw [pe]
    exact mul_nonneg (Finset.prod_nonneg fun k _ => hw _) (am _ _)
  have vk (k) (hk : k ∈ R) (j) : V k j = w j := by
    simp [V,tilt,(Finset.mem_erase.mp hk).1]
  have mass : (∑ u, P u) = A i := by
    simp_rw [pe]
    rw [factor (fun _ => w) i (fun _ => rfl) (mark i),
      ← Fintype.prod_sum (κ := fun _ : Fin r => Fin n) (fun _ => w)]
    simp [hw1,A]
  let count (u : Fin r → Fin n) := ∑ k ∈ R, mark k (u k)
  let total (u : Fin r → Fin n) := ∑ k ∈ R, y k (u k)
  have first : (∑ u, P u * count u) = A i * ∑ k ∈ R, A k := by
    unfold count
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro k hk
    exact (factor V k (vk k hk) (mark k)).trans (congrArg (fun z => z * A k) mass)
  have cross (k : Fin r) (l : Fin r) (hl : l ∈ R) (ne : l ≠ k) :
      (∑ u, P u * (y k (u k) * y l (u l))) = 0 := by
    let W := tilt V k (y k)
    have wl (j) : W l j = w j := by simp [W,tilt,ne,vk l hl]
    have h := factor W l wl (y l)
    rw [zero l,mul_zero] at h
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro u _
    rw [show (∏ a, W a (u a)) = P u * y k (u k) from tilted V k (y k) u,mul_assoc]
  have second : (∑ u, P u * (total u)^2) = A i * ∑ k ∈ R, B k := by
    calc
      _ = ∑ k ∈ R, ∑ l ∈ R, ∑ u, P u * (y k (u k) * y l (u l)) := by
        unfold total
        simp only [pow_two,Finset.sum_mul]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro k hk
        rw [Finset.sum_eq_single_of_mem
          (f := fun l => ∑ u, P u * (y k (u k) * y l (u l))) k hk
          (fun l hl ne => cross k l hl ne)]
        simp_rw [← pow_two]
        exact (factor V k (vk k hk) (fun j => (y k j)^2)).trans
          (congrArg (fun z => z * B k) mass)
  let pay (u : Fin r → Fin n) :=
    if 32 ≤ |x i (u i)| ∧ (∀ k, k ≠ i → |x k (u k)| < 32) ∧
      |∑ k ∈ R, x k (u k)| < 32 then ∏ k, w (u k) else 0
  have point (u : Fin r → Fin n) :
      1024 * P u ≤ 1024 * pay u + 1024 * (P u * count u) + P u * (total u)^2 := by
    have np : 0 ≤ pay u := by
      unfold pay
      split
      · exact Finset.prod_nonneg fun k _ => hw _
      exact le_rfl
    have nc : 0 ≤ P u * count u :=
      mul_nonneg (p0 u) (Finset.sum_nonneg fun k _ => am k (u k))
    have ns : 0 ≤ P u * (total u)^2 := mul_nonneg (p0 u) (sq_nonneg _)
    by_cases hi : 32 ≤ |x i (u i)|
    swap
    · have h : P u = 0 := by simp [pe,mark,hi]
      linarith only [h,np,nc,ns]
    by_cases rest : ∀ k, k ≠ i → |x k (u k)| < 32
    swap
    · push Not at rest
      obtain ⟨k,hki,hk⟩ := rest
      have h := Finset.single_le_sum (s := R) (f := fun l => mark l (u l))
        (fun l _ => am l _) (show k ∈ R by simp [R,hki])
      change mark k (u k) ≤ count u at h
      rw [show mark k (u k) = 1 by simp [mark,hk]] at h
      linarith only [mul_le_mul_of_nonneg_left h (p0 u),np,ns]
    have eq : total u = ∑ k ∈ R, x k (u k) := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      exact if_neg (not_le.mpr (rest k (Finset.mem_erase.mp hk).1))
    by_cases small : |∑ k ∈ R, x k (u k)| < 32
    · have h : pay u = P u := by
        unfold pay
        rw [if_pos ⟨hi,rest,small⟩,pe]
        simp [mark,hi]
      linarith only [h,nc,ns]
    have big : 32 ≤ |total u| := by rw [eq]; exact le_of_not_gt small
    have bound : 1024 ≤ (total u)^2 := by
      calc
        (1024:ℝ) = 32*32 := by norm_num
        _ ≤ |total u| * |total u| := mul_self_le_mul_self (by norm_num) big
        _ = _ := by rw [← pow_two,sq_abs]
    linarith only [mul_le_mul_of_nonneg_left bound (p0 u),np,nc]
  have avg := Finset.sum_le_sum (s := Finset.univ) (fun u _ => point u)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,mass,first,second] at avg
  rw [← ae i]
  change A i / 2 ≤ ∑ u, pay u
  linarith only [avg,mul_le_mul_of_nonneg_left asum (a0 i),
    mul_le_mul_of_nonneg_left bsum (a0 i),a0 i]
