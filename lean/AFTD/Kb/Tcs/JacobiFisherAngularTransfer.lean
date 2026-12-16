import AFTD.Prelude

/-!
# jacobi_fisher_angular_transfer

Topic: combinatorics   Node: 6ff644bde756

Provenance: helper lemma. OP-3727, the proposed two-parameter generalization of the angular tests motivated by arXiv:2612.17520, Section 4. Use a two-by-two determinant to show that the bracket can only change sign from negative to positive. Compare the kernel to its value at the first strictly positive bracket.

For a natural k, take positive weights w_0,…,w_k with nondecreasing successive ratios, nonnegative c_i and a nonnegative nondecreasing kernel K_i for i from 0 to k. Put U_i=(i−k/2)w_i+(k−i)w_{i+1}, where the zero term at i=k ignores w_{k+1}. If the sum of c_i U_i is nonnegative, so is the sum of c_i U_i K_i. This is the sign transfer needed for the angular projections at a=1/2.
-/

open Finset
set_option maxHeartbeats 800000

theorem jacobi_fisher_angular_transfer (k : ℕ) (w c K : ℕ → ℝ)
    (positive : ∀ i ≤ k, 0 < w i)
    (convex : ∀ i j, i ≤ j → j < k → w (i+1)*w j ≤ w i*w (j+1))
    (hc : ∀ i ≤ k, 0 ≤ c i) (hK : ∀ i ≤ k, 0 ≤ K i)
    (mono : ∀ i j, i ≤ j → j ≤ k → K i ≤ K j) :
    let U := fun i : ℕ => ((i:ℝ)-k/2)*w i+(k-(i:ℝ))*w (i+1)
    0 ≤ ∑ i ∈ Finset.range (k+1), c i*U i →
    0 ≤ ∑ i ∈ Finset.range (k+1), c i*U i*K i := by
  intro U total
  have order (i j : ℕ) (ij : i ≤ j) (jk : j ≤ k) (s : 0 < U i) : 0 ≤ U j := by
    rcases eq_or_lt_of_le jk with e|e
    · subst j
      have : 0 ≤ (k:ℝ)-k/2 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
      simp only [U,sub_self,zero_mul,add_zero]
      exact mul_nonneg this (positive _ le_rfl).le
    have ik : 0 < (k:ℝ)-i := sub_pos.mpr (by exact_mod_cast ij.trans_lt e)
    have kj : 0 < (k:ℝ)-j := sub_pos.mpr (by exact_mod_cast e)
    have ji : 0 ≤ (j:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast ij)
    have pi := positive i (ij.trans jk)
    have pj := positive j jk
    apply nonneg_of_mul_nonneg_right _ (mul_pos ik pi)
    rw [show ((k:ℝ)-i)*w i*U j =
        (k-(j:ℝ))*w j*U i + (k/2)*((j:ℝ)-i)*w i*w j +
          (k-(i:ℝ))*(k-(j:ℝ))*(w i*w (j+1)-w (i+1)*w j) by unfold U; ring]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity)
      (sub_nonneg.mpr (convex i j ij e)))
  have enough' (r : ℕ) (rk : r ≤ k)
      (lo : ∀ i, i < r → U i ≤ 0) (hi : ∀ i, r < i → i ≤ k → 0 ≤ U i) :
      0 ≤ ∑ i ∈ range (k+1), c i*U i*K i := by
    refine (mul_nonneg total (hK r rk)).trans ?_
    rw [sum_mul]
    apply sum_le_sum
    intro i h
    have ik := Nat.le_of_lt_succ (mem_range.mp h)
    rcases lt_trichotomy i r with l|l|l
    · exact mul_le_mul_of_nonpos_left (mono _ _ l.le rk)
        (mul_nonpos_of_nonneg_of_nonpos (hc i ik) (lo i l))
    · rw [l]
    exact mul_le_mul_of_nonneg_left (mono _ _ l.le ik)
      (mul_nonneg (hc i ik) (hi i l ik))
  classical
  by_cases h : ∃ i, i ≤ k ∧ 0 < U i
  · obtain ⟨le,po⟩ := Nat.find_spec h
    apply enough' _ le
    · exact fun i l => le_of_not_gt fun z => Nat.find_min h l ⟨l.le.trans le,z⟩
    exact fun i l ik => order _ _ l.le ik po
  exact enough' k le_rfl (fun i l => le_of_not_gt fun z => h ⟨i,l.le,z⟩)
    (fun i l ik => False.elim (not_lt.mpr ik l))
