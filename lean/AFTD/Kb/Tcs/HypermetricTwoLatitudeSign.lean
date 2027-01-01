import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricAxisUpper

/-!
# hypermetric_two_latitude_sign

Topic: combinatorics   Node: 35f249cb4d14

Provenance: helper lemma. OP-4383, arXiv:2612.38194 §4. Helper for the axial route to hypermetric_stationary_coordinates and the test of the inverse sign condition.

Suppose the positive heights aᵢ lie in {u,v} with −1≤u<v≤1 and negative heights tⱼ are strictly between −1 and 1. There is one more positive label than negative labels. Assume each column of L sums to one and has a-weighted sum tⱼ, and rows of L agree within each height. At every listed height x let the sums of (x−y)/(1−xy) over the two lists y be equal, with division by zero giving zero. Then L is nonnegative.
-/

open Finset in
theorem hypermetric_two_latitude_sign {I J : Type*} [Fintype I] [Fintype J]
    (a : I → ℝ) (t : J → ℝ) (L : I → J → ℝ)
    (card : Fintype.card I = Fintype.card J + 1)
    (u v : ℝ) (ulo : -1 ≤ u) (uv : u < v) (vhi : v ≤ 1)
    (level : ∀ i, a i = u ∨ a i = v)
    (inside : ∀ j, -1 < t j ∧ t j < 1)
    (mass : ∀ j, ∑ i, L i j = 1)
    (cent : ∀ j, ∑ i, a i * L i j = t j)
    (same : ∀ i k, a i = a k → ∀ j, L i j = L k j)
    (eq : ∀ x, ((∃ i, x = a i) ∨ (∃ j, x = t j)) →
      (∑ k, (x-a k)/(1-x*a k)) = ∑ l, (x-t l)/(1-x*t l)) :
    ∀ i j, 0 ≤ L i j := by
  classical
  let f : I ⊕ J → ℝ := Sum.elim a t
  let c : I ⊕ J → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
  have ne (i) : c i ≠ 0 := by cases i <;> norm_num [c]
  have ht : ∑ i, c i = 1 := by
    simp [c,Fintype.sum_sum_type,card]
  have pos (i) (hi : 0 < c i) : u ≤ f i ∧ f i ≤ v := by
    cases i with
    | inl i => change u ≤ a i ∧ a i ≤ v; rcases level i with e|e <;> rw [e] <;> exact ⟨by linarith,by linarith⟩
    | inr j => norm_num [c] at hi
  have neg (i) (hi : c i < 0) : -1 < f i ∧ f i < 1 := by
    cases i with
    | inl i => norm_num [c] at hi
    | inr j => exact inside j
  have bounds (i) : -1 ≤ f i ∧ f i ≤ 1 := by
    rcases lt_or_gt_of_ne (ne i) with e|e
    · exact ⟨(neg i e).1.le,(neg i e).2.le⟩
    exact ⟨ulo.trans (pos i e).1,(pos i e).2.trans vhi⟩
  have crit (i) : ∑ j, c j * ((f i-f j)/(1-f i*f j)) = 0 := by
    have mem : (∃ k, f i = a k) ∨ (∃ l, f i = t l) := by
      cases i with
      | inl k => exact Or.inl ⟨k,rfl⟩
      | inr l => exact Or.inr ⟨l,rfl⟩
    have e := eq (f i) mem
    simp only [Fintype.sum_sum_type,c,Sum.elim_inl,Sum.elim_inr,one_mul,neg_mul,
      sum_neg_distrib, f] at e ⊢
    rw [e,add_neg_cancel]
  have rev (i) : ∑ j, c j * ((-f i- -f j)/(1- -f i* -f j)) = 0 := by
    rw [← neg_zero,← crit i,← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [neg_mul_neg,show -f i - -f j = -(f i-f j) by ring,neg_div,mul_neg]
  have hi := hypermetric_axis_upper f c ht (fun i => (bounds i).1)
    (fun i h => (neg i h).2) ne crit v (ulo.trans uv.le) (fun i h => (pos i h).2)
  have lo := hypermetric_axis_upper (fun i => -f i) c ht
    (fun i => neg_le_neg (bounds i).2) (fun i h => by have := (neg i h).1; linarith) ne rev
    (-u) (neg_le_neg (uv.le.trans vhi)) (fun i h => neg_le_neg (pos i h).1)
  intro i j
  have tj : u ≤ t j := neg_le_neg_iff.mp (lo (.inr j))
  have tk : t j ≤ v := hi (.inr j)
  by_contra! bad
  have contradiction (b : ℝ) (h : b ≠ a i) (hb : ∀ k, a k = b ∨ a k = a i)
      (ge : 0 ≤ (b-a i)*(b-t j)) : False := by
    have e : ∑ k, (b-a i)*((b-a k)*L k j) = (b-a i)*(b-t j) := by
      rw [← mul_sum]
      simp only [sub_mul,sum_sub_distrib,← mul_sum,mass,cent,mul_one]
    have less : ∑ k, (b-a i)*((b-a k)*L k j) < 0 := by
      have ei := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) bad
      rw [sq,mul_assoc] at ei
      apply sum_neg'
      · intro k _
        rcases hb k with ek|ek
        · simp [ek]
        · rw [same k i ek j,ek]; exact ei.le
      · exact ⟨i,mem_univ i,ei⟩
    exact less.not_ge (e.symm ▸ ge)
  rcases level i with ei|ei
  · apply contradiction v (by rw [ei]; exact uv.ne')
    · intro k; rw [ei]; exact (level k).symm
    · rw [ei]; exact mul_nonneg (sub_nonneg.mpr uv.le) (sub_nonneg.mpr tk)
  · apply contradiction u (by rw [ei]; exact uv.ne)
    · intro k; rw [ei]; exact level k
    · rw [ei]; exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr uv.le) (sub_nonpos.mpr tj)
