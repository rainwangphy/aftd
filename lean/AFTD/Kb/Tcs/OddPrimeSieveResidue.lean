import AFTD.Prelude

/-!
# odd_prime_sieve_residue

Topic: graphs   Node: 173df9a649fc

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Comparison of sifted counts for unions of singleton target demands.

Let n ≥ 0, d ≥ 1 and k equal 1 or 2 with k coprime to d. If C counts the indices 0 ≤ i < n with d dividing ki+1, then |dC−n| ≤ min(d,n).
-/

theorem odd_prime_sieve_residue (n k d : ℕ) (hk : 1 ≤ k) (ht : k ≤ 2) (hd : 0 < d)
    (cop : k.Coprime d) :
    |(d:ℝ) * (((Finset.range n).filter fun i => d ∣ k*i+1).card : ℝ) - n| ≤ min (d:ℝ) n := by
  obtain ⟨j,hj⟩ : ∃ j : ℕ, d = k*j+1 := by
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
    · exact ⟨d-1,by omega⟩
    exact Nat.coprime_two_left.mp cop
  have small : j < d := by
    have := Nat.le_mul_of_pos_left j hk
    omega
  let C := fun b : ℕ => ((Finset.range b).filter fun i => d ∣ k*i+1).card
  have init (b : ℕ) (hb : b ≤ d) : C b = if j < b then 1 else 0 := by
    have unique (i : ℕ) (hi : i < b) (dv : d ∣ k*i+1) : i = j := by
      have low := Nat.le_of_dvd (Nat.succ_pos (k*i)) dv
      have high := Nat.mul_le_mul_right i ht
      have eq : k*i+1 = d := by
        by_contra ne
        have := Nat.le_of_dvd (show 0 < k*i+1-d by omega) (Nat.dvd_sub dv (dvd_refl _))
        omega
      exact Nat.eq_of_mul_eq_mul_left hk (Nat.add_right_cancel (eq.trans hj))
    unfold C
    split
    · rename_i h
      apply Finset.card_eq_one.mpr
      refine ⟨j,?_⟩
      ext i
      rw [Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
      exact ⟨fun a => unique i a.1 a.2,by rintro rfl; exact ⟨h, by simp [hj]⟩⟩
    · rename_i h
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨he,dv⟩ := Finset.mem_filter.mp hi
      have hi' := Finset.mem_range.mp he
      have := unique _ hi' dv
      omega
  let f := fun i : ℕ => if d ∣ k*i+1 then (1:ℕ) else 0
  have step (b : ℕ) : C (d+b) = 1+C b := by
    have shift (i : ℕ) : f (d+i) = f i := by
      have e : d+i ≡ i [MOD d] := Nat.add_modEq_left
      simp only [f,((e.mul_left k).add_right 1).dvd_iff (dvd_refl d)]
    have eq (a : ℕ) : (∑ i ∈ Finset.range a, f i) = C a := by
      simp only [f,C,Finset.sum_boole,Nat.cast_id]
    rw [← eq,Finset.sum_range_add,eq,init d le_rfl,if_pos small]
    simp only [shift,eq]
  let r := n%d
  have blocks (l : ℕ) : C (r+d*l) = C r+l := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.mul_succ,← add_assoc,add_comm (r+d*l),step,ih]
      omega
  have count : C n = C r+n/d := by
    simpa only [show r+d*(n/d) = n from Nat.mod_add_div n d] using blocks (n/d)
  have dec : (n:ℝ) = (r:ℝ)+d*↑(n/d : ℕ) := by exact_mod_cast (Nat.mod_add_div n d).symm
  have sr : r < d := Nat.mod_lt n hd
  have rn : r ≤ n := Nat.mod_le _ _
  have rd : (r:ℝ) ≤ d := by exact_mod_cast sr.le
  have nr : (r:ℝ) ≤ n := by exact_mod_cast rn
  change |(d:ℝ)*(C n:ℝ) - n| ≤ min (d:ℝ) n
  rw [count,Nat.cast_add,init r sr.le]
  apply le_trans _ (le_min rd nr)
  split
  · rename_i hr
    have bd : (d:ℝ) ≤ 2*r := by
      have := Nat.mul_le_mul_right j ht
      exact_mod_cast (show d ≤ 2*r by omega)
    rw [Nat.cast_one]
    exact abs_le.mpr ⟨by linarith only [dec,rd,Nat.cast_nonneg (α := ℝ) r],
      by linarith only [dec,bd]⟩
  · rw [Nat.cast_zero]
    exact abs_le.mpr ⟨by linarith only [dec],by linarith only [dec,Nat.cast_nonneg (α := ℝ) r]⟩
