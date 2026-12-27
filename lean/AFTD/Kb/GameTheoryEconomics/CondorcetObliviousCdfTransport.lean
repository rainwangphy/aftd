import AFTD.Prelude

/-!
# condorcet_oblivious_cdf_transport

Topic: social_choice   Node: cf2f9d67d762

Provenance: helper lemma. OP-4157, IN-2930. Rank relaxation of the four-seat sampling question in state/campaigns/condorcet_oblivious_sampling_ceiling/hidden.md. Independent sampling motivation in https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666. For one-dimensional order couplings see https://arxiv.org/pdf/1602.05807#page=5. These statements concern rank distributions, without a claim of a common deterministic outsider.

Fix a natural n, a real loss allowance 0<δ≤1 and nondecreasing real sequences G,H indexed from zero. Both are zero at index zero and one at n. If H(i)≤G(i)+δ at every index, there is a nonnegative array p on natural pairs. For all i the sum over j<n in row i is G(i+1)−G(i). For all j the sum over i<n in column j is H(j+1)−H(j). The mass in the n by n square with i≤j is at least 1−δ.
-/

open Finset
set_option maxHeartbeats 3200000

theorem condorcet_oblivious_cdf_transport
    (n : ℕ) (G H : ℕ → ℝ) (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ 1)
    (mg : Monotone G) (mh : Monotone H) (g₀ : G 0 = 0) (h₀ : H 0 = 0)
    (gn : G n = 1) (hn : H n = 1) (cut : ∀ i, H i ≤ G i + δ) :
    ∃ p : ℕ → ℕ → ℝ,
      (∀ i j, 0 ≤ p i j) ∧
      (∀ i, ∑ j ∈ range n, p i j = G (i+1)-G i) ∧
      (∀ j, ∑ i ∈ range n, p i j = H (j+1)-H j) ∧
      1-δ ≤ ∑ i ∈ range n, ∑ j ∈ range n, if i ≤ j then p i j else 0 := by
  let A (j : ℕ) := max 0 (H j - δ)
  let W (i j : ℕ) := min (G i) (A j)
  let R (i : ℕ) := G i - W i n
  let C (j : ℕ) := H j - W n j
  have gpos (i : ℕ) : 0 ≤ G i := by simpa only [g₀] using mg (Nat.zero_le i)
  have ma : Monotone A :=
    fun _ _ h => max_le_max le_rfl (sub_le_sub (mh h) le_rfl)
  have a0 : A 0 = 0 := by simp [A,h₀, hδ.le]
  have an : A n = 1-δ := by simp [A,hn,sub_nonneg.mpr hd]
  have w0 (j : ℕ) : W 0 j = 0 := by
    rw [show W 0 j = min (G 0) (A j) from rfl, g₀, min_eq_left (le_max_left _ _)]
  have w1 (i : ℕ) : W i 0 = 0 := by
    simp only [W, a0, min_eq_right (gpos i)]
  have wa (i : ℕ) : W i n = min (G i) (1-δ) := by simp only [W,an]
  have wn (j : ℕ) (hj : j ≤ n) : W n j = A j := by
    have hj' := ma hj
    rw [an] at hj'
    exact min_eq_right (hj'.trans (by rw [gn]; linarith))
  have wnn : W n n = 1-δ := (wn n le_rfl).trans an
  have mr : Monotone R := by
    intro i j h
    have z := mg h
    simp only [R, wa]
    rcases le_total (G i) (1-δ) with a|a
    · rw [min_eq_left a,sub_self]
      exact sub_nonneg.mpr (min_le_left _ _)
    · rw [min_eq_right a, min_eq_right (a.trans z)]
      linarith
  have mc : Monotone C := by
    intro i j h
    have z := mh h
    have v := ma h
    have b : A j - A i ≤ H j - H i := by
      simp only [A]
      rcases le_total (H i) δ with a|a
      · rw [max_eq_left (by linarith : H i-δ ≤ 0), sub_zero]
        exact max_le (by linarith) (by linarith)
      · rw [max_eq_right (by linarith : 0 ≤ H i-δ),
          max_eq_right (by linarith : 0 ≤ H j-δ)]
        linarith
    simp only [C, W]
    rcases le_total (G n) (A i) with a|a
    · rw [min_eq_left a, min_eq_left (a.trans v)]
      linarith
    · rw [min_eq_right a]
      linarith only [b,min_le_right (G n) (A j)]
  let S (i j : ℕ) := W (i+1) (j+1) - W i (j+1) - (W (i+1) j - W i j)
  have sn (i j : ℕ) : 0 ≤ S i j := by
    have x := mg (Nat.le_succ i)
    have y := ma (Nat.le_succ j)
    unfold S W
    rcases le_total (G (i+1)) (A j) with a|a
    · rw [min_eq_left a, min_eq_left (x.trans a), min_eq_left (a.trans y),
          min_eq_left (x.trans (a.trans y))]
      linarith
    · rw [min_eq_right a]
      rcases le_total (G i) (A j) with b|b
      · rw [min_eq_left b, min_eq_left (b.trans y)]
        linarith only [le_min a y]
      · rw [min_eq_right b,sub_self,sub_zero]
        exact sub_nonneg.mpr (min_le_min x le_rfl)
  have sr (i : ℕ) : ∑ j ∈ range n, S i j = W (i+1) n - W i n := by
    unfold S
    rw [sum_range_sub (fun j => W (i+1) j - W i j),w1,w1,sub_self,sub_zero]
  have sc (j : ℕ) : ∑ i ∈ range n, S i j = W n (j+1) - W n j := by
    unfold S
    rw [sum_sub_distrib, sum_range_sub (fun i => W i (j+1)),
      sum_range_sub (fun i => W i j),w0,w0,sub_zero,sub_zero]
  have cr : ∑ j ∈ range n, (C (j+1)-C j) = δ := by
    rw [sum_range_sub C]
    simp only [C, h₀, hn, w1, wnn]
    ring
  have rr : ∑ i ∈ range n, (R (i+1)-R i) = δ := by
    rw [sum_range_sub R]
    simp only [R, g₀, gn, w0, wnn]
    ring
  let p (i j : ℕ) := S i j + (R (i+1)-R i)*(C (j+1)-C j)/δ
  have sp (i j : ℕ) : S i j ≤ p i j :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg
      (sub_nonneg.mpr (mr (Nat.le_succ i))) (sub_nonneg.mpr (mc (Nat.le_succ j)))) hδ.le)
  refine ⟨p,fun i j => (sn i j).trans (sp i j),?_,?_,?_⟩
  · intro i
    unfold p
    rw [sum_add_distrib, sr, ← sum_div, ← mul_sum,cr,mul_div_cancel_right₀ _ hδ.ne']
    unfold R
    ring
  · intro j
    unfold p
    rw [sum_add_distrib, sc, ← sum_div, ← sum_mul,rr,mul_comm δ,mul_div_cancel_right₀ _ hδ.ne']
    unfold C
    ring
  · have sm : ∑ i ∈ range n, ∑ j ∈ range n, S i j = 1-δ := by
      simp_rw [sr]
      rw [sum_range_sub (fun i => W i n), wnn, w0, sub_zero]
    rw [← sm]
    refine sum_le_sum (fun i _ => sum_le_sum fun j _ => ?_)
    split_ifs with h
    · exact sp _ _
    · have le : A (j+1) ≤ G i :=
        (max_le (gpos _) (by linarith only [cut (j+1)] : H (j+1)-δ ≤ G (j+1))).trans
          (mg (by omega))
      have v := ma (Nat.le_succ j)
      have z := mg (Nat.le_succ i)
      unfold S W
      rw [min_eq_right le, min_eq_right (le.trans z),
        min_eq_right (v.trans le), min_eq_right ((v.trans le).trans z)]
      linarith
