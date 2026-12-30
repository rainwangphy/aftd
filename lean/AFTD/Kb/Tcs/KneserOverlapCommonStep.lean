import AFTD.Prelude

/-!
# kneser_overlap_common_step

Topic: combinatorics   Node: a46ac95fbaab

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Walk reduction for the case of one completely covered point. Tested the class bound in experiment 94490.

For finitely many nonempty finite sample sets S(i), each split by a subset A(i), and real scores on samples, one can simultaneously choose a nonempty branch of each split without decreasing the sum of mean scores. If the A branch is chosen at i it must also be chosen at every j having at least as large a fraction in its A branch.
-/

open scoped Classical in
open Finset in
theorem kneser_overlap_common_step {ι Ω : Type*} [Fintype ι]
    (S A : ι → Finset Ω) (g : ι → Ω → ℝ)
    (sub : ∀ i, A i ⊆ S i) (pos : ∀ i, (S i).Nonempty) :
    let avg (i : ι) (s : Finset Ω) := (∑ w ∈ s, g i w) / (s.card : ℝ)
    ∃ b : ι → Bool,
      (∀ i, (if b i then A i else S i \ A i).Nonempty) ∧
      (∀ i j, (A i).card * (S j).card ≤ (A j).card * (S i).card →
        b i = true → b j = true) ∧
      (∑ i, avg i (S i)) ≤ ∑ i, avg i (if b i then A i else S i \ A i) := by
  classical
  intro avg
  let N := ∏ i, (S i).card
  let q (i : ι) := N / (S i).card
  let h (i : ι) := (A i).card * q i
  let l (i : ι) := (S i \ A i).card * q i
  have sp (i : ι) : 0 < (S i).card := card_pos.mpr (pos i)
  have np : 0 < N := prod_pos fun i _ => sp i
  have eq (i : ι) : (S i).card * q i = N :=
    Nat.mul_div_cancel' (dvd_prod_of_mem (fun j => (S j).card) (mem_univ i))
  have total (i : ι) : l i + h i = N := by
    unfold l h
    rw [← Nat.add_mul, card_sdiff_add_card_eq_card (sub i), eq i]
  have order (i j : ι) (e : (A i).card * (S j).card ≤ (A j).card * (S i).card) :
      h i ≤ h j := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos (sp i) (sp j))
    calc
      h i * ((S i).card * (S j).card) =
          (A i).card * (S j).card * ((S i).card * q i) := by unfold h; ring
      _ ≤ (A j).card * (S i).card * ((S j).card * q j) := by
        rw [eq i, eq j]
        exact Nat.mul_le_mul_right N e
      _ = h j * ((S i).card * (S j).card) := by unfold h; ring
  let c (t : ℕ) (i : ι) := if t < h i then A i else S i \ A i
  have valid (t : ℕ) (ht : t < N) (i : ι) : (c t i).Nonempty := by
    unfold c
    split_ifs with e
    · by_contra ha
      have hz : A i = ∅ := not_nonempty_iff_eq_empty.mp ha
      simp [h, hz] at e
    · by_contra ha
      have hz : S i \ A i = ∅ := not_nonempty_iff_eq_empty.mp ha
      have zero : l i = 0 := by simp [l, hz]
      have := total i
      omega
  have scaled (i : ι) (s : Finset Ω) :
      ((s.card * q i : ℕ) : ℝ) * avg i s = (q i : ℝ) * ∑ w ∈ s, g i w := by
    have cancel : (s.card : ℝ) * avg i s = ∑ w ∈ s, g i w := by
      by_cases hs : s = ∅
      · simp [hs]
      have hp : 0 < s.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
      have ne : (s.card : ℝ) ≠ 0 := by positivity
      unfold avg
      exact mul_div_cancel₀ _ ne
    rw [Nat.cast_mul, mul_comm (s.card : ℝ), mul_assoc, cancel]
  have each (i : ι) :
      (∑ t ∈ range N, avg i (c t i)) = (N : ℝ) * avg i (S i) := by
    have e := total i
    have hi : h i ≤ N := by omega
    have rem : N - h i = l i := by omega
    have left : (∑ t ∈ range (h i), avg i (c t i)) = (h i : ℝ) * avg i (A i) := by
      calc
        _ = ∑ _t ∈ range (h i), avg i (A i) := by
          refine sum_congr rfl fun t ht => ?_
          simp only [c, if_pos (mem_range.mp ht)]
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
    have right : (∑ t ∈ Ico (h i) N, avg i (c t i)) =
        (l i : ℝ) * avg i (S i \ A i) := by
      calc
        _ = ∑ _t ∈ Ico (h i) N, avg i (S i \ A i) := by
          refine sum_congr rfl fun t ht => ?_
          simp only [c, if_neg (not_lt.mpr (mem_Ico.mp ht).1)]
        _ = _ := by rw [sum_const, Nat.card_Ico, rem, nsmul_eq_mul]
    have full := scaled i (S i)
    rw [eq i] at full
    rw [← sum_range_add_sum_Ico (fun t => avg i (c t i)) hi, left, right, full]
    unfold h l
    rw [scaled, scaled, ← mul_add, add_comm (∑ w ∈ A i, g i w), sum_sdiff (sub i)]
  let score (t : ℕ) := ∑ i, avg i (c t i)
  obtain ⟨t, ht, top⟩ := exists_max_image (range N) score ⟨0, mem_range.mpr np⟩
  have win : (∑ i, avg i (S i)) ≤ score t := by
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < N by exact_mod_cast np)
    calc
      (N : ℝ) * (∑ i, avg i (S i)) =
          ∑ i, ∑ u ∈ range N, avg i (c u i) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => (each i).symm
      _ = ∑ u ∈ range N, score u := by unfold score; rw [sum_comm]
      _ ≤ ∑ _u ∈ range N, score t := sum_le_sum top
      _ = (N : ℝ) * score t := by rw [sum_const, card_range, nsmul_eq_mul]
  refine ⟨fun i => decide (t < h i), ?_, ?_, ?_⟩
  · intro i
    simpa only [decide_eq_true_eq, c] using valid t (mem_range.mp ht) i
  · intro i j hij hb
    simp only [decide_eq_true_eq] at hb ⊢
    exact lt_of_lt_of_le hb (order i j hij)
  · simpa only [decide_eq_true_eq, score, c] using win
