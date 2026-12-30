import AFTD.Prelude

/-!
# kneser_overlap_interval_bound

Topic: combinatorics   Node: 9243c9be26dd

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Last step of the conditional walk reduction with a covered point.

For finitely many integer intervals [l(i),r(i)] with right endpoints in {0,…,n−1}, n positive, give each a real coefficient a(i) and a nonnegative weight w(i). An empty interval has coefficient zero. Suppose the coefficients of any pairwise disjoint collection of nonempty intervals sum to at most one. Some time t in that range is then covered by intervals with total weight at least the sum of w(i)a(i).
-/

open Finset in
theorem kneser_overlap_interval_bound {ι : Type*} [Fintype ι] {n : ℕ}
    (hn : 0 < n) (l r : ι → ℕ) (a w : ι → ℝ)
    (hr : ∀ i, r i < n)
    (he : ∀ i, r i < l i → a i = 0)
    (hw : ∀ i, 0 ≤ w i)
    (pack : ∀ S : Finset ι, (∀ i ∈ S, l i ≤ r i) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → r i < l j ∨ r j < l i) →
      (∑ i ∈ S, a i) ≤ 1) :
    ∃ t : ℕ, t < n ∧
      (∑ i, w i * a i) ≤ ∑ i, if l i ≤ t ∧ t ≤ r i then w i else 0 := by
  classical
  let P (t : ℕ) := (univ : Finset (Finset ι)).filter fun S =>
    (∀ i ∈ S, l i ≤ r i ∧ r i < t) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → r i < l j ∨ r j < l i)
  have empty_mem (t : ℕ) : ∅ ∈ P t := by simp [P]
  have opt (t : ℕ) : ∃ S ∈ P t, ∀ T ∈ P t, (∑ i ∈ T, a i) ≤ ∑ i ∈ S, a i :=
    exists_max_image (P t) (fun S => ∑ i ∈ S, a i) ⟨∅, empty_mem t⟩
  choose S hS best using opt
  let D (t : ℕ) := ∑ i ∈ S t, a i
  have ok (t : ℕ) :
      (∀ i ∈ S t, l i ≤ r i ∧ r i < t) ∧
      (∀ i ∈ S t, ∀ j ∈ S t, i ≠ j → r i < l j ∨ r j < l i) :=
    (mem_filter.mp (hS t)).2
  have dlo : 0 ≤ D 0 := by simpa [D] using best 0 ∅ (empty_mem 0)
  have dhi : D n ≤ 1 :=
    pack (S n) (fun i hi => ((ok n).1 i hi).1) (ok n).2
  let d (t : ℕ) := D (t+1) - D t
  have dn (t : ℕ) : 0 ≤ d t := by
    apply sub_nonneg.mpr
    apply best (t+1) (S t)
    refine mem_filter.mpr ⟨mem_univ _, ?_, (ok t).2⟩
    intro i hi
    exact ⟨((ok t).1 i hi).1, Nat.lt_succ_of_lt ((ok t).1 i hi).2⟩
  have budget : (∑ t ∈ range n, d t) ≤ 1 := by
    unfold d
    rw [sum_range_sub]
    exact (sub_le_self _ dlo).trans dhi
  have gain (i : ι) (hi : l i ≤ r i) : a i ≤ D (r i + 1) - D (l i) := by
    have fresh : i ∉ S (l i) := fun h => (not_lt.mpr hi) (((ok (l i)).1 i h).2)
    have legal : insert i (S (l i)) ∈ P (r i + 1) := by
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with e | hj
        · subst j
          exact ⟨hi, Nat.lt_succ_self _⟩
        · obtain ⟨h₁,h₂⟩ := (ok (l i)).1 j hj
          exact ⟨h₁, by omega⟩
      · intro j hj k hk ne
        rcases mem_insert.mp hj with e | hj
        · subst j
          rcases mem_insert.mp hk with e | hk
          · exact (ne e.symm).elim
          · exact Or.inr (((ok (l i)).1 k hk).2)
        · rcases mem_insert.mp hk with e | hk
          · subst k
            exact Or.inl (((ok (l i)).1 j hj).2)
          · exact (ok (l i)).2 j hj k hk ne
    have bound := best (r i + 1) _ legal
    rw [sum_insert fresh] at bound
    exact le_sub_iff_add_le.mpr bound
  have cover (i : ι) :
      a i ≤ ∑ t ∈ range n, if l i ≤ t ∧ t ≤ r i then d t else 0 := by
    have eq : (range n).filter (fun t => l i ≤ t ∧ t ≤ r i) = Icc (l i) (r i) := by
      ext t
      simp only [mem_filter, mem_range, mem_Icc]
      have := hr i
      omega
    rw [← sum_filter, eq]
    by_cases hi : l i ≤ r i
    · unfold d
      rw [sum_Icc_sub hi D]
      exact gain i hi
    · simp [Icc_eq_empty_of_lt (lt_of_not_ge hi), he i (lt_of_not_ge hi)]
  let f (t : ℕ) := ∑ i, if l i ≤ t ∧ t ≤ r i then w i else 0
  obtain ⟨t, ht, top⟩ := exists_max_image (range n) f ⟨0, mem_range.mpr hn⟩
  have hf : 0 ≤ f t := by
    refine sum_nonneg fun i _ => ?_
    split_ifs
    · exact hw i
    · exact le_rfl
  refine ⟨t, mem_range.mp ht, ?_⟩
  calc
    (∑ i, w i * a i) ≤
        ∑ i, w i * (∑ u ∈ range n, if l i ≤ u ∧ u ≤ r i then d u else 0) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cover i) (hw i)
    _ = ∑ u ∈ range n, f u * d u := by
      simp only [f, mul_sum, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
      rw [sum_comm]
    _ ≤ ∑ u ∈ range n, f t * d u :=
      sum_le_sum fun u hu => mul_le_mul_of_nonneg_right (top u hu) (dn u)
    _ = f t * (∑ u ∈ range n, d u) := (mul_sum _ _ _).symm
    _ ≤ f t := by simpa using mul_le_mul_of_nonneg_left budget hf
