import AFTD.Prelude

/-!
# prefix_two_sparse_controlled_signing

Topic: combinatorics   Node: 66e1efab7394

Provenance: helper lemma. OP-4561. The scheduling interval parameter is from arXiv:2202.02217, section 4, equations preceding Theorem 14. The conversion using a protected coordinate is derived here.

Let v and b be two sequences of n real vectors in dimension d. Assume that each entry of v has absolute value at most 1, that b has the same entrywise absolute values as v, and that each vector of b has at most one strictly negative coordinate. If in every coordinate the sum of b on every half-open time interval [l,r) with natural endpoints (including empty intervals) is at most B, then v has a signing with every coordinate of every prefix sum bounded in absolute value by 1+B.
-/

private theorem pb_step {d : ℕ} (x v b : Fin d → ℝ)
    (hv : ∀ i, |v i| ≤ 1) (hb : ∀ i, |b i| = |v i|)
    (hu : ∀ i j, b i < 0 → b j < 0 → i = j) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ i, |x i + s * v i| ≤ max 1 (|x i| + b i) := by
  have hh : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ i, b i < 0 → |x i + s * v i| ≤ max 1 (|x i| + b i) := by
    by_cases h : ∃ j, b j < 0
    · obtain ⟨j,hj⟩ := h
      have e : b j = -|v j| := by rw [← hb j, abs_of_neg hj, neg_neg]
      suffices ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ |x j + s * v j| ≤ max 1 (|x j| + b j) by
        obtain ⟨s,hs,hsj⟩ := this
        exact ⟨s,hs,fun i hi => by rw [hu i j hi hj]; exact hsj⟩
      rw [e]
      have hh1 := hv j
      have hh2 := le_max_left (1 : ℝ) (|x j| + -|v j|)
      have hh3 := le_max_right (1 : ℝ) (|x j| + -|v j|)
      rcases le_total 0 (x j) with hx|hx <;> rcases le_total 0 (v j) with hy|hy
      · refine ⟨-1, Or.inr rfl, abs_le.mpr ?_⟩
        simp only [abs_of_nonneg hx, abs_of_nonneg hy] at *
        constructor <;> linarith
      · refine ⟨1, Or.inl rfl, abs_le.mpr ?_⟩
        simp only [abs_of_nonneg hx, abs_of_nonpos hy] at *
        constructor <;> linarith
      · refine ⟨1, Or.inl rfl, abs_le.mpr ?_⟩
        simp only [abs_of_nonpos hx, abs_of_nonneg hy] at *
        constructor <;> linarith
      · refine ⟨-1, Or.inr rfl, abs_le.mpr ?_⟩
        simp only [abs_of_nonpos hx, abs_of_nonpos hy] at *
        constructor <;> linarith
    · exact ⟨1, Or.inl rfl,fun i hi => (h ⟨i,hi⟩).elim⟩
  obtain ⟨s,hs,hh⟩ := hh
  refine ⟨s,hs,fun i => ?_⟩
  rcases lt_or_ge (b i) 0 with hi|hi
  · exact hh i hi
  apply le_trans (abs_add_le _ _)
  apply le_trans _ (le_max_right _ _)
  have es : |s| = 1 := by rcases hs with rfl|rfl <;> simp
  rw [abs_mul, es, one_mul, ← hb i, abs_of_nonneg hi]

private theorem pb_cut {n : ℕ} (f : Fin n → ℝ) (l : ℕ) (k : Fin n) (hl : l ≤ k.val) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < k.val + 1), f t) =
      (∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < k.val), f t) + f k := by
  have eq : Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < k.val + 1) =
      insert k (Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < k.val)) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    omega
  rw [eq, Finset.sum_insert (by simp), add_comm]

theorem prefix_two_sparse_controlled_signing {d n : ℕ} (v b : Fin n → Fin d → ℝ)
    (hv : ∀ t i, |v t i| ≤ 1) (hb : ∀ t i, |b t i| = |v t i|)
    (hu : ∀ t i j, b t i < 0 → b t j < 0 → i = j)
    (B : ℝ) (hB : ∀ (l r : ℕ) (i : Fin d),
      (∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r), b t i) ≤ B) :
    ∃ ε : Fin n → ℝ, (∀ t, ε t = 1 ∨ ε t = -1) ∧
      ∀ (k : Fin n) (i : Fin d), |∑ t ∈ Finset.univ.filter (fun t => t ≤ k), ε t * v t i| ≤ 1 + B := by
  let I := fun (l r : ℕ) => Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r)
  have aux (m : ℕ) (hm : m ≤ n) :
      ∃ ε : Fin n → ℝ, (∀ t, ε t = 1 ∨ ε t = -1) ∧
        ∀ r ≤ m, ∀ i : Fin d, ∃ l ≤ r,
          |∑ t ∈ I 0 r, ε t * v t i| ≤ 1 + ∑ t ∈ I l r, b t i := by
    induction m with
    | zero =>
      refine ⟨fun _ => 1,fun _ => Or.inl rfl,fun r hr i => ⟨0,Nat.zero_le _,?_⟩⟩
      have : r = 0 := by omega
      simp [I,this]
    | succ m ih =>
      obtain ⟨ε,hε,he⟩ := ih (by omega)
      let k : Fin n := ⟨m,hm⟩
      obtain ⟨s,hs,hstep⟩ := pb_step (fun i => ∑ t ∈ I 0 m, ε t * v t i)
        (v k) (b k) (hv k) (hb k) (hu k)
      let η := Function.update ε k s
      have eq (r : ℕ) (hr : r ≤ m) (i : Fin d) :
          (∑ t ∈ I 0 r, η t * v t i) = ∑ t ∈ I 0 r, ε t * v t i := by
        refine Finset.sum_congr rfl ?_
        intro t ht
        have hn : t ≠ k := by
          have : t.val < r := (Finset.mem_filter.mp ht).2.2
          intro h
          subst t
          change m < r at this
          omega
        simp [η,hn]
      refine ⟨η,fun t => ?_,fun r hr i => ?_⟩
      · by_cases h : t = k
        · simpa [η,h] using hs
        · simpa [η,h] using hε t
      rcases Nat.eq_or_lt_of_le hr with h|h
      · subst r
        have e : (∑ t ∈ I 0 (m+1), η t * v t i) =
            (∑ t ∈ I 0 m, ε t * v t i) + s * v k i := by
          refine (pb_cut (fun t => η t * v t i) 0 k (Nat.zero_le _)).trans ?_
          change (∑ t ∈ I 0 m, η t * v t i) + η k * v k i = _
          rw [eq m le_rfl i]
          simp [η]
        rcases le_max_iff.mp (hstep i) with h1|h2
        · refine ⟨m+1,le_rfl,?_⟩
          have ie : I (m+1) (m+1) = ∅ := by ext t; simp [I]
          rw [e,ie,Finset.sum_empty,add_zero]
          exact h1
        · obtain ⟨l,hl,hle⟩ := he m le_rfl i
          refine ⟨l,by omega,?_⟩
          have e' : (∑ t ∈ I l (m+1), b t i) = (∑ t ∈ I l m, b t i) + b k i :=
            pb_cut (fun t => b t i) l k hl
          rw [e,e',← add_assoc]
          exact h2.trans (add_le_add_left hle _)
      · have hm' : r ≤ m := by omega
        rw [eq r hm' i]
        exact he r hm' i
  obtain ⟨ε,hε,he⟩ := aux n le_rfl
  refine ⟨ε,hε,fun k i => ?_⟩
  obtain ⟨l,_,hle⟩ := he (k.val+1) k.isLt i
  have e : Finset.univ.filter (fun t => t ≤ k) = I 0 (k.val+1) := by
    apply Finset.ext
    intro t
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Nat.zero_le, Nat.lt_succ_iff]
  rw [e]
  exact hle.trans (add_le_add_right (hB l _ i) _)
