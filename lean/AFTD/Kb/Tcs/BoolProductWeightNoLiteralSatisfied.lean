import AFTD.Prelude

/-!
# bool_product_weight_no_literal_satisfied

Topic: approximation   Node: fad29a8bd83c

Provenance: helper lemma. arXiv:2612.14603, A Self-Contained 4/5-Approximation for General Weighted MAX-SAT, equations (6) and (8): the clause failure probability under independent rounding and under independent bit flips; serves max_sat_two_branch_rounding_clause_decoupled_bound (Theorem 1.1, PR-2578)

Let f : Fin n → Bool → ℝ with f i true + f i false = 1 for every i (a product distribution on assignments σ : Fin n → Bool with weight ∏_i f i (σ i)), and let lits be a list of literals (i, b) with pairwise distinct variables. Then the total weight of the assignments satisfying no literal of the list (no (i, b) in lits with σ i = b) is the product over the literals of f i (!b).
-/

theorem in1850_bool_prod_sum {n : ℕ} (G : Fin n → Bool → ℝ) :
    ∑ σ : Fin n → Bool, ∏ i, G i (σ i) = ∏ i, (G i true + G i false) := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool)) G
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp

theorem bool_product_weight_no_literal_satisfied {n : ℕ} (f : Fin n → Bool → ℝ)
    (hf : ∀ i, f i true + f i false = 1)
    (lits : List (Fin n × Bool)) (hnd : (lits.map Prod.fst).Nodup) :
    ∑ σ : Fin n → Bool, (∏ i, f i (σ i)) * (if lits.any (fun l => σ l.1 == l.2) then 0 else 1)
      = (lits.map (fun l => f l.1 (!l.2))).prod := by
  classical
  have h1 : ∀ σ : Fin n → Bool,
      (∏ i, f i (σ i)) * (if lits.any (fun l => σ l.1 == l.2) then (0 : ℝ) else 1)
      = ∏ i, (if (i, σ i) ∈ lits then 0 else f i (σ i)) := by
    intro σ
    by_cases h : lits.any (fun l => σ l.1 == l.2) = true
    · rw [if_pos h, mul_zero]
      rw [List.any_eq_true] at h
      obtain ⟨⟨i0, b0⟩, hl, hl2⟩ := h
      have hb : σ i0 = b0 := by simpa using hl2
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i0)
      rw [hb, if_pos hl]
    · rw [if_neg h, mul_one]
      apply Finset.prod_congr rfl
      intro i _
      rw [if_neg]
      intro hmem
      apply h
      rw [List.any_eq_true]
      exact ⟨(i, σ i), hmem, by simp⟩
  have key : ∀ ls : List (Fin n × Bool), (ls.map Prod.fst).Nodup →
      ∏ i, ((if (i, true) ∈ ls then 0 else f i true) + (if (i, false) ∈ ls then 0 else f i false))
        = (ls.map (fun l => f l.1 (!l.2))).prod := by
    intro ls
    induction ls with
    | nil => intro _; simp [hf]
    | cons l ls ih =>
      intro hnd
      obtain ⟨i0, b0⟩ := l
      rw [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨hnot, hnd'⟩ := hnd
      have hnot' : ∀ b, (i0, b) ∉ ls := fun b hb => hnot (List.mem_map.mpr ⟨(i0, b), hb, rfl⟩)
      rw [List.map_cons, List.prod_cons, ← ih hnd']
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
        ← Finset.mul_prod_erase Finset.univ
          (fun i => (if (i, true) ∈ ls then 0 else f i true) + (if (i, false) ∈ ls then 0 else f i false))
          (Finset.mem_univ i0)]
      have e1 : ((if (i0, true) ∈ ls then 0 else f i0 true) + (if (i0, false) ∈ ls then 0 else f i0 false)) = 1 := by
        rw [if_neg (hnot' true), if_neg (hnot' false)]; exact hf i0
      have e2 : ((if (i0, true) ∈ (i0, b0) :: ls then 0 else f i0 true) +
          (if (i0, false) ∈ (i0, b0) :: ls then 0 else f i0 false)) = f i0 (!b0) := by
        cases b0 <;> simp [hnot']
      have e3 : ∏ i ∈ Finset.univ.erase i0, ((if (i, true) ∈ (i0, b0) :: ls then 0 else f i true) +
            (if (i, false) ∈ (i0, b0) :: ls then 0 else f i false))
          = ∏ i ∈ Finset.univ.erase i0, ((if (i, true) ∈ ls then 0 else f i true) +
            (if (i, false) ∈ ls then 0 else f i false)) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hne : i ≠ i0 := Finset.ne_of_mem_erase hi
        simp [List.mem_cons, hne]
      rw [e1, e2, e3]
      ring
  simp_rw [h1]
  rw [in1850_bool_prod_sum (fun i b => if (i, b) ∈ lits then 0 else f i b)]
  exact key lits hnd
