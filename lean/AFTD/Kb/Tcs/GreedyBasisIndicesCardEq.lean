import AFTD.Prelude

/-!
# greedy_basis_indices_card_eq

Topic: combinatorics   Node: 03ed3681749b

Provenance: helper lemma. arXiv:2612.10695, Theorem 1

If a sequence of vectors v : Fin N → Fin d → ℝ spans ℝ^d, then its greedy basis has cardinality exactly d.
-/

open scoped Classical

/-- The earlier indices below `i.castSucc` in `Fin (N+1)` are exactly the castSucc images of earlier indices. -/
private lemma greedy_basis_indices_card_eq_image_lt_castSucc {N d : ℕ}
    (v : Fin (N + 1) → Fin d → ℝ) (i : Fin N) :
    v '' {j : Fin (N + 1) | j < i.castSucc}
      = (fun k : Fin N => v k.castSucc) '' {j : Fin N | j < i} := by
  ext x
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | hlast
    · refine ⟨k, ?_, rfl⟩
      exact (Fin.castSucc_lt_castSucc_iff).mp hj
    · subst hlast
      have hj' : Fin.last N < i.castSucc := hj
      exact absurd hj' (not_lt_of_ge (le_of_lt (Fin.castSucc_lt_last i)))
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j.castSucc, (Fin.castSucc_lt_castSucc_iff).mpr hj, rfl⟩

/-- The indices below the last index in `Fin (N+1)` are exactly the castSucc indices. -/
private lemma greedy_basis_indices_card_eq_image_lt_last {N d : ℕ}
    (v : Fin (N + 1) → Fin d → ℝ) :
    v '' {j : Fin (N + 1) | j < Fin.last N}
      = Set.range (fun k : Fin N => v k.castSucc) := by
  ext x
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hne : j ≠ Fin.last N := by
      intro h
      subst h
      have hj' : Fin.last N < Fin.last N := hj
      exact (lt_irrefl _) hj'
    rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | hlast
    · exact ⟨k, rfl⟩
    · exact absurd hlast hne
  · rintro ⟨k, rfl⟩
    exact ⟨k.castSucc, Fin.castSucc_lt_last k, rfl⟩

/-- The greedy cardinality for `Fin (N+1)` splits into the first `N` indices plus the last index. -/
private lemma greedy_basis_indices_card_eq_card_succ {d N : ℕ}
    (v : Fin (N + 1) → Fin d → ℝ) :
    (Finset.univ.filter (fun k : Fin (N + 1) =>
      v k ∉ Submodule.span ℝ (v '' {i : Fin (N + 1) | i < k}))).card =
    (Finset.univ.filter (fun k : Fin N =>
      (fun i : Fin N => v i.castSucc) k ∉
        Submodule.span ℝ ((fun i : Fin N => v i.castSucc) '' {i : Fin N | i < k}))).card
    + (if v (Fin.last N) ∉ Submodule.span ℝ (Set.range (fun i : Fin N => v i.castSucc)) then 1 else 0) := by
  classical
  conv_lhs =>
    rw [Finset.card_filter, Fin.sum_univ_castSucc]
  rw [show
      (∑ i : Fin N,
        if v i.castSucc ∉ Submodule.span ℝ (v '' {j : Fin (N + 1) | j < i.castSucc})
        then (1 : ℕ) else 0)
      = (Finset.univ.filter (fun k : Fin N =>
          v k.castSucc ∉ Submodule.span ℝ (v '' {j : Fin (N + 1) | j < k.castSucc}))).card by
    rw [Finset.card_filter]]
  have hfilter :
      (Finset.univ.filter (fun k : Fin N =>
        v k.castSucc ∉ Submodule.span ℝ (v '' {j : Fin (N + 1) | j < k.castSucc})))
      = (Finset.univ.filter (fun k : Fin N =>
        (fun i : Fin N => v i.castSucc) k ∉
          Submodule.span ℝ ((fun i : Fin N => v i.castSucc) '' {i : Fin N | i < k}))) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [greedy_basis_indices_card_eq_image_lt_castSucc v i]
  rw [hfilter]
  congr 1
  rw [greedy_basis_indices_card_eq_image_lt_last v]

/-- Adding a vector outside a subspace increases its finrank by one. -/
private lemma greedy_basis_indices_card_eq_finrank_sup_span_singleton_if {d : ℕ}
    (U : Submodule ℝ (Fin d → ℝ)) (x : Fin d → ℝ) :
    Module.finrank ℝ ↥(U ⊔ Submodule.span ℝ {x}) =
      Module.finrank ℝ U + if x ∉ U then 1 else 0 := by
  by_cases hx : x ∈ U
  · have hle : Submodule.span ℝ {x} ≤ U := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact hx
    have hsup : U ⊔ Submodule.span ℝ {x} = U := sup_eq_left.mpr hle
    rw [hsup]
    simp [hx]
  · rw [if_pos hx]
    exact Submodule.finrank_sup_span_singleton hx

/-- The range of a vector family on `Fin (N+1)` is the earlier range together with the last vector. -/
private lemma greedy_basis_indices_card_eq_range_fin_succ_eq_insert {N d : ℕ}
    (v : Fin (N + 1) → Fin d → ℝ) :
    Set.range v =
      insert (v (Fin.last N)) (Set.range (fun i : Fin N => v i.castSucc)) := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · exact Or.inr ⟨i, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨Fin.last N, rfl⟩
    · exact ⟨i.castSucc, rfl⟩

/-- The greedy selected indices have cardinality equal to the finrank of the span of all vectors. -/
private lemma greedy_basis_indices_card_eq_finrank_aux {d N : ℕ}
    (v : Fin N → Fin d → ℝ) :
    (Finset.univ.filter (fun k : Fin N =>
      v k ∉ Submodule.span ℝ (v '' {i : Fin N | i < k}))).card =
    Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := by
  classical
  induction N with
  | zero =>
      have hB :
          (Finset.univ.filter (fun k : Fin 0 =>
            v k ∉ Submodule.span ℝ (v '' {i : Fin 0 | i < k}))) = ∅ := by
        simp
      rw [hB, Finset.card_empty]
      have hrange : Set.range v = ∅ := Set.range_eq_empty v
      rw [hrange, Submodule.span_empty, finrank_bot]
  | succ N ih =>
      let w : Fin N → Fin d → ℝ := fun i => v i.castSucc
      let U : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (Set.range w)
      rw [greedy_basis_indices_card_eq_card_succ v]
      change (Finset.univ.filter (fun k : Fin N =>
          w k ∉ Submodule.span ℝ (w '' {i : Fin N | i < k}))).card
        + (if v (Fin.last N) ∉ U then 1 else 0) =
        Module.finrank ℝ (Submodule.span ℝ (Set.range v))
      rw [ih w]
      change Module.finrank ℝ U + (if v (Fin.last N) ∉ U then 1 else 0) =
        Module.finrank ℝ (Submodule.span ℝ (Set.range v))
      rw [greedy_basis_indices_card_eq_range_fin_succ_eq_insert v, Submodule.span_insert]
      rw [sup_comm]
      exact (greedy_basis_indices_card_eq_finrank_sup_span_singleton_if U (v (Fin.last N))).symm

open scoped Classical in
/-- If a sequence of vectors spans the whole space, its greedy basis has cardinality equal to the ambient dimension. -/
theorem greedy_basis_indices_card_eq {d N : ℕ} (v : Fin N → Fin d → ℝ)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) :
    let B := Finset.univ.filter (fun k ↦ v k ∉ Submodule.span ℝ (v '' {i : Fin N | i < k}))
    B.card = d := by
  classical
  dsimp only
  rw [greedy_basis_indices_card_eq_finrank_aux v, hspan, finrank_top]
  simp
