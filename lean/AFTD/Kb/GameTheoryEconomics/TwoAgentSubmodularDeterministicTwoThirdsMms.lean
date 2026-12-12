import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsSubmodular
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.SubmodUnionMarginalLe

/-!
# two_agent_submodular_deterministic_two_thirds_mms

Topic: fair_division   Node: 14a4155512af

Provenance: formalization of a published result. Source: arXiv:2407.05891 Theorem 2

For any two agents with normalized monotone submodular valuations over a finite set of goods, there exists a complete allocation giving each agent at least 2/3 of her two-agent maximin share.
-/

theorem two_agent_submodular_deterministic_two_thirds_mms_submod_union_inter
    {m : ℕ} (v : Finset (Fin m) → ℝ) (hmono : Monotone v)
    (hsub : is_submodular v) (A B : Finset (Fin m)) :
    v (A ∪ B) + v (A ∩ B) ≤ v A + v B := by
  have h := submod_union_marginal_le v hmono hsub (Finset.inter_subset_left (s₁ := A) (s₂ := B)) B
  have : A ∩ B ∪ B = B := Finset.union_eq_right.mpr Finset.inter_subset_right
  rw [this] at h
  linarith

theorem two_agent_submodular_deterministic_two_thirds_mms_set_identities {m : ℕ}
    (A₁ A₂ B₁ B₂ : Finset (Fin m))
    (_hA_union : A₁ ∪ A₂ = Finset.univ) (hA_disj : Disjoint A₁ A₂)
    (hB_union : B₁ ∪ B₂ = Finset.univ) (hB_disj : Disjoint B₁ B₂) :
    let D₁ := (A₁ ∩ B₁) ∪ (A₂ ∩ B₂)
    (D₁ ∩ B₁ = A₁ ∩ B₁) ∧
    (A₂ ⊆ D₁ ∪ B₁) ∧
    (D₁ ∩ B₂ = A₂ ∩ B₂) ∧
    (A₁ ⊆ D₁ ∪ B₂) ∧
    (Disjoint (A₁ ∩ B₁) (A₂ ∩ B₂)) := by
  intro D₁
  have hB_inter : B₂ ∩ B₁ = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hB_disj.symm
  have hB_inter' : B₁ ∩ B₂ = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hB_disj
  have hA_inter : A₁ ∩ A₂ = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hA_disj
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [D₁]
    rw [Finset.union_inter_distrib_right]
    rw [Finset.inter_assoc, Finset.inter_self]
    have : A₂ ∩ B₂ ∩ B₁ = ∅ := by
      rw [Finset.inter_assoc, hB_inter, Finset.inter_empty]
    rw [this, Finset.union_empty]
  · intro x hx
    by_cases hxB : x ∈ B₁
    · exact Finset.mem_union_right _ hxB
    · have hxB2 : x ∈ Finset.univ := Finset.mem_univ x
      rw [← hB_union, Finset.mem_union] at hxB2
      apply Finset.mem_union_left
      dsimp [D₁]
      apply Finset.mem_union_right
      exact Finset.mem_inter.mpr ⟨hx, hxB2.resolve_left hxB⟩
  · dsimp [D₁]
    rw [Finset.union_inter_distrib_right]
    have : A₁ ∩ B₁ ∩ B₂ = ∅ := by
      rw [Finset.inter_assoc, hB_inter', Finset.inter_empty]
    rw [this, Finset.empty_union]
    rw [Finset.inter_assoc, Finset.inter_self]
  · intro x hx
    by_cases hxB : x ∈ B₂
    · exact Finset.mem_union_right _ hxB
    · have hxB1 : x ∈ Finset.univ := Finset.mem_univ x
      rw [← hB_union, Finset.mem_union] at hxB1
      apply Finset.mem_union_left
      dsimp [D₁]
      apply Finset.mem_union_left
      exact Finset.mem_inter.mpr ⟨hx, hxB1.resolve_right hxB⟩
  · rw [Finset.disjoint_iff_inter_eq_empty]
    have : (A₁ ∩ B₁) ∩ (A₂ ∩ B₂) ⊆ A₁ ∩ A₂ := by
      intro x hx
      rw [Finset.mem_inter] at hx ⊢
      exact ⟨(Finset.mem_inter.mp hx.1).1, (Finset.mem_inter.mp hx.2).1⟩
    rw [hA_inter] at this
    exact Finset.subset_empty.mp this

theorem two_agent_submodular_deterministic_two_thirds_mms_submod_diagonal_ge
    {m : ℕ} (v : Finset (Fin m) → ℝ)
    (h_empty : v ∅ = 0) (h_mono : Monotone v) (h_sub : is_submodular v)
    (A₁ A₂ B₁ B₂ : Finset (Fin m))
    (hA_union : A₁ ∪ A₂ = Finset.univ) (hA_disj : Disjoint A₁ A₂)
    (hB_union : B₁ ∪ B₂ = Finset.univ) (hB_disj : Disjoint B₁ B₂) :
    v A₁ + v A₂ - v B₁ - v B₂ ≤ v ((A₁ ∩ B₁) ∪ (A₂ ∩ B₂)) := by
  let D₁ := (A₁ ∩ B₁) ∪ (A₂ ∩ B₂)
  have h_ids := two_agent_submodular_deterministic_two_thirds_mms_set_identities
    A₁ A₂ B₁ B₂ hA_union hA_disj hB_union hB_disj
  rcases h_ids with ⟨h_inter1, h_sub1, h_inter2, h_sub2, h_disj12⟩
  have h_ui1 := two_agent_submodular_deterministic_two_thirds_mms_submod_union_inter
    v h_mono h_sub D₁ B₁
  rw [h_inter1] at h_ui1
  have h_mono1 : v A₂ ≤ v (D₁ ∪ B₁) := h_mono h_sub1
  have h1 : v A₂ + v (A₁ ∩ B₁) ≤ v D₁ + v B₁ := by linarith
  have h_ui2 := two_agent_submodular_deterministic_two_thirds_mms_submod_union_inter
    v h_mono h_sub D₁ B₂
  rw [h_inter2] at h_ui2
  have h_mono2 : v A₁ ≤ v (D₁ ∪ B₂) := h_mono h_sub2
  have h2 : v A₁ + v (A₂ ∩ B₂) ≤ v D₁ + v B₂ := by linarith
  have h_ui3 := two_agent_submodular_deterministic_two_thirds_mms_submod_union_inter
    v h_mono h_sub (A₁ ∩ B₁) (A₂ ∩ B₂)
  have h_empty_inter : (A₁ ∩ B₁) ∩ (A₂ ∩ B₂) = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp h_disj12
  rw [h_empty_inter, h_empty] at h_ui3
  linarith

theorem two_agent_submodular_deterministic_two_thirds_mms_agent1_D2_ge
    {m : ℕ} (v : Finset (Fin m) → ℝ)
    (h_empty : v ∅ = 0) (h_mono : Monotone v) (h_sub : is_submodular v)
    (A₁ A₂ B₁ B₂ : Finset (Fin m))
    (hA_union : A₁ ∪ A₂ = Finset.univ) (hA_disj : Disjoint A₁ A₂)
    (hB_union : B₁ ∪ B₂ = Finset.univ) (hB_disj : Disjoint B₁ B₂)
    (hB1 : pairwise_maximin_share v Finset.univ ≤ v B₁)
    (hB2 : pairwise_maximin_share v Finset.univ ≤ v B₂)
    (hA1 : v A₁ < (2 / 3 : ℝ) * pairwise_maximin_share v Finset.univ)
    (hA2 : v A₂ < (2 / 3 : ℝ) * pairwise_maximin_share v Finset.univ) :
    (2 / 3 : ℝ) * pairwise_maximin_share v Finset.univ ≤
      v ((A₁ ∩ B₂) ∪ (A₂ ∩ B₁)) := by
  have hA_union' : A₂ ∪ A₁ = Finset.univ := by rw [Finset.union_comm, hA_union]
  have h_diag := two_agent_submodular_deterministic_two_thirds_mms_submod_diagonal_ge
    v h_empty h_mono h_sub B₁ B₂ A₂ A₁ hB_union hB_disj hA_union' hA_disj.symm
  have h_eq : (B₁ ∩ A₂) ∪ (B₂ ∩ A₁) = (A₁ ∩ B₂) ∪ (A₂ ∩ B₁) := by
    rw [Finset.inter_comm B₁ A₂, Finset.inter_comm B₂ A₁, Finset.union_comm]
  rw [h_eq] at h_diag
  linarith

theorem two_agent_submodular_deterministic_two_thirds_mms_sdiff_D1_eq {m : ℕ}
    (A₁ A₂ B₁ B₂ : Finset (Fin m))
    (hA_union : A₁ ∪ A₂ = Finset.univ) (hA_disj : Disjoint A₁ A₂)
    (hB_union : B₁ ∪ B₂ = Finset.univ) (hB_disj : Disjoint B₁ B₂) :
    Finset.univ \ ((A₁ ∩ B₁) ∪ (A₂ ∩ B₂)) = (A₁ ∩ B₂) ∪ (A₂ ∩ B₁) := by
  ext x
  have hA_cases : x ∈ A₁ ∨ x ∈ A₂ := by
    have : x ∈ Finset.univ := Finset.mem_univ x
    rwa [← hA_union, Finset.mem_union] at this
  have hB_cases : x ∈ B₁ ∨ x ∈ B₂ := by
    have : x ∈ Finset.univ := Finset.mem_univ x
    rwa [← hB_union, Finset.mem_union] at this
  have hA12 : x ∈ A₁ → x ∉ A₂ := fun h => (Finset.disjoint_left.mp hA_disj) h
  have hA21 : x ∈ A₂ → x ∉ A₁ := fun h => (Finset.disjoint_right.mp hA_disj) h
  have hB12 : x ∈ B₁ → x ∉ B₂ := fun h => (Finset.disjoint_left.mp hB_disj) h
  have hB21 : x ∈ B₂ → x ∉ B₁ := fun h => (Finset.disjoint_right.mp hB_disj) h
  rcases hA_cases with hA1 | hA2 <;> rcases hB_cases with hB1 | hB2
  · have : x ∉ A₂ := hA12 hA1
    have : x ∉ B₂ := hB12 hB1
    simp [*]
  · have : x ∉ A₂ := hA12 hA1
    have : x ∉ B₁ := hB21 hB2
    simp [*]
  · have : x ∉ A₁ := hA21 hA2
    have : x ∉ B₂ := hB12 hB1
    simp [*]
  · have : x ∉ A₁ := hA21 hA2
    have : x ∉ B₁ := hB21 hB2
    simp [*]

theorem two_agent_submodular_deterministic_two_thirds_mms_exists_mms_partition
    {m : ℕ} (v : Finset (Fin m) → ℝ) :
    ∃ A B : Finset (Fin m), A ∪ B = Finset.univ ∧ Disjoint A B ∧
      pairwise_maximin_share v Finset.univ ≤ v A ∧
      pairwise_maximin_share v Finset.univ ≤ v B := by
  have : Nonempty { T : Finset (Fin m) // T ⊆ Finset.univ } := ⟨⟨∅, Finset.empty_subset _⟩⟩
  have : Fintype { T : Finset (Fin m) // T ⊆ Finset.univ } := inferInstance
  let f : { T : Finset (Fin m) // T ⊆ Finset.univ } → ℝ := fun T => min (v T) (v (Finset.univ \ T))
  have h_ne : (Set.range f).Nonempty := Set.range_nonempty f
  have h_fin : (Set.range f).Finite := Set.finite_range f
  have h_mem := Set.Nonempty.csSup_mem h_ne h_fin
  rcases h_mem with ⟨⟨T, _⟩, hTeq⟩
  refine ⟨T, Finset.univ \ T, ?_, ?_, ?_, ?_⟩
  · exact Finset.union_sdiff_of_subset (Finset.subset_univ T)
  · exact Finset.disjoint_sdiff
  · show pairwise_maximin_share v Finset.univ ≤ v T
    change sSup (Set.range f) ≤ v T
    rw [← hTeq]
    exact min_le_left _ _
  · show pairwise_maximin_share v Finset.univ ≤ v (Finset.univ \ T)
    change sSup (Set.range f) ≤ v (Finset.univ \ T)
    rw [← hTeq]
    exact min_le_right _ _

theorem two_agent_submodular_deterministic_two_thirds_mms_pairwise_mms_nonneg
    {m : ℕ} (v : Finset (Fin m) → ℝ)
    (h_empty : v ∅ = 0) (h_mono : Monotone v) (U : Finset (Fin m)) :
    0 ≤ pairwise_maximin_share v U := by
  have : Nonempty { T : Finset (Fin m) // T ⊆ U } := ⟨⟨∅, Finset.empty_subset _⟩⟩
  have h_bdd : BddAbove (Set.range fun T : { T : Finset (Fin m) // T ⊆ U } => min (v T) (v (U \ T))) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have h_le := le_ciSup h_bdd (⟨∅, Finset.empty_subset _⟩ : { T : Finset (Fin m) // T ⊆ U })
  have h_min : 0 ≤ min (v ∅) (v (U \ ∅)) := by
    rw [h_empty]
    apply le_min le_rfl
    have := h_mono (Finset.empty_subset (U \ ∅))
    rwa [h_empty] at this
  exact le_trans h_min h_le

theorem two_agent_submodular_deterministic_two_thirds_mms_exists_alloc_from_bundle
    {m : ℕ} (v : Fin 2 → Finset (Fin m) → ℝ)
    (S : Finset (Fin m))
    (h0 : (2 / 3 : ℝ) * pairwise_maximin_share (v 0) Finset.univ ≤ v 0 S)
    (h1 : (2 / 3 : ℝ) * pairwise_maximin_share (v 1) Finset.univ ≤ v 1 (Finset.univ \ S)) :
    ∃ σ : Fin m → Fin 2, ∀ i : Fin 2,
      (2 / 3 : ℝ) * pairwise_maximin_share (v i) Finset.univ ≤ v i (bundle_of σ i) := by
  let σ : Fin m → Fin 2 := fun x => if x ∈ S then 0 else 1
  refine ⟨σ, ?_⟩
  rintro ⟨_ | _ | i, hi⟩
  · have h_b0 : bundle_of σ ⟨0, hi⟩ = S := by
      ext x; dsimp [bundle_of, σ]; simp
    rw [h_b0]
    exact h0
  · have h_b1 : bundle_of σ ⟨1, hi⟩ = Finset.univ \ S := by
      ext x; dsimp [bundle_of, σ]; simp
    rw [h_b1]
    exact h1
  · omega

/-- Every two-agent instance with normalized monotone submodular valuations admits a deterministic (2/3)-MMS allocation. -/
theorem two_agent_submodular_deterministic_two_thirds_mms
    (m : ℕ) (v : Fin 2 → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ Monotone (v i) ∧ is_submodular (v i)) :
    ∃ σ : Fin m → Fin 2, ∀ i : Fin 2,
      (2 / 3 : ℝ) * pairwise_maximin_share (v i) Finset.univ ≤ v i (bundle_of σ i) := by
  rcases hv 0 with ⟨hv0_empty, hv0_mono, hv0_sub⟩
  rcases hv 1 with ⟨hv1_empty, hv1_mono, hv1_sub⟩
  have hmu0_nonneg := two_agent_submodular_deterministic_two_thirds_mms_pairwise_mms_nonneg
    (v 0) hv0_empty hv0_mono Finset.univ
  have hmu1_nonneg := two_agent_submodular_deterministic_two_thirds_mms_pairwise_mms_nonneg
    (v 1) hv1_empty hv1_mono Finset.univ
  obtain ⟨A₁, A₂, hA_union, hA_disj, hA1_ge, hA2_ge⟩ :=
    two_agent_submodular_deterministic_two_thirds_mms_exists_mms_partition (v 0)
  obtain ⟨B₁, B₂, hB_union, hB_disj, hB1_ge, hB2_ge⟩ :=
    two_agent_submodular_deterministic_two_thirds_mms_exists_mms_partition (v 1)
  have hsdiff_A1 : Finset.univ \ A₁ = A₂ := by
    rw [← hA_union, Finset.union_sdiff_cancel_left hA_disj]
  have hsdiff_A2 : Finset.univ \ A₂ = A₁ := by
    rw [← hA_union, Finset.union_sdiff_cancel_right hA_disj]
  have hsdiff_B1 : Finset.univ \ B₁ = B₂ := by
    rw [← hB_union, Finset.union_sdiff_cancel_left hB_disj]
  have hsdiff_B2 : Finset.univ \ B₂ = B₁ := by
    rw [← hB_union, Finset.union_sdiff_cancel_right hB_disj]
  have hA1_ge' : (2 / 3 : ℝ) * pairwise_maximin_share (v 0) Finset.univ ≤ v 0 A₁ := by
    linarith
  have hA2_ge' : (2 / 3 : ℝ) * pairwise_maximin_share (v 0) Finset.univ ≤ v 0 A₂ := by
    linarith
  have hB1_ge' : (2 / 3 : ℝ) * pairwise_maximin_share (v 1) Finset.univ ≤ v 1 B₁ := by
    linarith
  have hB2_ge' : (2 / 3 : ℝ) * pairwise_maximin_share (v 1) Finset.univ ≤ v 1 B₂ := by
    linarith
  by_cases h_case1 : (2 / 3 : ℝ) * pairwise_maximin_share (v 1) Finset.univ ≤ v 1 A₂
  · apply two_agent_submodular_deterministic_two_thirds_mms_exists_alloc_from_bundle v A₁ hA1_ge'
    rwa [hsdiff_A1]
  by_cases h_case2 : (2 / 3 : ℝ) * pairwise_maximin_share (v 1) Finset.univ ≤ v 1 A₁
  · apply two_agent_submodular_deterministic_two_thirds_mms_exists_alloc_from_bundle v A₂ hA2_ge'
    rwa [hsdiff_A2]
  by_cases h_case3 : (2 / 3 : ℝ) * pairwise_maximin_share (v 0) Finset.univ ≤ v 0 B₁
  · apply two_agent_submodular_deterministic_two_thirds_mms_exists_alloc_from_bundle v B₁ h_case3
    rwa [hsdiff_B1]
  by_cases h_case4 : (2 / 3 : ℝ) * pairwise_maximin_share (v 0) Finset.univ ≤ v 0 B₂
  · apply two_agent_submodular_deterministic_two_thirds_mms_exists_alloc_from_bundle v B₂ h_case4
    rwa [hsdiff_B2]
  have h_case1' : v 1 A₂ < (2 / 3 : ℝ) * pairwise_maximin_share (v 1) Finset.univ := not_le.mp h_case1
  have h_case2' : v 1 A₁ < (2 / 3 : ℝ) * pairwise_maximin_share (v 1) Finset.univ := not_le.mp h_case2
  have h_case3' : v 0 B₁ < (2 / 3 : ℝ) * pairwise_maximin_share (v 0) Finset.univ := not_le.mp h_case3
  have h_case4' : v 0 B₂ < (2 / 3 : ℝ) * pairwise_maximin_share (v 0) Finset.univ := not_le.mp h_case4
  let D₁ := (A₁ ∩ B₁) ∪ (A₂ ∩ B₂)
  have hD1_v0 : (2 / 3 : ℝ) * pairwise_maximin_share (v 0) Finset.univ ≤ v 0 D₁ := by
    have h_diag := two_agent_submodular_deterministic_two_thirds_mms_submod_diagonal_ge
      (v 0) hv0_empty hv0_mono hv0_sub A₁ A₂ B₁ B₂ hA_union hA_disj hB_union hB_disj
    linarith
  have hD1_sdiff := two_agent_submodular_deterministic_two_thirds_mms_sdiff_D1_eq
    A₁ A₂ B₁ B₂ hA_union hA_disj hB_union hB_disj
  have hD2_v1 : (2 / 3 : ℝ) * pairwise_maximin_share (v 1) Finset.univ ≤
      v 1 (Finset.univ \ D₁) := by
    rw [hD1_sdiff]
    exact two_agent_submodular_deterministic_two_thirds_mms_agent1_D2_ge
      (v 1) hv1_empty hv1_mono hv1_sub A₁ A₂ B₁ B₂ hA_union hA_disj hB_union hB_disj
      hB1_ge hB2_ge h_case2' h_case1'
  exact two_agent_submodular_deterministic_two_thirds_mms_exists_alloc_from_bundle
    v D₁ hD1_v0 hD2_v1
