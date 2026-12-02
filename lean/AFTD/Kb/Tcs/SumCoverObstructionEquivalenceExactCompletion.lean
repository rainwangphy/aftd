import AFTD.Prelude
import AFTD.Kb.Tcs.ReflectionDefectEqCardSubAddConvolution
import AFTD.Kb.Tcs.AddConvolutionSelfDoubleEven

/-!
# sum_cover_obstruction_equivalence_exact_completion

Topic: combinatorics   Node: 96311eddd768

Provenance: formalization of a published result. Source: arXiv:2611.38615 Theorem 5.1 -- Exact Completion of Locally Few-Distance Sets in Odd Regular Polygons

Let H be a subgroup of a finite additive abelian group of odd order, let A be a subset of H with 0 in A generating H, and let B = H \ A with u = |B|. Let t = max_{a in A} |A \ (2a - A)| and \rho(B; A) = min_{a in A} r_{B+B}(2a). Then t <= u, u - t = \rho(B; A), u - t is even, and exact completion u = t holds if and only if B is not a sum cover of H (that is, B + B != H).
-/

open scoped Pointwise
open scoped Classical

lemma sum_cover_obstruction_equivalence_exact_completion_addConvolution_self_le_card
    {G : Type*} [AddCommGroup G] [Fintype G]
    (B : Finset G) (x : G) :
    B.addConvolution B x ≤ B.card := by
  rw [← Finset.card_inter_vadd_neg]
  exact Finset.card_le_card Finset.inter_subset_left

lemma sum_cover_obstruction_equivalence_exact_completion_mem_add_iff
    {G : Type*} [AddCommGroup G] [Fintype G] (B : Finset G) (x : G) :
    x ∈ B + B ↔ B.addConvolution B x ≠ 0 := by
  rw [Finset.mem_add]
  unfold Finset.addConvolution
  rw [Finset.card_ne_zero, Finset.Nonempty]
  simp only [Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

lemma sum_cover_obstruction_equivalence_exact_completion_double_H_surjective
    {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : Odd (Fintype.card G)) (H : AddSubgroup G) :
    ∀ x ∈ H, ∃ y ∈ H, 2 • y = x := by
  intro x hx
  have inj : Function.Injective (fun (y : H) => (⟨2 • y.1, H.nsmul_mem y.2 2⟩ : H)) := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    simp only [Subtype.mk.injEq] at heq
    exact Subtype.ext (addConvolution_self_double_even_helper_inj hG heq)
  have surj := Finite.surjective_of_injective inj
  obtain ⟨⟨y, hy⟩, heq⟩ := surj ⟨x, hx⟩
  simp only [Subtype.mk.injEq] at heq
  exact ⟨y, hy, heq⟩

open scoped Pointwise in
open Classical in
/-- Sum-Cover Obstruction Equivalence for Exact Completion in Odd Abelian Groups (arXiv:2611.38615, Theorem 5.1). -/
theorem sum_cover_obstruction_equivalence_exact_completion
    {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : Odd (Fintype.card G))
    (H : AddSubgroup G) (A : Finset G)
    (hA : (A : Set G) ⊆ H) (h0 : (0 : G) ∈ A)
    (hgen : AddSubgroup.closure (A : Set G) = H) :
    let B : Finset G := (H : Set G).toFinset \ A
    let u : ℕ := B.card
    let hAne : A.Nonempty := ⟨0, h0⟩
    let t : ℕ := A.sup' hAne (fun a => (A \ (2 • a +ᵥ -A)).card)
    let ρ : ℕ := A.inf' hAne (fun a => B.addConvolution B (2 • a))
    t ≤ u ∧
    u - t = ρ ∧
    Even (u - t) ∧
    (u = t ↔ B + B ≠ (H : Set G).toFinset) := by
  intro B u hAne t ρ
  have h_fg : ∀ a ∈ A, (A \ (2 • a +ᵥ -A)).card = u - B.addConvolution B (2 • a) := fun a ha =>
    reflection_defect_eq_card_sub_addConvolution H A hA a ha
  have h_gu : ∀ a, B.addConvolution B (2 • a) ≤ u := fun a =>
    sum_cover_obstruction_equivalence_exact_completion_addConvolution_self_le_card B (2 • a)
  have ht_le_u : t ≤ u := by
    apply (Finset.sup'_le_iff hAne _).2
    intro a ha
    rw [h_fg a ha]
    exact Nat.sub_le u _
  have hu_sub_t_eq_ρ : u - t = ρ := by
    apply le_antisymm
    · apply (Finset.le_inf'_iff hAne _).2
      intro a ha
      have hfa : (A \ (2 • a +ᵥ -A)).card ≤ t :=
        Finset.le_sup' (fun a => (A \ (2 • a +ᵥ -A)).card) ha
      have h1 : u - t ≤ u - (A \ (2 • a +ᵥ -A)).card := Nat.sub_le_sub_left hfa u
      rw [h_fg a ha, Nat.sub_sub_self (h_gu a)] at h1
      exact h1
    · obtain ⟨a1, ha1, hta1⟩ := Finset.exists_mem_eq_sup' hAne (fun a => (A \ (2 • a +ᵥ -A)).card)
      have ht : t = (A \ (2 • a1 +ᵥ -A)).card := hta1
      have h1 : u - t = B.addConvolution B (2 • a1) := by
        rw [ht, h_fg a1 ha1, Nat.sub_sub_self (h_gu a1)]
      rw [h1]
      exact Finset.inf'_le (fun a => B.addConvolution B (2 • a)) ha1
  have heven : Even (u - t) := by
    rw [hu_sub_t_eq_ρ]
    obtain ⟨a0, ha0, hρa0⟩ := Finset.exists_mem_eq_inf' hAne (fun a => B.addConvolution B (2 • a))
    have hρ : ρ = B.addConvolution B (2 • a0) := hρa0
    rw [hρ]
    exact addConvolution_self_double_even hG H A hA a0 ha0
  have h_iff : u = t ↔ B + B ≠ (H : Set G).toFinset := by
    have h_ut_iff_ρ_zero : u = t ↔ ρ = 0 := by
      constructor
      · intro h
        rw [← hu_sub_t_eq_ρ, h, Nat.sub_self]
      · intro h
        have : u - t = 0 := hu_sub_t_eq_ρ.trans h
        exact (Nat.sub_eq_zero_iff_le.mp this).antisymm ht_le_u
    have h_ρ_zero_iff_exists : ρ = 0 ↔ ∃ a ∈ A, B.addConvolution B (2 • a) = 0 := by
      constructor
      · intro h
        obtain ⟨a, ha, hga⟩ := Finset.exists_mem_eq_inf' hAne (fun a => B.addConvolution B (2 • a))
        have hρ : ρ = B.addConvolution B (2 • a) := hga
        exact ⟨a, ha, hρ.symm.trans h⟩
      · rintro ⟨a, ha, hga⟩
        have : ρ ≤ B.addConvolution B (2 • a) := Finset.inf'_le (fun a => B.addConvolution B (2 • a)) ha
        rw [hga] at this
        exact Nat.le_zero.mp this
    have h_BB_sub : B + B ⊆ (H : Set G).toFinset := by
      intro z hz
      rw [Finset.mem_add] at hz
      obtain ⟨b1, hb1, b2, hb2, rfl⟩ := hz
      rw [Finset.mem_sdiff, Set.mem_toFinset] at hb1 hb2
      rw [Set.mem_toFinset]
      exact H.add_mem hb1.1 hb2.1
    have h_exists_iff_BB_ne : (∃ a ∈ A, B.addConvolution B (2 • a) = 0) ↔ B + B ≠ (H : Set G).toFinset := by
      constructor
      · rintro ⟨a, ha, hga⟩
        intro heq
        have h2aH : 2 • a ∈ (H : Set G).toFinset := by
          rw [Set.mem_toFinset, two_nsmul]
          exact H.add_mem (hA ha) (hA ha)
        have h2aBB : 2 • a ∈ B + B := heq ▸ h2aH
        rw [sum_cover_obstruction_equivalence_exact_completion_mem_add_iff] at h2aBB
        exact h2aBB hga
      · intro hne
        have h_ssubset : ∃ x ∈ (H : Set G).toFinset, x ∉ B + B := by
          by_contra! h
          exact hne (Finset.Subset.antisymm h_BB_sub h)
        obtain ⟨x, hxH_finset, hxBB⟩ := h_ssubset
        rw [Set.mem_toFinset] at hxH_finset
        obtain ⟨y, hyH, hyx⟩ := sum_cover_obstruction_equivalence_exact_completion_double_H_surjective hG H x hxH_finset
        have hy_not_B : y ∉ B := by
          intro hyB
          have h2y_BB : 2 • y ∈ B + B := by
            rw [two_nsmul]
            exact Finset.add_mem_add hyB hyB
          rw [hyx] at h2y_BB
          exact hxBB h2y_BB
        have hyA : y ∈ A := by
          by_contra hyA
          have hyB : y ∈ B := by
            change y ∈ (H : Set G).toFinset \ A
            rw [Finset.mem_sdiff, Set.mem_toFinset]
            exact ⟨hyH, hyA⟩
          exact hy_not_B hyB
        refine ⟨y, hyA, ?_⟩
        by_contra hcon
        have h2y_BB : 2 • y ∈ B + B :=
          (sum_cover_obstruction_equivalence_exact_completion_mem_add_iff B (2 • y)).mpr hcon
        rw [hyx] at h2y_BB
        exact hxBB h2y_BB
    rw [h_ut_iff_ρ_zero, h_ρ_zero_iff_exists, h_exists_iff_BB_ne]
  exact ⟨ht_le_u, hu_sub_t_eq_ρ, heven, h_iff⟩
